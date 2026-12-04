{- |
Module      :  Interpreter.Builtin
Copyright   :  © The FreeST Team
Maintainer  :  freest-lang@listas.ciencias.ulisboa.pt

The builtin functions exposed to FreeST programs, together with the marshalling
helpers (between Haskell and FreeST values) and the channel operations they and
the evaluator rely on. Value rendering for output goes through 'unparse'.
-}
module Interpreter.Builtin
  ( builtins
  , asString
  , fstToHsBool
  , hsToFstString
  , chan
  , receive
  , receiveLabel
  , send
  ) where

import Control.Concurrent ( forkIO )
import Control.Exception (BlockedIndefinitelyOnMVar, BlockedIndefinitelyOnSTM, IOException, SomeException, bracket_, catch, finally, fromException, throwIO)
import Data.Char ( chr, ord )
import Data.Functor ( ($>), void )
import qualified Data.Map as Map
import GHC.Float ( Floating(log1mexp, log1p, expm1, log1pexp) )

import Interpreter.Exception (Exception(..))
import Interpreter.Channel ( Origin(..), newChannel, readBuffer, writeBuffer, markShared )
import Interpreter.Value ( Value(..), ChannelEnd, Message(..) )
import Compiler.Bug ( internalError )
import Parser.Unparser ( unparse )
import Syntax.Base ( nullSpan )
import System.Environment ( getArgs, getEnvironment, getProgName, lookupEnv )
import System.Exit ( ExitCode(..) )
import System.IO ( BufferMode(NoBuffering), Handle, IOMode(..), hClose, hFlush, hGetBuffering, hGetChar, hGetLine, hIsEOF, hIsTerminalDevice, hPutStr, hSetBuffering, isEOF, openFile, stderr, stdin, stdout )

-- | Read a single character with 'stdin' in character-at-a-time mode.
--
-- A terminal collects a whole line before releasing it, so under the default
-- settings a character read only returns once the user has typed a newline, and
-- then yields the first character of that line. Selecting 'NoBuffering' takes
-- the terminal out of canonical mode, so the read returns as soon as the
-- character is available, which is what @getChar@ is meant to do.
--
-- The mode is restored once the character has been read, because canonical mode
-- is what provides the rest of the line discipline: with it disabled the
-- terminal stops treating @Ctrl-D@ as end of input and stops honouring erase, so
-- leaving it off for the whole program would break 'getLine' and 'isEOF'.
--
-- Only terminals are adjusted. A pipe or a file has no line discipline to
-- disable, so switching modes would not change what a read returns, and
-- changing the buffering of a handle mid-read risks discarding what it has
-- already buffered.
charMode :: IO a -> IO a
charMode act = hIsTerminalDevice stdin >>= \tty ->
  if not tty then act else do
    mode <- hGetBuffering stdin
    bracket_ (hSetBuffering stdin NoBuffering) (hSetBuffering stdin mode) act

-- | Convert Haskell's True and False into FreeST's value representation
hsToFstBool :: Bool -> Value
hsToFstBool True = VCons "True" []
hsToFstBool False = VCons "False" []

-- | Extract True and False from FreeST's value representation
fstToHsBool :: Value -> Bool
fstToHsBool (VCons "True" []) = True
fstToHsBool (VCons "False" []) = False

-- | Build a FreeST string value from a Haskell 'String'.
hsToFstString :: String -> Value
hsToFstString = foldr (\c acc -> VCons "(::)" [VChar c, acc]) (VCons "[]" [])

-- | Build a FreeST list, from a conversion for its elements.
hsToFstList :: (a -> Value) -> [a] -> Value
hsToFstList f = foldr (\x acc -> VCons "(::)" [f x, acc]) (VCons "[]" [])

hsToFstMaybe :: Maybe String -> Value
hsToFstMaybe = maybe (VCons "Nothing" []) (\v -> VCons "Just" [hsToFstString v])

hsToFstPair :: (String, String) -> Value
hsToFstPair (a, b) = VCons "(,)" [hsToFstString a, hsToFstString b]

-- | An exit code as GHC wants it: 0 alone reports success. A negative code
-- would signal the process rather than set a status.
exitCode :: Int -> ExitCode
exitCode 0 = ExitSuccess
exitCode n = ExitFailure (if r == 0 then 255 else r)
  where r = n `mod` 256

-- | Extract a Haskell 'String' from a FreeST string value.
fstToHsString :: Value -> String
fstToHsString = \case
  VCons "[]"   []              -> ""
  VCons "(::)" [VChar c, rest] -> c : fstToHsString rest
  v                            -> internalError ("not a string: " ++ show v)

-- | Write a FreeST string on a handle, flushing it so that output written
-- through different handles keeps its order.
putStrOn :: Handle -> Value -> Value
putStrOn h s = VIO $ VCons "()" [] <$ (hPutStr h (fstToHsString s) >> hFlush h)

-- | A FreeST string value as a Haskell 'String', if it is one.
asString :: Value -> Maybe String
asString = \case
  VCons "[]"   []              -> Just ""
  VCons "(::)" [VChar c, rest] -> (c :) <$> asString rest
  _                            -> Nothing

-- | A fresh channel, registered for the end-of-run check of its buffers.
chan :: Origin -> IO (ChannelEnd, ChannelEnd)
chan = newChannel

handleBlockedRead :: IO a -> IO a
handleBlockedRead action =
  action `catch` \(e :: SomeException) ->
    case fromException e of
      Just (_ :: BlockedIndefinitelyOnMVar) ->
        throwIO (BlockedIndefinitely nullSpan "Thread blocked indefinitely while waiting to read from a channel endpoint")
      _ -> case fromException e of
        Just (_ :: BlockedIndefinitelyOnSTM) ->
          throwIO (BlockedIndefinitely nullSpan "Thread blocked indefinitely while waiting to read from a channel endpoint")
        Nothing -> throwIO e

receive :: ChannelEnd -> IO (Value, ChannelEnd)
receive c = handleBlockedRead $ do
  m <- readBuffer (fst c)
  return (fromMessage m, c)
  where
    fromMessage = \case
      MValue v -> v
      MLabel l -> VLabel l
      MType    -> unit  -- types are erased at runtime
      MClose   -> unit

receiveLabel :: ChannelEnd -> IO (String, ChannelEnd)
receiveLabel c = do
  (VLabel s, _) <- receive c
  return (s, c)

send :: Value -> ChannelEnd -> IO ChannelEnd
send v c = c <$ writeBuffer (snd c) (MValue v)

sendLabel :: String -> ChannelEnd -> IO ChannelEnd
sendLabel s c = c <$ writeBuffer (snd c) (MLabel s)

sendType :: ChannelEnd -> IO ChannelEnd
sendType c = c <$ writeBuffer (snd c) MType

-- | The unrestricted versions of the operations above mark the buffer they use
-- as shared, exempting it from the end-of-run check.
sendShared :: Value -> ChannelEnd -> IO ChannelEnd
sendShared v c = markShared (snd c) >> send v c

sendLabelShared :: String -> ChannelEnd -> IO ChannelEnd
sendLabelShared s c = markShared (snd c) >> sendLabel s c

receiveShared :: ChannelEnd -> IO (Value, ChannelEnd)
receiveShared c = markShared (fst c) >> receive c

wait :: Value -> Value
wait (VChan c) =
  VIO $ unit <$ handleBlockedRead (readBuffer (fst c))

close :: Value -> IO Value
close (VChan c) = unit <$ writeBuffer (snd c) MClose

unit :: Value
unit = VCons "()" []

-- | Report a failed I/O operation as the program's error, not the compiler's.
asUserError :: IO a -> IO a
asUserError act = act `catch` \(e :: IOException) -> throwIO (UserError nullSpan (show e))

-- | Open a file and serve it as a session endpoint, so that the handle is
-- reachable only through the protocol and is closed when the client stops.
--
-- TODO: a client that fails before stopping leaves the server parked, and the
-- backstop below only runs once the collector notices. Cancelling the endpoints
-- of a failing thread would close the file at the failure instead.
openStream :: IOMode -> (Handle -> ChannelEnd -> IO ()) -> Value -> Value
openStream mode serve path = VIO $ do
  h <- asUserError (openFile (fstToHsString path) mode)
  (client, server) <- chan (Runtime ("the file stream for " ++ show (fstToHsString path)))
  _ <- forkIO (asUserError (serve h server) `finally` hClose h)
  return (VChan client)

-- TODO: unchecked against Dual InStream/OutStream, unlike the Prelude's own
-- servers. Once more resources need one, add an opaque handle type and write
-- these in FreeST instead.
readFileServer :: Handle -> ChannelEnd -> IO ()
readFileServer h c0 = receiveLabel c0 >>= \(label, c) -> case label of
  "GetChar" -> hGetChar h >>= \x -> send (VChar x) c >>= readFileServer h
  "GetLine" -> hGetLine h >>= \x -> send (hsToFstString x) c >>= readFileServer h
  "IsEOF"   -> hIsEOF h >>= \x -> send (hsToFstBool x) c >>= readFileServer h
  "Stop"    -> hClose h >> void (close (VChan c))
  _         -> internalError ("readFileServer: unexpected label " ++ label)

writeFileServer :: Handle -> ChannelEnd -> IO ()
writeFileServer h c0 = receiveLabel c0 >>= \(label, c) -> case label of
  "PutStr"   -> put c id
  "PutStrLn" -> put c (++ "\n")
  "Stop"     -> hClose h >> void (close (VChan c))
  _          -> internalError ("writeFileServer: unexpected label " ++ label)
  where
    put c f = receive c >>= \(v, c') -> hPutStr h (f (fstToHsString v)) >> writeFileServer h c'

builtins :: Map.Map String Value
builtins = Map.fromList
  [
  -- * Undefined
    ("undefined",     VBuiltin undefined)
  -- * Error
  , ("error",         VBuiltin (VIO . throwIO . UserError nullSpan . fstToHsString))

  -- * Standard types, classes and related functions
  -- ** Basic datatypes
  -- *** Logical operators
  , ("(&&)",          VBuiltin (\x -> VBuiltin (\y -> hsToFstBool (fstToHsBool x && fstToHsBool y))))
  , ("(||)",          VBuiltin (\x -> VBuiltin (\y -> hsToFstBool (fstToHsBool x || fstToHsBool y))))
  -- *** Strings
  , ("ord",           VBuiltin (\(VChar c) -> VInt (ord c)))
  , ("chr",           VBuiltin (\(VInt x) -> VChar (chr x)))
  , ("(^^)",          VBuiltin (\s1 -> VBuiltin (\s2 -> hsToFstString (fstToHsString s1 ++ fstToHsString s2))))
  , ("show",          VBuiltin (hsToFstString . unparse))
  -- ** Comparison
  , ("(<)",           VBuiltin (\(VInt x) -> VBuiltin (\(VInt y) -> hsToFstBool (x < y))))
  , ("(<=)",          VBuiltin (\(VInt x) -> VBuiltin (\(VInt y) -> hsToFstBool (x <= y))))
  , ("(==)",          VBuiltin (\(VInt x) -> VBuiltin (\(VInt y) -> hsToFstBool (x == y))))
  , ("(>=)",          VBuiltin (\(VInt x) -> VBuiltin (\(VInt y) -> hsToFstBool (x >= y))))
  , ("(>)",           VBuiltin (\(VInt x) -> VBuiltin (\(VInt y) -> hsToFstBool (x > y))))
  , ("(/=)",          VBuiltin (\(VInt x) -> VBuiltin (\(VInt y) -> hsToFstBool (x /= y))))
  , ("(>.)",          VBuiltin (\(VFloat x) -> VBuiltin (\(VFloat y) -> hsToFstBool (x > y))))
  , ("(<.)",          VBuiltin (\(VFloat x) -> VBuiltin (\(VFloat y) -> hsToFstBool (x < y))))
  , ("(>=.)",         VBuiltin (\(VFloat x) -> VBuiltin (\(VFloat y) -> hsToFstBool (x >= y))))
  , ("(<=.)",         VBuiltin (\(VFloat x) -> VBuiltin (\(VFloat y) -> hsToFstBool (x <= y))))
  -- ** Numeric functions
  -- *** Int
  , ("(+)",           VBuiltin (\(VInt x) -> VBuiltin (\(VInt y) -> VInt (x + y))))
  , ("(-)",           VBuiltin (\(VInt x) -> VBuiltin (\(VInt y) -> VInt (x - y))))
  , ("(*)",           VBuiltin (\(VInt x) -> VBuiltin (\(VInt y) -> VInt (x * y))))
  , ("(/)",           VBuiltin (\(VInt x) -> VBuiltin (\(VInt y) -> VInt (div x y))))
  , ("(^)",           VBuiltin (\(VInt x) -> VBuiltin (\(VInt y) -> VInt (x ^ y))))
  , ("subtract",      VBuiltin (\(VInt x) -> VBuiltin (\(VInt y) -> VInt (x - y))))
  , ("quot",          VBuiltin (\(VInt x) -> VBuiltin (\(VInt y) -> VInt (quot x y))))
  , ("rem",           VBuiltin (\(VInt x) -> VBuiltin (\(VInt y) -> VInt (rem x y))))
  , ("div",           VBuiltin (\(VInt x) -> VBuiltin (\(VInt y) -> VInt (div x y))))
  , ("mod",           VBuiltin (\(VInt x) -> VBuiltin (\(VInt y) -> VInt (mod x y))))
  , ("min",           VBuiltin (\(VInt x) -> VBuiltin (\(VInt y) -> VInt (min x y))))
  , ("max",           VBuiltin (\(VInt x) -> VBuiltin (\(VInt y) -> VInt (max x y))))
  , ("gcd",           VBuiltin (\(VInt x) -> VBuiltin (\(VInt y) -> VInt (gcd x y))))
  , ("lcm",           VBuiltin (\(VInt x) -> VBuiltin (\(VInt y) -> VInt (lcm x y))))
  , ("succ",          VBuiltin (\(VInt x) -> VInt (succ x)))
  , ("pred",          VBuiltin (\(VInt x) -> VInt (pred x)))
  , ("abs",           VBuiltin (\(VInt x) -> VInt (abs x)))
  , ("negate",        VBuiltin (\(VInt x) -> VInt (-x)))
  , ("even",          VBuiltin (\(VInt x) -> hsToFstBool (even x)))
  , ("odd",           VBuiltin (\(VInt x) -> hsToFstBool (odd x)))
  -- *** Float
  , ("(+.)",          VBuiltin (\(VFloat x) -> VBuiltin (\(VFloat y) -> VFloat (x + y))))
  , ("(-.)",          VBuiltin (\(VFloat x) -> VBuiltin (\(VFloat y) -> VFloat (x - y))))
  , ("(*.)",          VBuiltin (\(VFloat x) -> VBuiltin (\(VFloat y) -> VFloat (x * y))))
  , ("(/.)",          VBuiltin (\(VFloat x) -> VBuiltin (\(VFloat y) -> VFloat (x / y))))
  , ("(**)",          VBuiltin (\(VFloat x) -> VBuiltin (\(VFloat y) -> VFloat (x ** y))))
  , ("maxF",          VBuiltin (\(VFloat x) -> VBuiltin (\(VFloat y) -> VFloat (max x y))))
  , ("minF",          VBuiltin (\(VFloat x) -> VBuiltin (\(VFloat y) -> VFloat (min x y))))
  , ("logBase",       VBuiltin (\(VFloat x) -> VBuiltin (\(VFloat y) -> VFloat (logBase x y))))
  , ("absF",          VBuiltin (\(VFloat x) -> VFloat (abs x)))
  , ("negateF",       VBuiltin (\(VFloat x) -> VFloat (negate x)))
  , ("recip",         VBuiltin (\(VFloat x) -> VFloat (recip x)))
  , ("exp",           VBuiltin (\(VFloat x) -> VFloat (exp x)))
  , ("log",           VBuiltin (\(VFloat x) -> VFloat (log x)))
  , ("sqrt",          VBuiltin (\(VFloat x) -> VFloat (sqrt x)))
  , ("log1p",         VBuiltin (\(VFloat x) -> VFloat (log1p x)))
  , ("expm1",         VBuiltin (\(VFloat x) -> VFloat (expm1 x)))
  , ("log1pexp",      VBuiltin (\(VFloat x) -> VFloat (log1pexp x)))
  , ("log1mexp",      VBuiltin (\(VFloat x) -> VFloat (log1mexp x)))
  , ("sin",           VBuiltin (\(VFloat x) -> VFloat (sin x)))
  , ("cos",           VBuiltin (\(VFloat x) -> VFloat (cos x)))
  , ("tan",           VBuiltin (\(VFloat x) -> VFloat (tan x)))
  , ("asin",          VBuiltin (\(VFloat x) -> VFloat (asin x)))
  , ("acos",          VBuiltin (\(VFloat x) -> VFloat (acos x)))
  , ("atan",          VBuiltin (\(VFloat x) -> VFloat (atan x)))
  , ("sinh",          VBuiltin (\(VFloat x) -> VFloat (sinh x)))
  , ("cosh",          VBuiltin (\(VFloat x) -> VFloat (cosh x)))
  , ("tanh",          VBuiltin (\(VFloat x) -> VFloat (tanh x)))
  , ("truncate",      VBuiltin (\(VFloat x) -> VInt (truncate x)))
  , ("round",         VBuiltin (\(VFloat x) -> VInt (round x)))
  , ("ceiling",       VBuiltin (\(VFloat x) -> VInt (ceiling x)))
  , ("floor",         VBuiltin (\(VFloat x) -> VInt (floor x)))
  , ("pi",            VFloat pi)
  , ("fromInteger",   VBuiltin (\(VInt x) -> VFloat (fromInteger (toInteger x))))
  -- * Concurrency
  , ("fork",          VFork)
  , ("send",          VBuiltin (\val -> VBuiltin (\(VChan c) -> VIO $ VChan <$> send val c)))
  , ("receive",       VBuiltin (\(VChan c) -> VIO $ receive c >>= \(val, c) -> return $ VCons "(,)" [val, VChan c]))
  , ("wait",          VBuiltin wait)
  , ("close",         VBuiltin (VIO . close))
  , ("send_",         VBuiltin (\val -> VBuiltin (\chan@(VChan c) -> VIO $ chan <$ sendShared val c)))
  , ("receive_",      VBuiltin (\(VChan c) -> VIO $ fst <$> receiveShared c))
  -- * I/O
  -- ** Standard I/O
  -- *** stdin
  -- **** Internal stdin functions
  , ("internalGetChar",       VBuiltin (const $ VIO $ VChar <$> asUserError (charMode getChar)))
  , ("internalGetLine",       VBuiltin (const $ VIO $ hsToFstString <$> asUserError getLine))
  , ("internalIsEOF",         VBuiltin (const $ VIO $ hsToFstBool <$> asUserError isEOF))
  -- getContents makes sense in a lazy setting; FreeST is eager.
  -- , ("internalGetContents",   VBuiltin (const $ VIO $ hsToFstString <$> getContents))
  -- *** stdout and stderr
  -- **** Internal output functions
  , ("internalPutStrOut",     VBuiltin (putStrOn stdout))
  , ("internalPutStrErr",     VBuiltin (putStrOn stderr))
  -- ** Files
  , ("openReadFile",          VBuiltin (openStream ReadMode   readFileServer))
  , ("openWriteFile",         VBuiltin (openStream WriteMode  writeFileServer))
  , ("openAppendFile",        VBuiltin (openStream AppendMode writeFileServer))
  -- ** Command line
  , ("getArgs",               VBuiltin (const $ VIO $ hsToFstList hsToFstString <$> getArgs))
  , ("getProgName",           VBuiltin (const $ VIO $ hsToFstString <$> getProgName))
  -- ** Environment
  , ("lookupEnv",             VBuiltin (\s -> VIO $ hsToFstMaybe <$> lookupEnv (fstToHsString s)))
  , ("getEnvironment",        VBuiltin (const $ VIO $ hsToFstList hsToFstPair <$> getEnvironment))
  -- ** Exiting
  , ("exitWith",              VBuiltin (\(VInt n) -> VIO $ throwIO $ exitCode n))

  -- * Other Expressions
  , ("select",        VBuiltin (\(VLabel label) -> VBuiltin (\(VChan c) -> VIO $ VChan <$> sendLabel label c)))
  , ("select_",       VBuiltin (\(VLabel label) -> VBuiltin (\chan@(VChan c) -> VIO $ chan <$ sendLabelShared label c)))
  , ("sendType",      VBuiltin (\(VChan c) -> VIO $ VChan <$> sendType c))
  -- The received type is erased at runtime; the returned 'VPack' exists so
  -- that an explicit @let (\@a, c) = receiveType c@ pattern can decompose it.
  , ("receiveType",   VBuiltin (\(VChan c) -> VIO $ receive c >>= \(_, c) -> return $ VPack [] (VChan c)))
  ]
