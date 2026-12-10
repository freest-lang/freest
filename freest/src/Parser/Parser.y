{
{- |
Module      :  Parser.Parser
Copyright   :  © The FreeST Team
Maintainer  :  freest-lang@listas.ciencias.ulisboa.pt

This module implements a layout-sensitive parser for FreeST.
If further includes support for parsing FreeSTi commands and test cases.
-}
module Parser.Parser
  ( runParseModule
  -- freesti
  , parseExp
  , parseDeclList
  , parseItDecl
  , parseType
  , parseTwoTypes
  , parseTypes
  , parseVariable
  , parseIdentifier
  -- testing
  , parseEquivalenceTests
  , parseKindingTests
  ) where

import Parser.Lexer ( scan, layoutSC )
import Parser.Token
import Parser.LexerUtils
import Parser.ParserUtils
import Syntax.Base 
import Syntax.Names
import Syntax.Expression qualified as E 
import Syntax.Kind qualified as K 
import Syntax.Type.Unkinded qualified as T 
import Syntax.Module qualified as M
import UI.Error

import Control.Monad.Except
import Data.Bifunctor
import Data.Function ( on )
import Data.List ( sortBy )

}

-- Parser entry points for FreeST modules
%name parseModule Module
-- Parser entry points for FreeSTi commands
%name parseDeclList DeclList
%name parseItDecl ItDecl
%name parseType Type
%name parseExp Exp
%name parseTwoTypes TwoTypes
%name parseTypes TypePrimaryListWS
%name parseVariable Variable
%name parseIdentifier Identifier
-- Parser entry points for test cases
%name parseEquivalenceTests EquivalenceTestCases
%name parseKindingTests KindingTestCases

%tokentype { Token }
%monad { Lexer }
%lexer { lexer } { TkEOF _ }

%errorhandlertype explist
%error { parseError }

%token
  -- Layout
  OPEN    { TkVOpen _ }
  PIPE    { TkVPipe _ }
  CLOSE   { TkVClose _ _ }
  -- Keywords
  'module' { TkModule _ }
  'where'  { TkWhere _ }
  'import' { TkImport _ }
  'data'   { TkData _ }
  'type'   { TkType _ }
  'let'    { TkLet _ }
  'in'     { TkIn _ }
  'mutual' { TkMutual _ }
  'case'   { TkCase _ }
  'of'     { TkOf _ }
  'channel'{ TkChannel _ }
  'select' {TkSelect _ }
  'select_' {TkSelectUn _ }
  'sendType'    { TkSendType _ }
  'receiveType' { TkReceiveType _ }
  'if'     { TkIf _ }
  'then'   { TkThen _ }
  'else'   { TkElse _ }
  'forall' { TkForall _ }
  'exists' { TkExists _ }
  -- Punctuation
  '.'     { TkDot _ }
  '='     { TkEqual _ }
  '{'     { TkOpen _ }
  '}'     { TkClose _ }
  '('     { TkLParen _ }
  ')'     { TkRParen _ }
  '['     { TkLSquare _ }
  ']'     { TkRSquare _ }
  "]'"    { TkRSquarePrime _ }
  '\\'    { TkBackslash _ }
  '->'    { TkArrow _ }
  -- Operators
  '|'     { TkPipe _ }
  ':'     { TkColon _ }
  '::'    { TkColonColon _ }
  "::'"   { TkColonColonPrime _ }
  ';'     { TkSemi _ }
  '@'     { TkAt _ }
  '#'     { TkHash _}
  ','     { TkComma _ }
  '$'     { TkDollar _ }
  '|>'    { TkPipeGT _ }
  '||'    { TkPipePipe _ }
  '&&'    { TkAmpAmp _ }
  '+'     { TkPlus _ }
  '++'    { TkPlusPlus _ }
  "++'"    { TkPlusPlusPrime _ }
  '+.'    { TkPlusDot _ }
  '-'     { TkMinus _ }
  '-.'    { TkMinusDot _ }
  '*'     { TkStar _ }
  '**'    { TkStarStar _ }
  '*.'    { TkStarDot _ }
  '/'     { TkSlash _ }
  '/.'    { TkSlashDot _ }
  '^'     { TkCaret _ }
  '^^'    { TkCaretCaret _ }
  '!!'    { TkBangBang _ }
  CMP     { TkCmp _ _ }
  -- Types
  'Int'   { TkIntType _ }
  'Float' { TkFloatType _ }
  'Char'  { TkCharType _ }
  'Skip'  { TkSkipType _ }
  'Close' { TkCloseType _ }
  'Wait'  { TkWaitType _ }
  'Dual'  { TkDualType _ }
  'Void'  { TkVoidType _ }
  '?'     { TkQuestion _ }
  '!'     { TkBang _ }
  '&'     { TkAmp _ }

  -- Expression literals
  INT_LIT { TkIntLit _ _ }
  FLOAT_LIT { TkFloatLit _ _ }
  CHAR_LIT { TkCharLit _ _ }
  STRING_LIT {TkStringLit _ _ }

  -- Identifiers
  UPPER_ID { TkUpperId _ _ }  
  QUALIFIED_UPPER_ID { TkQualifiedUpperId _ _ }
  WILDCARD { TkWildcard _ _ }
  LOWER_ID { TkLowerId _ _ }
  LOWER_ID_AT { TkLowerIdAt _ _ }

%nonassoc LAMBDA    
%right    ':'
%right    'in' 'else' 'case'
%right    '.'
%right    '->' ARROW
%right    ';' SEMI
%left     '@'
%right    '$'
%left     '|>'
%left     '||'
%left     '&&'
%nonassoc CMP
%right    '::' "::'" '++' "++'" '^^'
%left     '+' '-' '+.' '-.'
%left     '*' '/' '*.' '/.'
%right    '^' '**'
%left     NEG not
%left     '!!'
%right    MSG

%%

-- A module is a layout block of declarations. There is no module header or
-- imports: the top-level layout is opened by 'runParseModule' seeding the
-- lexer, not by a 'where'. The 'module' and 'import' keywords stay reserved.
Module :: { M.ParsedModule }
  : OPEN ModuleDeclListPIPE Close { $2 }

ModuleDeclListPIPE :: { M.ParsedModule }
  : ModuleDecl PIPE ModuleDeclListPIPE { $1 $3 }
  | ModuleDecl                         { $1 M.emptyParsedModule }
  | {- empty -}                        { M.emptyParsedModule }

ModuleDecl :: { M.ParsedModule -> M.ParsedModule }
  : LetDecl  { M.insertDef $1 }
  | DataDecl { $1 }
  | TypeDecl { $1 }
  | KindSig  { $1 }

DataDecl :: { M.ParsedModule -> M.ParsedModule }
  : 'data' Identifier KindedVarListWS '=' DataConsListPipe { M.insertDataDecl $2 $3 $5 }

TypeDecl :: { M.ParsedModule -> M.ParsedModule }
  : 'type' Identifier KindedVarListWS '=' Type             { M.insertTypeDecl $2 $3 $5 }

KindSig :: { M.ParsedModule -> M.ParsedModule }
  : 'type' UpperIdListComma ':' Kind { M.insertKindSig $2 $4  }

LetDecl :: { E.ParsedLetDecl }
  : PatDecl { $1 }
  | FnDef { $1 }
  | TypeSig { $1 }
  | 'mutual' OPEN MutualDecls Close { E.Mutual $3 }

PatDecl :: { E.ParsedLetDecl }
  : Pat RHS('=') { E.ValDef $1 $2 }

MutualDecls :: { [E.ParsedLetDecl] }
  : MutualDecl                  { [$1]    }
  | MutualDecl PIPE MutualDecls { $1 : $3 }

MutualDecl :: { E.ParsedLetDecl }
  : FnDef { $1 }
  | TypeSig { $1 }

TypeSig :: { E.ParsedLetDecl }
  : ExpVarListComma ':' Type { E.TypeSig $1 $3 }

FnDef :: { E.ParsedLetDecl }
  : ExpVar FnDefParams RHS('=') { E.FnDef $1 [($2, $3)] }
  | PatPrimary OpOrMinus FnDefParams RHS('=') { E.FnDef $2 [(ExpLevel $1 : $3, $4)] }

ExpVar :: { Variable }
  : Variable          { $1 }
  | '(' OpOrMinus ')' { $2 }

TypeVar :: { Variable }
  : Variable { $1 }

MultVar :: { Variable }
  : Variable { $1 }

TAbsVar :: { Variable }
  : TypeVar  { $1 }
  | WILDCARD { mkVarTk $1 }

MAbsVar :: { Variable }
  : MultVar  { $1 }
  | WILDCARD { mkVarTk $1 }

OptKindedVarBinding :: { (Variable, Maybe K.Kind) }
  : OptKindedVar              { $1 }
  | WILDCARD                  { (mkVarTk $1, Nothing) }
  | '(' WILDCARD ':' Kind ')' { (mkVarTk $2, Just $4) }

Variable :: { Variable }
  : LOWER_ID { mkVarTk $1 }

Identifier :: { Identifier }
  : UPPER_ID { mkIdTk $1 }

TypeVarNEListWS :: { [Variable] }
  : TypeVar { [$1] }
  | TypeVar TypeVarNEListWS { $1 : $2 }

RHS(sep) :: { E.ParsedRHS }
  : sep Exp Where          { E.UnguardedRHS $2 $3 }
  | GuardedExps(sep) Where { E.GuardedRHS $1 $2   }

GuardedExps(sep) :: { [(E.ParsedExp, E.ParsedExp)] }
  : '|' Exp sep Exp GuardedExps(sep) { ($2,$4) : $5 }
  | '|' Exp sep Exp                  { [($2,$4)]    }
  -- otherwise is simply a variable defined as True

Where :: { Maybe [E.ParsedLetDecl] }
  : 'where' LetDeclBlock { Just $2 }
  | {- empty -}          { Nothing }

ExpVarListComma :: { [Variable] }
  : ExpVar ',' ExpVarListComma { $1 : $3 }
  | ExpVar                     { [$1] }

UpperIdListComma :: { [Identifier] }
  : Identifier ',' UpperIdListComma { $1 : $3 }
  | Identifier                      { [$1] }

DataConsListPipe :: { [(Identifier, [T.ParsedType])] }
  : DataCons '|' DataConsListPipe { $1 : $3 }
  | DataCons                      { [$1]    }

DataCons :: { (Identifier, [T.ParsedType]) }
  : Identifier TypePrimaryListWS { ($1, $2) }

TypePrimaryListWS :: { [T.ParsedType] }
  : TypePrimary TypePrimaryListWS { $1 : $2 }
  | {- empty -}                   { []      }

KindPrimary :: { K.Kind }
  : ProperKind   { $1 }
  | '(' Kind ')' { setSpan (spanFromTo $1 $3) $2 }

Kind :: { K.Kind }
  : Kind '->' Kind %prec ARROW { K.Arrow (spanFromTo $1 $3) $1 $3 }
  | KindPrimary                { $1 }

ProperKind :: { K.Kind }
  : MultiplicityPrimary BaseKind { K.Proper (spanFromTo $1 (fst $2)) $1 (snd $2) }

BaseKind :: { (Span, K.BaseKind) }
  : UPPER_ID {% fmap (getSpan $1,) 
    case getText $1 of { "T" -> pure K.Top
                       ; "S" -> pure K.Session
                       ; "C" -> pure K.Channel
                       ; s -> invalidBaseKindError s $1}}

TypePrimary :: { T.ParsedType }
  -- Builtins (necessary?)
  : 'Int'    { T.Int   (getSpan $1)       }
  | 'Float'  { T.Float (getSpan $1)       }
  | 'Char'   { T.Char  (getSpan $1)       }
  | 'Skip'   { T.Skip  (getSpan $1)       }
  | 'Close'  { T.End   (getSpan $1) Pos   }
  | 'Wait'   { T.End   (getSpan $1) Neg   }
  | 'Void' '@' Kind { T.Void (spanFromTo $1 $3) $3 }
  -- Unit, Tuples, Operators
  | '(' ')'        { T.Tuple (spanFromTo $1 $2) [] } -- { T.DName (spanFromTo $1 $2) (mkUnitId (spanFromTo $1 $2)) }
  | '(' Type ',' TypeListComma ')' { T.Tuple (spanFromTo $1 $5) ($2 : $4) }
  | '(' Commas ')' {% prefixTupleTypeConsError $1 $3 }
                -- { T.DName (spanFromTo $1 $3) (mkTupleId $2 (spanFromTo $1 $3)) }
  | '(' MultArrow ')'  { T.Arrow (spanFromTo $1 $3) (snd $2) }
  | '(' Type MultArrow ')' { T.App (spanFromTo $1 $4) (uncurry T.Arrow $3) [$2] }
  | '(' MultArrow Type ')' { let {s = spanFromTo $1 $4; a = mkDefaultVar "_a" s}
                         in T.Abs s [(a, Just (K.lt s))] (T.App s (uncurry T.Arrow $2) [T.Var s a, $3]) }
  | '(' Polarity ')'     {let {s = spanFromTo $1 $3} in T.Message s (K.Lin s) (snd $2)}
  | '(' '*' Polarity ')' {let {s = spanFromTo $1 $4} in T.Message s (K.Un  s) (snd $3)}
  -- | '(' Type ';' ')' -- TODO: sections
  -- | '(' ';' Type ')' -- TODO: sections
  -- Messages
  | Polarity TypePrimary %prec MSG     { let {s = spanFromTo (fst $1) $2} in T.AppMessage s (K.Lin s) (snd $1) $2 }
  | '*' Polarity TypePrimary %prec MSG { let {s = spanFromTo $1       $3} in T.AppMessage s (K.Un  s) (snd $2) $3 }
  -- Choices
  | View '{' LabelTypeListComma '}'     { T.AppLinChoice (spanFromTo (fst $1) $4) (snd $1) $3 } -- sorted by AppLinChoice
  | '*' View '{' LabelListComma '}'     { T.UnChoice (spanFromTo $1 $5) (snd $2) $4 }       -- sorted by UnChoice
  -- Variables and constructors
  | Identifier { T.TName (getSpan $1) $1 }
  | TypeVar { T.Var (getSpan $1) $1 }
  -- Lists
  | '[' ']'  { T.TName (spanFromTo $1 $2) (mkListId  (spanFromTo $1 $2)) }
  | '[' "]'" { T.TName (spanFromTo $1 $2) (mkListId' (spanFromTo $1 $2)) }
  | '[' Type ']'  { T.AppDName (spanFromTo $1 $3) (mkListId  (spanFromTo $1 $3)) [$2] }
  | '[' Type "]'" { T.AppDName (spanFromTo $1 $3) (mkListId' (spanFromTo $1 $3)) [$2] }
  -- Parenthesized type
  | '(' Type ')' { setSpan (spanFromTo $1 $3) $2 }

Type :: { T.ParsedType }
  : Type MultArrow Type %prec ARROW { T.AppArrow (spanFromTo $1 $3) (snd $2) $1 $3 }
  | TypeNotArrow { $1 }

TypeNotArrow
  : 'forall' MultOrKindedVars MultArrow Type %prec ARROW
    { setSpan (spanFromTo $1 $4) $
      foldr (\cases { (Left φs  ) t -> T.ForallM   (spanFromTo (head φs)        t) (snd $3) φs  t
                    ; (Right aks) t -> T.AppForall (spanFromTo (fst $ head aks) t) (snd $3) aks t
                    })
            $4 $2
                                                             }
  | '(' 'exists' KindedVars ',' Type ')' { T.AppExists (spanFromTo $1 $6) $3 $5 }
  | Polarity 'type' OptKindedVar '.' Type %prec SEMI { let (a, k) = $3 in T.AppQuantS (spanFromTo (fst $1) $5) (snd $1) a k $5 }
  | '\\' KindedVars '->' Type   %prec  ARROW { T.Abs (spanFromTo $1 $4) $2 $4 }
  | TypeApp ';' TypeNotArrow { T.AppSemi (spanFromTo $1 $3) $1 $3 }
  | TypeApp %prec SEMI { $1 }

TypeApp :: { T.ParsedType }
  : TypeApp TypePrimary { addArgType $2 $1 }
  | 'Dual' TypePrimary  { T.AppDual (spanFromTo $1 $2) $2 }
  | TypePrimary { $1 }

MultArrow :: { (Span, K.Multiplicity) }
  : '->' { (getSpan $1, K.Un $ getSpan $1) }
  | '-' Multiplicity '->' { (spanFromTo $1 $3, $2) }

Multiplicity :: { K.Multiplicity }
  : MultiplicityPrimary { $1 }
  | Multiplicity '+' Multiplicity 
    { let s = (spanFromTo $1 $3) in
      case ($1, $3) of {(K.Lin{}, _) -> K.Lin s
                       ;(_, K.Lin{}) -> K.Lin s
                       ;(K.Sup _ lvφs1, K.Sup _ lvφs2) -> K.Sup s (lvφs1 ++ lvφs2)}}

MultiplicityPrimary :: { K.Multiplicity }
  : '*' { (K.Un $ getSpan $1) }
  | INT_LIT {% let i = read (getText $1) in if i == 1 then pure (K.Lin $ getSpan $1) else invalidMultiplicityError i $1 }
  | MultVar { K.VarM (getSpan $1) ObjLv $1 }
  | '(' Multiplicity ')' { $2 }

MultOrKindedVars :: { [Either [Variable] [(Variable, Maybe K.Kind)]] }
  : '#' MultVar MultOrKindedVars { case $3 of { (Left  φs  : φaks) -> Left  ($2 : φs ) : φaks
                                              ; φaks -> Left  [$2] : φaks
                                              }}
  | OptKindedVar MultOrKindedVars { case $2 of { (Right aks : φaks) -> Right ($1 : aks) : φaks
                                              ; φaks -> Right [$1] : φaks
                                              }}
  | '#' MultVar { [Left  [$2]] }
  | OptKindedVar { [Right [$1]] }

TypeListComma :: { [T.ParsedType] }
  : Type ',' TypeListComma { $1 : $3 }
  | Type                   { [$1] }

AtTypeList :: { [T.ParsedType] }
  : '@' TypePrimary            { [$2] }
  | '@' TypePrimary AtTypeList { $2 : $3 }

-- Quant :: { (Span, Polarity) }
--   : 'forall' { (getSpan $1, Neg ) }
--   | 'exists' { (getSpan $1, Pos) }

Commas :: { Int }
  : ',' { 1 }
  | ',' Commas { succ $2 }

Polarity :: { (Span, Polarity) }
  : '!'  { (getSpan $1, Pos) }
  | '?'  { (getSpan $1, Neg) }

-- Polarity2 :: { (Span, Polarity) }
--   : '!' '!' {(spanFromTo $1 $2, Pos) }
--   | '?' '?' {(spanFromTo $1 $2, Neg ) }

View :: { (Span, Polarity) }
  : '+' { (getSpan $1, Pos) }
  | '&' { (getSpan $1, Neg) }

LabelTypeListComma :: { [(Identifier, T.ParsedType)] }
  : Identifier ':' Type ',' LabelTypeListComma { ($1, $3) : $5 }
  | Identifier ':' Type { [($1, $3)] }

LabelListComma :: { [Identifier] }
  : Identifier ',' LabelListComma { $1 : $3 }
  | Identifier                    { [$1] }

KindedVarListWS :: { [(Variable, Maybe K.Kind)] }
  : {- empty -} { [] }
  | OptKindedVar KindedVarListWS { $1 : $2 }

KindedVars :: { [(Variable, Maybe K.Kind)] }
  : TypeVar KindedVars { ($1, Nothing) : $2 }
  | '(' TypeVarNEListWS ':' Kind ')' KindedVars { map (, Just $4) $2 ++ $6 }
  | TypeVar { [($1, Nothing)] }
  | '(' TypeVarNEListWS ':' Kind ')' { map (, Just $4) $2 }

OptKindedVar :: { (Variable, Maybe K.Kind) }
  : TypeVar { ($1, Nothing) }
  | '(' TypeVar ':' Kind ')' { ($2, Just $4) }

ExpPrimary :: { E.ParsedExp }
  : INT_LIT     { E.Int    (getSpan $1) (read $ getText $1) }
  | FLOAT_LIT   { E.Float  (getSpan $1) (read $ getText $1) }
  | CHAR_LIT    { let TkCharLit s c = $1 in E.Char s c }
  | STRING_LIT  { let TkStringLit s str = $1 in E.String s str }
  | ExpVar      { E.Var    (getSpan $1) $1 }
  | Identifier    { E.DCons  (getSpan $1) $1 }
  | 'receiveType' { E.ReceiveType (getSpan $1) }
  | '(' ')'     { E.Tuple (spanFromTo $1 $2) [] } -- {let s = spanFromTo $1 $2 in E.DCons s (mkTupleId 0 s)}
  | '(' Commas ')' {% prefixTupleExpConsError $1 $3 } 
                -- { let s = spanFromTo $1 $3 in E.DCons s (mkTupleId $2 s) } -- TODO: multiplicities
  | '(' AtTypeList ',' Exp ')' { E.Pack (spanFromTo $1 $5) $2 $4 }
  | '(' Exp ',' ExpListComma ')' { E.Tuple (spanFromTo $1 $5) ($2 : $4) }
  -- | TupleSection { ... } -- TODO: tuple sections
  | '(' Exp ')' { setSpan  (spanFromTo $1 $3) $2 }
  | '(' Op ')'  { E.Var (spanFromTo $1 $3) (setSpan (spanFromTo $1 $3) $2) }
  | '(' '::' ')'  { let s = spanFromTo $1 $3 in E.DCons s (mkConsId  s) }
  | '(' "::'" ')' { let s = spanFromTo $1 $3 in E.DCons s (mkConsId' s) }
  | '(' ConsOp ')' { E.DCons (spanFromTo $1 $3) (setSpan (spanFromTo $1 $3) $2) }
  | '(' '-' ')' { E.Var (spanFromTo $1 $3) (mkMinusVar (spanFromTo $1 $3))}
  | '(' '-.' ')' { E.Var (spanFromTo $1 $3) (mkMinusDotVar (spanFromTo $1 $3))}
  | '(' Op Exp ')'      { E.SectionR (spanFromTo $1 $4) (sectionBinder $1) (Left $2) $3 }
  | '(' ConsOp Exp ')'  { E.SectionR (spanFromTo $1 $4) (sectionBinder $1) (Right $2) $3 }
  | '(' Exp Op ')'      { E.SectionL (spanFromTo $1 $4) $2 (Left $3) }
  | '(' Exp ConsOp ')'  { E.SectionL (spanFromTo $1 $4) $2 (Right $3) }
  | '(' Exp '-' ')'     { E.SectionL (spanFromTo $1 $4) $2 (Left (mkMinusVar $3)) }
  | '(' Exp '-.' ')'    { E.SectionL (spanFromTo $1 $4) $2 (Left (mkMinusDotVar $3)) }
  | '[' ']'  { let s = spanFromTo $1 $2 in E.DCons s (mkNilId  s) }
  | '[' "]'" { let s = spanFromTo $1 $2 in E.DCons s (mkNilId' s) }
  | '[' ExpListComma ']'  { E.List (spanFromTo $1 $3) $2 }
  | '[' ExpListComma "]'" { consListExp' (spanFromTo $1 $3) $2 }

Exp :: { E.ParsedExp }
  -- Keyword expressions
  : 'let' LetDeclBlock 'in' Exp { E.Let (spanFromTo $1 $4) $2 $4 }
  | '\\' ExpParamsArrow Exp %prec LAMBDA{ E.Abs (spanFromTo $1 $3) (fst $2) (snd $2) $3 }
  | 'if' Exp 'then' Exp 'else' Exp { E.If (spanFromTo $1 $6) $2 $4 $6 }
  | 'case' Exp 'of' CaseBlock { E.Case (spanFromTo $1 (snd $ last $4)) $2 $4 }
  | Exp ':' Type { E.Asc (spanFromTo $1 $3) $1 $3 }
  -- Operators
  -- TODO: handle operators more elegantly. They are responsible for most s/r 
  -- conflicts. We should:
  -- * Allow programmers to define operators (x op y = e, (op) x y = e)
  -- * Define precedences:
  --   * à la Haskell (declared by programmer) 
  --   * à la F# (depends on leading chars)
  | Exp '.'  Exp { binOp $1 (E.Var (getSpan $2) $ mkDotVar $2) $3 }
  | Exp ';'  Exp { binOp $1 (E.Var (getSpan $2) $ mkSemiVar $2) $3 }
  | Exp '$'  Exp { addArgExp (ExpLevel $3) $1 } -- { binOp $1 (E.Var (getSpan $2) $ mkDollarVar $2) $3 }
  | Exp '|>' Exp { addArgExp (ExpLevel $1) $3 } -- { binOp $1 (E.Var (getSpan $2) $ mkRTriangleVar $2) $3 }
  | Exp '||' Exp { binOp $1 (E.Var (getSpan $2) $ mkOrVar $2) $3 }
  | Exp '&&' Exp { binOp $1 (E.Var (getSpan $2) $ mkAndVar $2) $3 }
  | Exp CMP  Exp { binOp $1 (E.Var (getSpan $2) $ mkCmpVar (getText $2) $2) $3 }
  | Exp '+'  Exp { binOp $1 (E.Var (getSpan $2) $ mkPlusVar $2) $3 }
  | Exp '+.' Exp { binOp $1 (E.Var (getSpan $2) $ mkPlusDotVar $2) $3 }
  | Exp '-'  Exp { binOp $1 (E.Var (getSpan $2) $ mkMinusVar $2) $3 }
  | Exp '-.' Exp { binOp $1 (E.Var (getSpan $2) $ mkMinusDotVar $2) $3 }
  | Exp '*'  Exp { binOp $1 (E.Var (getSpan $2) $ mkTimesVar $2) $3 }
  | Exp '*.' Exp { binOp $1 (E.Var (getSpan $2) $ mkTimesDotVar $2) $3 }
  | Exp '/'  Exp { binOp $1 (E.Var (getSpan $2) $ mkDivVar $2) $3 }
  | Exp '/.' Exp { binOp $1 (E.Var (getSpan $2) $ mkDivDotVar $2) $3 }
  | Exp '^'  Exp { binOp $1 (E.Var (getSpan $2) $ mkPowerVar $2) $3 }
  | Exp '**' Exp { binOp $1 (E.Var (getSpan $2) $ mkTimesTimesVar $2) $3 }
  | Exp '++' Exp { binOp $1 (E.Var (getSpan $2) $ mkPlusPlusVar $2) $3 }
  | Exp "++'" Exp { binOp $1 (E.Var (getSpan $2) $ mkPlusPlusPrimeVar $2) $3 }
  | Exp '^^' Exp { binOp $1 (E.Var (getSpan $2) $ mkCaretCaretVar $2) $3 }
  | Exp '!!' Exp { binOp $1 (E.Var (getSpan $2) $ mkBangBangVar $2) $3 }
  | Exp '::' Exp  { binOp $1 (E.DCons (getSpan $2) (mkConsId  $2)) $3 }
  | Exp "::'" Exp { binOp $1 (E.DCons (getSpan $2) (mkConsId' $2)) $3 }
  -- Unary minus
  -- Should we do something like GHC's NegativeLiterals or LexicalNegation instead?
  -- https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/negative_literals.html
  | '-' ExpApp  %prec NEG { unOp (E.Var (getSpan $1) (mkNegateVar $1)) $2 }    
  | '-.' ExpApp %prec NEG { unOp (E.Var (getSpan $1) (mkNegateFVar $1)) $2 }    
  -- Application etc.  
  | ExpApp               { $1 }

ExpApp :: { E.ParsedExp }
  : ExpApp ExpPrimary { addArgExp (ExpLevel $2) $1 }
  | 'select' UPPER_ID { E.Select (spanFromTo $1 $2) (K.Lin (getSpan $1)) (mkIdTk $2) }
  | 'select_' UPPER_ID { E.Select (spanFromTo $1 $2) (K.Un (getSpan $1)) (mkIdTk $2) }
  | 'sendType' '@' TypePrimary { E.SendType (spanFromTo $1 $3) $3 }
  | 'channel' '@' TypePrimary { E.Channel (spanFromTo $1 $3) $3 }
  | '[' ']' '@' TypePrimary { let s = spanFromTo $1 $2 in E.App (spanFromTo $1 $4) (E.DCons s (mkNilId s)) [TypeLevel $4] } -- TODO: multiplicities
  | ExpApp '@' TypePrimary { addArgExp (TypeLevel $3) $1 }
  | ExpApp '#' MultiplicityPrimary { addArgExp (MultLevel $3) $1 }
  | ExpPrimary        { $1 }

Op :: { Variable }
  : CMP  { mkCmpVar (getText $1) $1 }
  | '||' { mkOrVar $1 }
  | '&&' { mkAndVar $1 }
  | '+'  { mkPlusVar $1 }
  | '*'  { mkTimesVar $1 }
  | '/'  { mkDivVar $1 }
  | '^'  { mkPowerVar $1 }
  | '+.' { mkPlusDotVar $1 }
  | '*.' { mkTimesDotVar $1 }
  | '/.' { mkDivDotVar $1 }
  | '**' { mkTimesTimesVar $1 }
  | '++' { mkPlusPlusVar $1 }
  | "++'" { mkPlusPlusPrimeVar $1 }
  | '^^' { mkCaretCaretVar $1 }
  | '!!' { mkBangBangVar $1 }
  | '|>' { mkRTriangleVar $1 }
  | '$'  { mkDollarVar $1 }
  | ';'  { mkSemiVar $1 }
  | '.'  { mkDotVar $1 }

OpOrMinus :: { Variable }
  : Op  { $1 }
  | '-' { mkMinusVar $1 }
  | '-.' { mkMinusDotVar $1 }

ConsOp :: { Identifier }
  : '::' { mkConsId $1 }

ExpListComma :: { [E.ParsedExp] }
  : Exp ',' ExpListComma { $1 : $3 }
  | Exp                  { [$1] }

TypedPat :: { (E.ParsedPat, Maybe T.ParsedType) }
  : '(' Pat ':' Type ')' { ($2, Just $4) }
  | PatPrimary           { ($1, Nothing) }

ExpParamsArrow :: { ([Level (E.ParsedPat, Maybe T.ParsedType) (Variable, Maybe K.Kind) Variable], K.Multiplicity) }
  :     TypedPat  ExpParamsArrow { first (ExpLevel  $1 :) $2 }
  | '@' OptKindedVarBinding ExpParamsArrow { first (TypeLevel $2 :) $3 }
  | '#' MAbsVar   ExpParamsArrow { first (MultLevel $2 :) $3 }
  |     TypedPat  MultArrow { ([ExpLevel  $1], snd $2) }
  | '@' OptKindedVarBinding MultArrow { ([TypeLevel $2], snd $3) }
  | '#' MAbsVar   MultArrow { ([MultLevel $2], snd $3) }

CaseBlock :: { [(E.ParsedPat, E.ParsedRHS)] }
  : OPEN CaseListPIPE Close { $2 }

CaseListPIPE :: { [(E.ParsedPat, E.ParsedRHS)] }
  : Case PIPE CaseListPIPE { $1 : $3 }
  | Case                   { [$1] }

Case :: { (E.ParsedPat, E.ParsedRHS) }
  : Pat RHS('->') { ($1, $2) }

PatPrimary :: { E.ParsedPat }
  : INT_LIT          { E.IntPat    (getSpan $1) (read (getText $1)) }
  | FLOAT_LIT        { E.FloatPat  (getSpan $1) (read (getText $1)) }
  | CHAR_LIT         { let TkCharLit s c = $1 in E.CharPat s c }
  | STRING_LIT       { let TkStringLit s str = $1 in E.StringPat s str }
  | WILDCARD         { E.WildPat   (getSpan $1) (mkVarTk $1)}
  | ExpVar           { E.VarPat    (getSpan $1) $1 }
  | 'Wait'           { E.WaitPat   (getSpan $1) }
  | '[' PatListComma ']'           { E.listPat  (spanFromTo $1 $3) $2 }
  | '[' PatListComma "]'"          { E.listPat' (spanFromTo $1 $3) $2 }
  | '(' ')'                        { E.TuplePat (spanFromTo $1 $2) [] }
  | '(' Pat ',' PatNEListComma ')' { E.TuplePat (spanFromTo $1 $5) ($2 : $4) }
  | '(' '@' OptKindedVarBinding ',' AtKindedVarListCommaPat ')'{ uncurry (E.PackPat (spanFromTo $1 $6)) (first ($3:) $5) }
  | DataConstructor                { E.DConsPat   (getSpan $1) $1 [] }
  | '(' Pat ')'                    { setSpan  (spanFromTo $1 $3) $2 }
  | LOWER_ID_AT PatPrimary         { E.AsPat (spanFromTo $1 $2) (mkVarTk $1) $2 }

Pat :: { E.ParsedPat }
  : DataConstructor PatPrimaryListWS { E.DConsPat (spanFromTo $1 (last $2)) $1 $2 }
  | '?' PatPrimary ';' Pat           { E.InPat (spanFromTo $1 $4) (K.Lin (getSpan $1)) $2 $4 }
  | '&' DataConstructor PatPrimary   { E.ChoicePat (spanFromTo $1 $3) (K.Lin (getSpan $1)) $2 $3 }
  | '*' '?' PatPrimary ';' Pat       { E.InPat (spanFromTo $1 $5) (K.Un (getSpan $1)) $3 $5 }
  | '*' '&' DataConstructor PatPrimary { E.ChoicePat (spanFromTo $1 $4) (K.Un (getSpan $1)) $3 $4 }
  | '*' '?' PatPrimary               { let s = spanFromTo $1 $3 in E.InPat s (K.Un (getSpan $1)) $3 (unContPat s) }
  | '*' '&' DataConstructor          { let s = spanFromTo $1 $3 in E.ChoicePat s (K.Un (getSpan $1)) $3 (unContPat s) }
  | '?' 'type' OptKindedVar '.' Pat     { E.TypeInPat (spanFromTo $1 $5) $3 $5 }
  | Pat '::' Pat                     { E.ConsPat (spanFromTo $1 $3) $1 $3 }
  | Pat "::'" Pat                    { E.DConsPat (spanFromTo $1 $3) (mkConsId' $2) [$1, $3] }
  | PatPrimary                       { $1 }

DataConstructor :: { Identifier }
  : UPPER_ID { mkIdTk $1 }
  -- | '(' Commas ')' { mkTupleId $2 (spanFromTo $1 $3) } -- TODO: multiplicities
  -- | '(' '::'   ')' { mkConsId  (spanFromTo $1 $3) } -- TODO: multiplicities
  -- | '[' ']' { mkNilId (spanFromTo $1 $2) } -- TODO: multiplicities

PatPrimaryListWS :: { [E.ParsedPat] } 
  : PatPrimary PatPrimaryListWS { $1 : $2 }
  | PatPrimary { [$1] }

FnDefParams :: { [Level E.ParsedPat Variable Variable] }
  : PatPrimary  FnDefParams { ExpLevel  $1 : $2 }
  | '@' TAbsVar FnDefParams { TypeLevel $2 : $3 }
  | '#' MAbsVar FnDefParams { MultLevel $2 : $3 }
  | PatPrimary  { [ExpLevel  $1] }
  | '@' TAbsVar { [TypeLevel $2] }
  | '#' MAbsVar { [MultLevel $2] }

PatListComma :: { [E.ParsedPat] }
  : {- empty -} { [] }
  | PatNEListComma { $1 }

PatNEListComma :: { [E.ParsedPat] }
  : Pat { [$1] }
  | Pat ',' PatNEListComma { $1 : $3 }

AtKindedVarListCommaPat :: { ([(Variable, Maybe K.Kind)], E.ParsedPat) }
  : '@' OptKindedVarBinding ',' AtKindedVarListCommaPat { first ($2 :) $4 }
  | Pat { ([], $1) }

LetDeclBlock :: { [E.ParsedLetDecl] }
  : OPEN LetDeclListPIPE Close { $2 }

LetDeclListPIPE :: { [E.ParsedLetDecl] }
  : LetDecl PIPE LetDeclListPIPE { $1 : $3 }
  | LetDecl                      { [$1] }
  | {- empty -}                  { [] }

Close
  : CLOSE { () }
  | error {% popLayout }

-- Standalone entry points for FreeSTi

TwoTypes :: { (T.ParsedType, T.ParsedType) }
  : TypePrimary TypePrimary { ($1, $2) }

-- FreeSTi commands
ItDecl :: { M.ParsedModule }
  : Exp { let s = getSpan $1 in
          M.insertDef (E.ValDef
            (E.VarPat s (mkVarTk (TkLowerId s "it")))
            (E.UnguardedRHS $1 Nothing)) M.emptyParsedModule }

DeclList :: { M.ParsedModule }
  : OPEN ModuleDeclListPIPE Close { $2 }

-- Parsing test cases

EquivalenceTestCases :: { [((T.ParsedType, T.ParsedType, K.Kind), M.ParsedModule)] }
  : TypeTestCases(EquivalenceTest) { $1 }

KindingTestCases :: {[((T.ParsedType, Maybe K.Kind), M.ParsedModule)]}
  : TypeTestCases(KindingTest) {$1}

TypeTestCases(t)
  : TypeTestCase(t) TypeTestCases(t) { $1 : $2 }
  | {- empty -}    { [] }

TypeTestCase(t)
  : 'case' t 'where' TypeTestBlock { ($2, $4) }
  | 'case' t { ($2, M.emptyParsedModule) }

EquivalenceTest :: { (T.ParsedType, T.ParsedType, K.Kind) }
  : Type CMP Type ':' Kind { ($1, $3, $5) }

KindingTest :: { (T.ParsedType, Maybe K.Kind) }
  : Type ':' Kind { ($1, Just $3) }
  | Type { ($1, Nothing) }

TypeTestBlock :: { M.ParsedModule }
  : OPEN TypeTestDeclListPIPE Close { $2 }

TypeTestDeclListPIPE :: { M.ParsedModule }
  : TypeTestDecl PIPE TypeTestDeclListPIPE { $1 $3 }
  | TypeTestDecl { $1 M.emptyParsedModule }

TypeTestDecl :: { M.ParsedModule -> M.ParsedModule }
  : KindSig  { $1 }
  | TypeDecl { $1 }
  | DataDecl { $1 }

{

lexer cont = scan >>= cont

parseError :: (Token, [String]) -> Lexer a
parseError (tk, ss) = do
  note <- layoutNoteAt line
  throwError [ParseError s (tk, ss) note]
  where
    s' = getSpan tk
    line = fst (startPos s')
    -- a virtual token has no width: widen it so that a caret shows
    s | startPos s' == endPos s' = s'{endPos = second (+ 1) (endPos s')}
      | otherwise                = s'

invalidMultiplicityError :: Int -> Token -> Lexer a
invalidMultiplicityError i tk =
  throwError [UnsupportedError (getSpan tk) ("Invalid multiplicity: `" ++ show i++ "`") ("(Valid multiplicities include `" ++ show (K.Lin $ getSpan tk) ++ "`, `" ++ show (K.Un $ getSpan tk) ++ "` and variables)")]

invalidBaseKindError :: String -> Token -> Lexer a
invalidBaseKindError s tk = 
  throwError [UnsupportedError (getSpan tk) ("Invalid baseKind: `" ++ s ++ "`") ("(Valid baseKinds include `" ++ show K.Top ++ "`, `" ++ show K.Session ++ "` and `" ++ show K.Channel ++"`)")]

prefixTupleTypeConsError :: Token -> Token -> Lexer a
prefixTupleTypeConsError tk1 tk2 = 
  throwError [UnsupportedError (spanFromTo tk1 tk2) "Prefix tuple type constructors are not yet supported" "(Consider using a tuple type)"] 

prefixTupleExpConsError :: Token -> Token -> Lexer a
prefixTupleExpConsError tk1 tk2 = 
  throwError [UnsupportedError (spanFromTo tk1 tk2) "Prefix tuple constructors are not yet supported" "(Consider using a tuple expression)"] 

-- | Parse a whole module. The top-level declarations form a layout block with
-- no enclosing @where@, so we seed the lexer in 'layoutSC' to open it at the
-- first token (the job the module header's @where@ used to do).
runParseModule :: FilePath -> String -> Either [Error] M.ParsedModule
runParseModule = runLexer (pushStartCode layoutSC *> parseModule)

}
