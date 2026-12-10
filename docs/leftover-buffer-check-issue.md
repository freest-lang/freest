# Detecting non-empty channel buffers when a program ends

When `main` returns, the program ends and every other thread is killed. Any
messages still in channel buffers are lost without a word. Usually this means
a thread never got to the receive the protocol required. This issue proposes
a warning at termination that lists the non-empty buffers, prints what they
hold, and points to where each channel was created. It compares two ways of
finding the buffers: a **buffer registry** and a **thread registry**.

## Example

`test/prog/Invalid/LeftOverBuffers/PartialReceive/PartialReceive.fst`:

```haskell
-- Ends with '5' and 'close' in a buffer: the main thread sends and closes,
-- and terminates before the forked thread receives. The fixed version, in
-- Valid/SessionTypes/PartialReceive, forks the sending side instead.

apply : (?Int;Wait -> (Int, Wait)) -> ?Int; Wait -> (Int, Wait)
apply f = f

main : ()
main =
    let (r, w) = channel @(?Int;Wait) in
    fork (\_ -1-> r |> apply receive |> snd |> wait);
    w |> send 5 |> close
```

Today this ends silently with exit code 0.

Suggested output with the **buffer registry**:

```
PartialReceive.fst:10:18–10:38: warning:
Channel buffer not empty at program termination
2 message(s) waiting at the first endpoint:
  5
  close
   |
10 |     let (r, w) = channel @(?Int;Wait) in
   |                  ^^^^^^^^^^^^^^^^^^^^
```

Suggested output with the **thread registry**. It can also name the variable
and the thread, because it finds the endpoint by walking a thread's
environment:

```
PartialReceive.fst:10:18–10:38: warning:
Channel buffer not empty at program termination
2 message(s) waiting at `r`, held by the thread forked at 11:5:
  5
  close
   |
10 |     let (r, w) = channel @(?Int;Wait) in
   |                  ^^^^^^^^^^^^^^^^^^^^
```

The report is a warning about *any* non-empty buffer, linear or shared.

Below is the result of a brainstorming between me and Claude.

## Changes both alternatives need

At runtime a channel end is a pair of untyped queues,
`type ChannelEnd = (TQueue Value, TQueue Value)`
(`src/Interpreter/Value.hs`). Neither alternative can report where a channel
came from without these changes:

- **`Value.hs`: give each buffer a record.**
  `data Buffer = Buffer { bufOrigin :: Origin, bufReader :: Side, bufQueue :: TQueue Value }`,
  with `data Origin = InProgram Span | Builtin String` and
  `data Side = FirstEnd | SecondEnd`. `ChannelEnd` becomes `(Buffer, Buffer)`.
  It stays a pair, so the existing `fst`/`snd` uses don't change.
- **`Value.hs`: add a `VClose` constructor.** `close` writes it, so a pending
  close prints as `close` and not as `()`. `wait` already ignores the value
  it reads. Same recipe for `sendType`.
- **`Builtin.hs`:** `chan` takes an `Origin`. `openStream` passes
  `Builtin ("file " ++ path)`.
- **`Eval.hs`:** `eval _ (E.Channel s _)` passes `InProgram s`.
- **New `Interpreter/Leftovers.hs`:** `reportLeftovers :: Source -> IO ()`.
  It collects the non-empty buffers, sorts them by span and prints one warning
  per buffer, using `header "warning"` and `snippet` from `UI/Error.hs`. It renders
  values with the existing `Unparse Value` instance.
- **`Compiler/FreeST.hs`:** call it only after `main` returns normally:
  `asProgram (evalModule …) >> reportLeftovers src >> exitSuccess`. It does
  not run on the exception path, where leftovers are expected, nor in the
  REPL, where the session goes on after each input.

## Alternative 1: buffer registry

Keep a global registry of the channels that have been created and not yet
ended. `chan` adds each new channel. A successful `wait` removes it. At
termination, `reportLeftovers` goes through the channels still registered and
reports their non-empty buffers.

```haskell
chan :: Origin -> IO (ChannelEnd, ChannelEnd)
chan origin = do
  i  <- newUnique
  c1 <- Buffer i origin FirstEnd  <$> newTQueueIO
  c2 <- Buffer i origin SecondEnd <$> newTQueueIO
  atomicModifyIORef' registry (\m -> (Map.insert i (c1, c2) m, ()))
  return ((c1, c2), (c2, c1))

wait :: Value -> Value
wait (VChan c) = VIO $ do
  _ <- handleBlockedRead (atomically (readTQueue (bufQueue (fst c))))
  atomicModifyIORef' registry (\m -> (Map.delete (bufId (fst c)) m, ()))
  return (VCons "()" [])
```

`newUnique` yields an `Ord` key to be used in the map. `TQueue` supports equality but not ordering, so they cannot be used as keys.

**Why removal at `wait` is safe.** When a `wait` succeeds, both buffers of the
channel are empty:

- `wait` has just taken the `close` message out, and `close` is the last
  thing the closing side can send.
- Before it could `close`, the closing side had to receive everything sent to
  it. Session types are sequential, and the receives are linear, so they
  can't be skipped.

So a channel the registry drops cannot still hold messages. Any leftover is in
a channel that hasn't reached `wait`, and every such channel is still in the
registry. The check finds every non-empty buffer.

**Impact on the code base**

- `Buffer` gets a `bufId :: Unique`, shared by the two buffers of a channel
  and set in `chan`.
- `Builtin.hs` gets a global `registry :: IORef (Map Unique (Buffer, Buffer))`,
  a `NOINLINE unsafePerformIO` value.
- `chan` inserts and `wait` deletes. `sendAndWait` and `receiveAndWait` go
  through the `wait` builtin, so they need no change.
- `send`, `receive` and `close` don't change, and neither do the evaluator,
  `fork` and `ValueCtx`.

**Cost.** Two registry updates per channel: one when it is created and one
when it ends. Both happen outside STM, so channel operations don't conflict
over the registry. Sends and receives cost nothing extra. The work of finding
non-empty buffers happens at termination, where the cost doesn't matter.

**Limitations**

- **Channels that never reach `wait` stay in the registry until the program
  ends.** That is:
  - shared channels (`*!T`, `*?T`), which never close. That includes the
    standard I/O servers and every `runServer` channel;
  - channels whose type never reaches `Close`/`Wait`: infinite recursive
    protocols;
  - channels whose `wait` never happens because a thread failed or
    deadlocked.

  A program that creates many channels of the last two kinds keeps all of
  them until it exits. Sessions that end with `close`/`wait` are removed,
  including the one `putStrLn` opens on `stdout` for each call, which ends
  with `hCloseOut`.
- **No variable names.** A buffer knows where its channel was created, not
  which variables hold its endpoints.
- **Global state.** It's a module-level `unsafePerformIO` value. In the REPL,
  channels that never end pile up across inputs.

**Alternatives considered**

- *Register every channel and never remove any.* This is simpler, but it
  leaks: `putStrLn` creates a channel per call (through `request`), so a
  program that prints a million lines would keep two million buffers.
- *Keep only the buffers that currently hold messages,* updated in the same
  STM transaction as each send and receive. Memory stays small, but every
  empty↔non-empty transition writes one shared `TVar`, so transactions on
  unrelated channels conflict and retry.
- *Register every channel through weak pointers,* so the GC removes channels
  nobody can reach. Sends and receives cost nothing. But a weak pointer is
  reliable only on a primitive object, so each buffer would have to become a
  `TVar (Seq Value)` used with `mkWeakTVar`. And a buffer the GC frees while
  it still holds messages is never reported.

## Alternative 2: thread registry

Record each forked thread, and at termination walk the values each thread
can reach, looking for channel endpoints. Finding either end of a channel is
enough, because a `ChannelEnd` holds both buffers.

There is no single "context of a running thread": a closure runs in the
context it captured plus its parameters, not in its caller's (`Eval.hs`,
`handleApplication` → `matchClauses cctx`). Two versions are possible:

- **2a. Save the forked closure at `fork` time.** `handleApplication`'s
  `VFork` case adds the closure, with the span of the fork, to a thread table.
  It removes the entry with `finally` when the thread ends. At termination,
  walk each saved closure: captured contexts, `VCons` fields, `VPack`, values
  in buffers.
- **2b. Keep a stack of active contexts for each thread.** `eval` pushes the
  context when it enters an application and pops it on exit. At termination,
  walk every frame of every live thread.

**Impact on the code base**

- A global thread table (again a `NOINLINE unsafePerformIO` value), updated
  in the `VFork` case of `handleApplication`.
- A walk over `Value` and `ValueCtx`, which needs:
  - **a visited set**, because closures from recursive `let`s capture a
    context that contains themselves (`mkClosure`). `StableName` of the
    context `Map` would do;
  - **skipping the top-level context**, so the walk doesn't force Prelude
    values and doesn't report the standard I/O servers;
  - **deduplication** by queue identity (`TQueue` has `Eq`).
- 2b also changes `eval` and `handleApplication`, to push and pop a frame
  around every application.
- The channel operations in `Builtin.hs` don't change.

**Limitations**

- **2a misses channels created after a fork.** That includes, in any thread,
  every channel created by `request`: the client creates it locally and sends
  one end over the shared channel, and the server holds that end only as a
  local variable. Sessions served by `runServer` that leave messages behind
  go unreported.
- **2a misses channels local to `main`.** When `main` has returned, its local
  variables are gone. A well-typed program can't leave such a channel's
  buffer non-empty unless one end reached another thread, so in practice
  this adds to the previous point.
- **2b still misses endpoints that are never bound to a variable.** For
  example, in `f (accept c) (receive d)`, while the second argument blocks,
  the first endpoint is held only in the evaluator's argument list.
- **2b's cost.** A push and a pop on *every* application, which happens much
  more often than sends. In effect it rewrites by hand the stack scan the GC
  already does.
- **Top-level channels defined in a program** are not checked, because the
  walk skips the top-level context.

## Comparison

| | Buffer registry | Thread registry, 2a | Thread registry, 2b |
|---|---|---|---|
| Finds every non-empty buffer | yes | no (`request` sessions, channels created after a fork) | almost (not endpoints that are never bound) |
| Variable and thread in the report | no | yes | yes |
| Runtime cost | two registry updates per channel (create, `wait`) | one table update per fork | push and pop per application |
| Memory kept until exit | channels that never reach `wait` | nothing extra | nothing extra |
| Files touched beyond the shared changes | `Builtin.hs` (`chan`, `wait`) | `Eval.hs` (fork), new walk | `Eval.hs` (fork, `eval`), new walk |
| Global state | channel registry | thread table | thread table and frame stacks |

## Problems left open

- **Channels created in the Prelude.** `forkWith` and `request` create their
  channels inside the Prelude, so the span points at the Prelude's
  `channel @a`, not at the user's call. Fixing this means carrying the
  innermost user-code span down to `channel`.
- **Linear and shared buffers.** The warning covers every buffer. Messages on
  shared channels (`*!T`) may not be required to be received, so they may
  produce warnings nobody wants. One case is
  unsettled: a shared message whose payload is linear, such as the session
  end `request` sends.
- **Rendering.** Channel values in a buffer print as `<channel>`. They could
  print as `<channel from L:C>` using `bufOrigin`.
- **Timing.** The report is a snapshot taken when `main` returns. A thread
  that would have received a message a moment later still counts as a
  leftover. That is intended, since those messages are exactly what killing
  the threads loses, but it should be documented.
- **Warning or error.** Should leftovers stay a warning (exit code 0) or make
  the run fail? Should there be a flag to turn the check off?
- **False positives in the test suite.** Run the check over `test/prog/Valid`
  and fix, or list, the programs that leave messages behind. The standard I/O
  helpers should be clean: `hCloseOut` waits for the server's `close`.
- **Tests.** A program test that runs the programs under
  `test/prog/Invalid/LeftOverBuffers` and looks for `warning:` on stderr.
  Whether a buggy program leaves messages can depend on scheduling, so the
  driver may need several runs per program.
