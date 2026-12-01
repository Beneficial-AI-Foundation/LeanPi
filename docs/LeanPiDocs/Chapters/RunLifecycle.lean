import Verso
import VersoManual
import VersoBlueprint
import LeanPiDocs.Code
import LeanPi.Lifecycle
import LeanPi.LifecycleTheorems
import LeanPi.LifecycleTraces

set_option verso.docstring.allowMissing true

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "The pure run-lifecycle kernel" =>

This chapter walks through LeanPi's first concurrency kernel: the shared run-lifecycle state machine (`LeanPi/Lifecycle.lean`) and the theorems proved over all event sequences (`LeanPi/LifecycleTheorems.lean`).
Chapter 6 follows the threads that call this kernel in `LeanPiSpec/Lifecycle.lean`.

:::group "lifecycle_kernel"
The pure run lifecycle state, events, effects, and transition function in `LeanPi/Lifecycle.lean`.
:::

:::group "lifecycle_properties"
Safety theorems proved on `lifecycleStep`, the interactive busy-command guard, and one property (L6) that fails on production.
:::

# The problem: overlapping events during a run

When an admitted prompt begins a run, the agent sends the conversation history to a model provider, runs any returned tool calls that pass the tool guard (`LeanPi/Agent.lean:143-155`), appends the tool results, and calls the model again.
A prompt can also be rejected, handled by an extension command, or queued while another run is active (`LeanPi/Rpc.lean:115-134`).
Inside `Agent.runMessages`, the loop stops on an `.error`, `.aborted`, or `.deferred` reply, or on a reply without tool calls once both steering and follow-up queues are empty (`LeanPi/Agent.lean:217-230`).
In RPC mode, the agent then emits an `agent_settled` event so the client knows the agent is idle again.

While a prompt runs, the rest of the process keeps accepting commands.
In RPC mode (`LeanPi/Rpc.lean`, `LeanPi/RpcSession.lean`), one reader thread handles incoming JSON commands while a worker task executes the active prompt and background tasks run `bash` commands.
Before the active run settles, the user can queue a `steer` or `follow_up` message, send `abort`, run `clear_queue`, start a `bash` command whose output arrives mid-run, or request a manual `compact` to summarize older history.
The model provider can also return a retryable error or throw an exception.

Without a single rule for how those events interact, thread schedules break the agent in concrete ways.
Formalizing the lifecycle confirmed six races and refuted two suspected ones.

- *Abort with a queued follow-up (R1, D2; LeanPi bug, fixed).*
  Before the fix, LeanPi's end-of-run check continued whenever a queue was nonempty and cleared `Runtime.cancelled`, even after an RPC `abort` arrived.
  A second window opened when `Runtime.abort` wrote the lock-free cancellation flag before recording the abort in the kernel, so a concurrent settlement could still take the follow-up.
  Pi 1.5.2 does not have this bug because `abort()` sets `_agentRunAbortRequested` before waiting for idle and the run loop checks that flag before continuing.
  LeanPi now records the kernel abort first and sets `Runtime.cancelled` under the lifecycle mutex.

- *Failed settlement landing after the next prompt starts (R2, D3; LeanPi bug, fixed).*
  Before the fix, a prompt task that threw an exception cleared `busy` in one step and emitted `agent_settled` later outside the lifecycle mutex.
  The reader thread could accept and acknowledge a second prompt in that gap, so the first run's settlement landed after the second run started.
  Pi avoids this in single-threaded JavaScript because `_emitAgentSettled` clears `_isAgentRunActive` and emits `agent_settled` with no `await` between them (when no extension hooks `agent_settled`).
  LeanPi now clears `busy` and emits `agent_settled` in one kernel step inside the mutex.

- *Held bash records still held at prompt failure (R4, D5; LeanPi bug, fixed).*
  Shell commands that finish during a run have their records held so they do not interrupt the active turn.
  Before the fix, LeanPi's error path settled a failed prompt while leaving those records held until the next bash record or session switch.
  Pi flushes `_pendingBashMessages` in its `finally` block before emitting `agent_settled`.
  LeanPi now flushes held records on failure too.
  One difference remains when the session file rejects the write: Pi keeps the list and skips settlement, whereas LeanPi restores the unwritten suffix and still settles.

- *A `clear_queue` between continuation and drain (R7, D6; LeanPi bug found by the Veil model, fixed).*
  Before the fix, LeanPi decided to continue in one critical section and drained the follow-up queue in a second one.
  A `clear_queue` command in between emptied the queue, so the next turn started with no new input.
  In Pi, when the transcript ends in an assistant message and both steering and follow-up queues drain empty, `continue()` throws `Cannot continue from message role: assistant`.
  LeanPi prevents the empty turn by draining the next queued messages in the same kernel step that decides to continue (a different internal ordering from Pi's awaited `continue()`).

- *Late compaction cleanup ending a newer compaction (R8, D17; found by the Veil model, fixed).*
  A successful RPC `compact` issues three `.compactEnd` events across two generations: `Runtime.compact` releases its inner generation before notifying stdout and again in its inner `finally`, and the outer RPC task's `finally` ends the command's generation.
  If a prompt starts and settles after the inner release, and a second `compact` begins before the first task's outer `finally` runs, that late `finally` cleared the second compaction's flags and let another prompt start during compaction.
  Pi shares one `_compactionAbortController` field across concurrent `compact` calls and clears it in each `finally`.
  LeanPi gives each compaction a monotonic generation number (`compactGen`) so a compaction ends only itself, a deliberate divergence from Pi for overlapping commands.

- *Failed prompt leaving messages queued (R3, D4; present in both Pi and LeanPi, kept).*
  When an exception escapes the agent call while messages are queued and no abort arrived, both Pi (when its held-bash flush succeeds) and LeanPi settle with `aborted = false` (assuming settlement output succeeds) and leave those messages queued for the next prompt.
  The last section below shows this counterexample on the production kernel.

Two other candidate races were refuted.
During RPC `compact`, bash records and metadata updates append to the live session before the compaction entry commits, so `Session.projectEntries` retains them in the `firstKeptEntryId` anchor range (subject to later context-edit filtering; R5, D7, Chapter 4).
In interactive mode, the terminal UI refuses every command that changes the session while a worker runs a prompt or compaction, so only the worker writes the session reference (R6, D8).

# Design: one pure transition function

LeanPi places its synchronized lifecycle state and queues in one pure module, `LeanPi/Lifecycle.lean`, while three lock-free runtime flags (`Runtime.cancelled`, `Runtime.retrying`, `Runtime.retryAborted`) stay outside it (D11).
The state type `LifecycleState` has a private constructor (`private mk`), enforced by `LeanPi.Audit.run` (Chapter 2, D16).
Production code can change lifecycle state only through `LifecycleState.init` and `lifecycleStep`.

The IO layer stores one `LifecycleState` inside a `Std.Mutex` in `Agent.Queues` (`LeanPi/Agent.lean:19-40`).
Callers inspect the state with `queues.read`, apply a transition and receive its effect with `queues.apply`, or pass a callback to `queues.applyWith` so the callback runs before the mutex releases.
For `start`, `settle`, and `fail`, `applyWith` emits the RPC acknowledgement or settlement inside the critical section so wire order matches kernel order (D18).

:::LeanPiDocs.lifecycleDiagram
:::

## State, events, and effects

::::definition "lifecycle_state" (parent := "lifecycle_kernel") (lean := "LeanPi.Lifecycle.LifecycleState, LeanPi.Lifecycle.LifecycleState.init")
:::LeanPiDocs.pair LeanPi.Lifecycle.LifecycleState -docstrings -comments
Let $`\alpha` be the type of queued user messages and $`\beta` the type of bash records.
A _lifecycle state_ `LifecycleState α β` records eleven fields covering four concerns:

- Active execution: `running` is `true` while `Agent.runMessages` runs. `busy` is `true` from prompt admission until settlement (RPC and JSON modes) or callback exit (interactive mode). `owed` counts failed prompts that cleared `busy` without emitting a settlement (always `0` in production, used only by the pre-fix `splitFail` variant).
- Cancellation: `cancelled` is the queue abort flag polled by `Agent.runMessages`. `abortRequested` records that an `.abort` event was applied while `busy = true` (including via `Jobs.stop` for `compact`) and stays `true` until the next prompt starts.
- Queues and held shell output: `steering` and `followUp` hold queued user messages in FIFO order. `pendingBash` holds bash records that finished while `busy = true`, in completion order.
- Compaction: `compacting` is `true` from kernel compaction admission through its matching release (interactive threshold compaction runs inside an admitted prompt without setting it). `manual` is `true` from manual compaction admission through its matching release (before the RPC response once the inner operation starts, or in the outer `finally` on an earlier failure). `compactGen` counts started compactions so each `compactEnd gen` matches only the latest compaction.
:::
:::LeanPiDocs.pair LeanPi.Lifecycle.LifecycleState.init -docstrings -comments
The initial state `LifecycleState.init` starts idle (`running = false`, `busy = false`, `compacting = false`, `manual = false`, `owed = 0`, `compactGen = 0`) with empty queues and no held bash records.
:::
::::

Together, the `private mk` constructor and the elaborated-term constructor audit in `LeanPi.lean` block runtime modules from constructing or updating a `LifecycleState` directly.

::::definition "lifecycle_events" (parent := "lifecycle_kernel") (lean := "LeanPi.Lifecycle.QueueMode, LeanPi.Lifecycle.Event") (uses := "lifecycle_state")
:::LeanPiDocs.pair LeanPi.Lifecycle.QueueMode -docstrings -comments
`QueueMode` selects whether a drain or continuation removes only the head message (`oneAtATime`) or the entire queue (`all`).
:::
:::LeanPiDocs.pair LeanPi.Lifecycle.Event -docstrings -comments
Every operation on the shared run state is one of seventeen constructors of `Event α β`:

- Queue operations: `enqueue followUp message` appends to one queue. `clear` empties both queues. `drain mode steering` removes either the head (`QueueMode.oneAtATime`) or the whole queue (`QueueMode.all`).
- Agent loop boundaries: `runBegin` and `runEnd` bracket `Agent.runMessages`. `abort` sets `cancelled` and, when `busy = true`, sets `abortRequested`.
- Prompt admission and exit: `prompt behavior message` checks `busy` and either queues, rejects, or allows preflight. `start` claims `busy` and resets `abortRequested`. `abandon` clears `busy` if writing the start acknowledgement fails or an interactive prompt exits. `settle` and `fail` finish a run. `emitOwed` replays the pre-fix `splitFail` path.
- Bash records: `record r` holds `r` while `busy = true` or flushes immediately while idle. `flushHeld` releases all held records. `restore records` prepends unwritten records after a write failure.
- Compaction: `compactBegin manual` increments `compactGen` and returns `compactionBegan gen` on successful admission (otherwise returning `rejectedBusy` or `rejectedCompacting`). `compactEnd gen` clears `compacting` and `manual` when `gen` matches `compactGen`.
:::
::::

::::definition "lifecycle_effects" (parent := "lifecycle_kernel") (lean := "LeanPi.Lifecycle.Effect") (uses := "lifecycle_events")
:::LeanPiDocs.pair LeanPi.Lifecycle.Effect -docstrings -comments
Every instruction returned by the kernel to the IO caller is one of fourteen constructors of `Effect α β`.
The caller emits `started` or `settled aborted`, runs a continuation turn with `continue messages drainFollowUp steering`, writes `flush held next`, delivers or clears queued messages (`delivered`, `cleared`), records a compaction number (`compactionBegan gen`), or returns an error on `alreadyRunning`, `rejectedBusy`, or `rejectedCompacting`.
:::
::::

## The transition function

::::definition "lifecycle_step" (parent := "lifecycle_kernel") (lean := "LeanPi.Lifecycle.Variant.real, LeanPi.Lifecycle.lifecycleStep") (uses := "lifecycle_state, lifecycle_events, lifecycle_effects")
:::LeanPiDocs.pair LeanPi.Lifecycle.Variant.real -docstrings -comments
Production passes `Variant.real`, where every pre-fix and mutant switch in `Variant` is `false`.
:::
:::LeanPiDocs.pair LeanPi.Lifecycle.lifecycleStep -docstrings -comments
Given a `Variant` $`v`, a state $`s`, and an `Event` $`e`, `lifecycleStep v s e` returns the next state and an `Effect`.

Main transitions under `Variant.real`:

- `abort` keeps both queues intact and sets `abortRequested` when busy. When `running = false`, `runBegin` sets `running := true` and copies `abortRequested` into `cancelled` (otherwise it returns `.alreadyRunning`).
- `start` refuses while `busy` or `manual` is `true`, and otherwise sets `busy := true` and clears `abortRequested`.
- `settle` flushes nonempty `pendingBash` first (even if idle). Otherwise, when `busy = true`, it refuses to continue if `stopped`, drains steering before follow-up inside the same step, or clears `busy` and emits `settled`.
- `fail` returns `.none` when idle. When `busy = true`, it flushes nonempty `pendingBash` if `writeHeld = true`, and otherwise clears `busy` and emits `settled` in one step.
- `compactBegin true` refuses while `busy` or `manual` is `true`, and otherwise increments `compactGen`. `compactEnd gen` clears the flags only when `gen = s.compactGen`.
:::
::::

The boolean switches of `Variant` exist only to replay pre-fix bugs (`abortContinues`, `splitFail`, `failKeepsBash`, `separateDrain`, `staleCompactEnd`) and deliberate mutants without editing production logic.
When a prompt is active and `pendingBash` is nonempty, `settle` (and `fail` with `writeHeld = true`) handle held bash records in two steps: the first call empties `pendingBash` and returns `flush s.pendingBash none` while `busy` stays `true`.
The caller writes those records to the session file (`RpcSession.lean:346-370`, `93-104`) and calls `settle` (or `fail`) again.
Once `pendingBash` is empty, `settle` continues with queued messages or clears `busy` and emits `settled`, and `fail` clears `busy` and emits `settled`.

# Kernel properties

The production theorems in `LeanPi/LifecycleTheorems.lean` hold for event sequences of arbitrary length that satisfy each theorem's hypotheses on `lifecycleStep .real`.
One additional theorem (`reportsQueued_continuations`, row L6) proves the continuation property on the alternative variant `reportsQueued`.
Each pinned theorem's axioms are checked with `#print axioms` in `LeanPi/Verified.lean`, confirming that every proof depends only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and uses no `sorry`.

## Single-flight admission and interactive command guard (L1, R6)

::::theorem "thm_run_begin_single" (parent := "lifecycle_properties") (lean := "LeanPi.Lifecycle.real_runBegin_single") (uses := "lifecycle_step")
:::LeanPiDocs.pair LeanPi.Lifecycle.real_runBegin_single (part := "signature") -docstrings -comments
For every state $`s` with $`s.\mathsf{running} = \mathsf{true}`, applying `.runBegin` under `Variant.real` leaves $`s` unchanged and returns `.alreadyRunning`.
:::
::::

::::theorem "thm_start_single" (parent := "lifecycle_properties") (lean := "LeanPi.Lifecycle.real_start_single") (uses := "lifecycle_step")
:::LeanPiDocs.pair LeanPi.Lifecycle.real_start_single (part := "signature") -docstrings -comments
For every state $`s` with $`s.\mathsf{busy} = \mathsf{true}`, applying `.start` under `Variant.real` leaves $`s` unchanged and returns `.rejectedBusy`.
:::
::::

:::proof "thm_run_begin_single"
Unfolding `lifecycleStep .real` on `.runBegin` with `s.running = true` takes the refusal branch directly.
:::

:::proof "thm_start_single"
Unfolding `lifecycleStep .real` on `.start` with `s.busy = true` takes the `.rejectedBusy` branch directly.
:::

Both L1 lemmas depend only on `[propext]`.
Applying them to the running agent assumes `Std.Mutex` exclusion and that callers act on `.alreadyRunning` and `.rejectedBusy`.

In interactive mode, candidate race R6 asked whether a user slash command could overwrite the session `IO.Ref` while a background worker runs a prompt or compaction.

::::definition "interactive_refused_while_running" (parent := "lifecycle_properties")
:::LeanPiDocs.sourcePair "LeanPi.Interactive.refusedWhileRunning" (path := "LeanPi/Interactive.lean") (startLine := 295) (endLine := 301) (hash := "e5f64bb169b34b2c")
`busyCommands` lists all twelve slash commands that wait while an interactive request or compaction is running, and `refusedWhileRunning` checks `running && gate.contains cmd`.
:::
:::LeanPiDocs.sourcePair "R6 sessionCommands #guard" (path := "LeanPi/Verified.lean") (startLine := 182) (endLine := 187) (hash := "12205878572df45a")
`LeanPi/Verified.lean:182-187` checks with `#guard` that all ten session-mutating commands (`/new`, `/resume`, `/tree`, `/model`, `/name`, `/fork`, `/thinking`, `/compact`, `/reload`, `/trust`) are refused when `running = true` and allowed when `running = false`.
:::
::::

Row R6 is an enumerated `#guard` combined with hand inspection of interactive cycle keys, menus, and worker `IO.Ref` cleanup (D8), not a full TUI concurrency theorem.

## Mutual exclusion between a prompt and manual compaction (L2, R8)

::::theorem "thm_exclusion" (parent := "lifecycle_properties") (lean := "LeanPi.Lifecycle.Reachable, LeanPi.Lifecycle.real_exclusion") (uses := "lifecycle_step")
:::LeanPiDocs.pair LeanPi.Lifecycle.Reachable -docstrings -comments
`Reachable v s` holds when some finite sequence of events reaches state `s` from `LifecycleState.init` under variant `v`.
:::
:::LeanPiDocs.pair LeanPi.Lifecycle.real_exclusion (part := "signature") -docstrings -comments
For every state $`s` reachable from `LifecycleState.init` by any finite sequence of events under `Variant.real`, $`s.\mathsf{busy}` and $`s.\mathsf{manual}` are never both `true`:
$$`\neg (s.\mathsf{busy} = \mathsf{true} \;\wedge\; s.\mathsf{manual} = \mathsf{true}).`
:::
::::

::::theorem "thm_compact_end_own" (parent := "lifecycle_properties") (lean := "LeanPi.Lifecycle.real_compactEnd_own") (uses := "lifecycle_step")
:::LeanPiDocs.pair LeanPi.Lifecycle.real_compactEnd_own (part := "signature") -docstrings -comments
For every state $`s` and every generation number $`\mathsf{gen} \neq s.\mathsf{compactGen}`, applying `.compactEnd gen` under `Variant.real` leaves $`s` unchanged and returns `.none`.
:::
::::

:::proof "thm_exclusion"
`real_exclusion` proceeds by induction on `Reachable .real s`.
In `LifecycleState.init`, both `busy` and `manual` are `false`.
In the step case, case analysis on all 17 events shows that `.start` sets `busy := true` only when `s.manual = false`, and `.compactBegin true` sets `manual := true` only when `s.busy = false`.
:::

:::proof "thm_compact_end_own"
Unfolding `lifecycleStep` under `Variant.real` (where `staleCompactEnd = false`) with `gen ≠ s.compactGen` takes the `else` branch and returns `(s, .none)`.
:::

Manual compaction summarizes the conversation history and appends a compaction entry.
If a prompt ran during manual compaction, the model could read a stale transcript or interleave new messages with the summary.
The generation check (`real_compactEnd_own`) stops a delayed `finally` block from an older `compact` task from clearing `manual` while a newer compaction runs (R8, D17).

Applying these pure theorems to the running agent assumes `Std.Mutex` exclusion and callers obeying `.rejectedBusy` and `.rejectedCompacting`.
On RPC paths that reach `Runtime.compact`'s inner release, the kernel clears `manual` before `compaction_end` and the RPC response reach stdout (a failure before the inner operation starts sends an error response and releases admission in the outer `finally`, D17).
Interactive admission and release rely on `InteractiveProvider.lean:68-70, 243-253` calling `.start` / `.abandon` and `.compactBegin true` / `.compactEnd gen`.

## RPC abort and interactive interrupt (L3, L4, R1)

::::theorem "thm_abort" (parent := "lifecycle_properties") (lean := "LeanPi.Lifecycle.real_abort_stops_run") (uses := "lifecycle_step")
:::LeanPiDocs.pair LeanPi.Lifecycle.real_abort_stops_run (part := "signature") -docstrings -comments
For every state $`s : \mathsf{LifecycleState}\;\alpha\;\beta` under `Variant.real`:

1. If $`s.\mathsf{busy} = \mathsf{true}`, then `.abort` sets `abortRequested = true`.
2. `.abort` leaves both `steering` and `followUp` unchanged.
3. If $`s.\mathsf{abortRequested} = \mathsf{true}`, then `.settle` never returns `.continue`.
4. If $`s.\mathsf{abortRequested} = \mathsf{true}` and `.settle` returns `.settled b`, then $`b = \mathsf{true}`.
5. If $`s.\mathsf{abortRequested} = \mathsf{true}` and $`s.\mathsf{running} = \mathsf{false}`, then `.runBegin` sets `cancelled = true`.
6. If $`s.\mathsf{abortRequested} = \mathsf{true}` and $`e \neq \mathsf{.start}`, then applying $`e` keeps `abortRequested = true`.
:::
::::

::::theorem "thm_interrupt_clears" (parent := "lifecycle_properties") (lean := "LeanPi.Lifecycle.real_interrupt_clears") (uses := "lifecycle_step")
:::LeanPiDocs.pair LeanPi.Lifecycle.real_interrupt_clears (part := "signature") -docstrings -comments
For every state $`s`, applying the two-event trace `[.clear, .abort]` under `Variant.real` empties both `steering` and `followUp` and sets `cancelled = true` (row L4).
:::
::::

:::proof "thm_abort"
Each conjunct follows directly by unfolding `lifecycleStep .real` on the named event (and by case analysis on all 17 events for the preservation of `abortRequested` when `e ≠ .start`).
:::

:::proof "thm_interrupt_clears"
Direct unfolding of `trace .real s [.clear, .abort]` and `lifecycleStep .real`: `.clear` empties both queues and `.abort` preserves them while setting `cancelled := true`.
:::

When an RPC abort acquires the lifecycle mutex before settlement, settlement stops the current run, reports it as aborted, and leaves any still-queued follow-up in the queue (R1, D2).
In interactive mode, when the `app.interrupt` key binding (Escape by default) reaches the running branch past overlay and completion handlers (`LeanPi/Interactive.lean:471-495`), it calls `.clear` and `.abort` in that order; other UI key paths and interleavings are not covered by `real_interrupt_clears`.

What `real_abort_stops_run` does not cover: `Runtime.cancelled` stays lock-free for readers (D11).
Inside an active turn, `Agent.runMessages` polls cancellation before it drains steering and follow-up messages (`LeanPi/Agent.lean:185-189, 220-228`), so an abort arriving in that window can precede one drain (one message in `.oneAtATime` mode, or the whole queue in `.all` mode; D2).

## Queue conservation and atomic continuations (L5, R7)

::::theorem "thm_conservation" (parent := "lifecycle_properties") (lean := "LeanPi.Lifecycle.trace, LeanPi.Lifecycle.real_conservation") (uses := "lifecycle_step")
:::LeanPiDocs.pair LeanPi.Lifecycle.trace -docstrings -comments
`trace v s es` applies the event list `es` in order from state `s` under variant `v`, returning the final state and each event paired with its effect.
:::
:::LeanPiDocs.pair LeanPi.Lifecycle.real_conservation (part := "signature") -docstrings -comments
For every starting state $`s` and finite event list $`es`, the multiset of messages accepted during `trace .real s es` together with initial `s.steering` and `s.followUp` is a permutation (`List.Perm`) of the messages released during the trace (delivered, continued, or cleared) together with the final `steering` and `followUp` queues (row L5).
:::
::::

::::theorem "thm_continue_delivers" (parent := "lifecycle_properties") (lean := "LeanPi.Lifecycle.real_continue_delivers") (uses := "lifecycle_step")
:::LeanPiDocs.pair LeanPi.Lifecycle.real_continue_delivers (part := "signature") -docstrings -comments
For every state $`s`, flags $`i, a`, and queue modes $`sm, fm`, whenever `lifecycleStep .real s (.settle i a sm fm)` returns `.continue ms d st`, the claimed message batch is nonempty ($`ms \neq []`) and no separate drain is requested ($`d = \mathsf{false}`, row R7).
:::
::::

:::proof "thm_conservation"
Inducts on `es` generalizing `s`.
Each event either leaves both queues unchanged, appends one accepted message, clears both queues (releasing their contents), or removes a non-empty prefix via `take`/`keep` (whose append equals the original queue) and releases it in `.delivered` or `.continue`.
:::

:::proof "thm_continue_delivers"
Unfolding `lifecycleStep .real` on `.settle` shows `.continue` is emitted only when either `s.steering` or `s.followUp` is nonempty, taking `take mode q` which is nonempty (`take_eq_nil`) and setting `drainFollowUp := false`.
:::

`real_conservation` guarantees that the kernel itself never drops or duplicates a queued message before handoff; once a message is handed off, an `IO` session-append failure can still drop it without re-queuing (D29).
`real_continue_delivers` closes race R7 by claiming the continuation batch inside `.settle`, so a `clear_queue` command arriving afterward cannot leave the new turn empty.

## Settlement order and bash hold-and-flush (L7, L8, R2, R4)

::::theorem "thm_settled_once" (parent := "lifecycle_properties") (lean := "LeanPi.Lifecycle.ack, LeanPi.Lifecycle.Alternates, LeanPi.Lifecycle.real_settled_once") (uses := "lifecycle_step")
:::LeanPiDocs.pair LeanPi.Lifecycle.ack -docstrings -comments
`ack` maps `.started` to `some true`, `.settled _` to `some false`, and every other effect to `none`.
:::
:::LeanPiDocs.pair LeanPi.Lifecycle.Alternates -docstrings -comments
`Alternates busy seq` requires `seq` to alternate `true` (start) and `false` (settlement), starting from the current `busy` flag.
:::
:::LeanPiDocs.pair LeanPi.Lifecycle.real_settled_once (part := "signature") -docstrings -comments
For every state $`s` with $`s.\mathsf{owed} = 0` and every event list $`es` that does not contain `.abandon`, the filtered sequence of starts and settlements produced by `trace .real s es` satisfies `Alternates s.busy`.
Starting from idle ($`s.\mathsf{busy} = \mathsf{false}`), `.started` and `.settled _` strictly alternate: no second prompt starts before the first settles, and no prompt settles twice.
:::
::::

::::theorem "thm_record_held" (parent := "lifecycle_properties") (lean := "LeanPi.Lifecycle.real_record_held") (uses := "lifecycle_step")
:::LeanPiDocs.pair LeanPi.Lifecycle.real_record_held (part := "signature") -docstrings -comments
For every state $`s` with $`s.\mathsf{busy} = \mathsf{true}` and every bash record $`r`, applying `.record r` under `Variant.real` returns `.none` and appends `r` to `s.pendingBash` (row L8).
:::
::::

::::theorem "thm_settled_after_flush" (parent := "lifecycle_properties") (lean := "LeanPi.Lifecycle.real_settled_after_flush") (uses := "lifecycle_step")
:::LeanPiDocs.pair LeanPi.Lifecycle.real_settled_after_flush (part := "signature") -docstrings -comments
For every reachable state $`s` under `Variant.real`, every event $`e` other than `.fail a false` (the failed-flush exit), and every $`b : \mathsf{Bool}`, if `(lifecycleStep .real s e).2 = .settled b`, then $`s.\mathsf{pendingBash} = []` (rows L8 and R4).
:::
::::

:::proof "thm_settled_once"
The helper lemma `ack_step` proves by case analysis on `e ≠ .abandon` that `s.owed = 0` is preserved and that `s.busy` flips from `false` to `true` only on `.started`, from `true` to `false` only on `.settled _`, and stays unchanged otherwise.
`real_settled_once` then follows by induction on `es`, generalizing `s`.
:::

:::proof "thm_record_held"
Direct simplification of `lifecycleStep .real` on `.record r` with `s.busy = true`.
:::

:::proof "thm_settled_after_flush"
`not_owed` shows `s.owed = 0` for every reachable state under `Variant.real`.
Case analysis on `e` (excluding `.fail a false`) then shows that `.settled b` is returned only in branches where `s.pendingBash = []`.
:::

An RPC client tracks whether the agent is busy from `disposition: "started"` and `agent_settled`.
Before R2 was fixed (D3), a failed prompt could emit `agent_settled` after the next prompt had already been acknowledged, so a client could treat a live run as finished.
The hypothesis `.abandon ∉ es` excludes the case where writing the `started` acknowledgement itself throws an IO error (`LeanPi/Rpc.lean:64-66`).
Applying `real_settled_once` to the running RPC server also assumes the caller emits `started` and `agent_settled` inside `Queues.applyWith` and that stdout delivers them in order.
`real_settled_once` proves safety (at most one settlement per start); eventual settlement (L9) is checked by the Veil model in Chapter 6.
Similarly, `real_settled_after_flush` proves that `s.pendingBash` is empty on any reachable settling step other than `.fail a false`.
Physical write-before-settlement comes from the caller in `LeanPi/RpcSession.lean` executing the `.flush` effect before settling when the session append succeeds; on a failed append, LeanPi restores the unwritten suffix and settles via `.fail a false` (D5).

## Continuations belong to their run: fails on production (L6, R3)

The desired property (L6) is: whenever an event from a reachable state emits `.settled false` (a settlement reported as not aborted), both `steering` and `followUp` are empty.
This property *fails* on production (`Variant.real`), and LeanPi keeps this behavior to match Pi 1.5.2 (D4).
When a prompt is active with empty `pendingBash` and an exception escapes the agent call while messages are queued and no abort arrived, `lifecycleStep .real` handles `.fail false true` by clearing `busy`, emitting `.settled false`, and leaving both queues unchanged.

::::definition "counterexample_l6" (parent := "lifecycle_properties") (lean := "LeanPi.Lifecycle.Traces.steeringAcrossRuns") (uses := "lifecycle_step")
:::LeanPiDocs.pair LeanPi.Lifecycle.Traces.steeringAcrossRuns -docstrings -comments
*Counterexample on `Variant.real`.*
The trace `steeringAcrossRuns` replays the failure in eight events:

1. Run 1 starts (`.start`, `.runBegin`) and accepts steering message `7` via `.prompt (some false) 7`, which returns `.queued`.
2. The agent call exits with an escaping exception (`.runEnd`, `.fail false true`). Because no abort arrived and `pendingBash` is empty, `lifecycleStep .real` emits `.settled false` while `7` stays in `steering`.
3. Run 2 starts (`.start`, `.runBegin`) and calls `.drain .oneAtATime true`, which returns `.delivered [7]`.
:::
:::LeanPiDocs.sourcePair "L6 expected effects #guard" (path := "LeanPi/LifecycleTraces.lean") (startLine := 214) (endLine := 217) (hash := "64742cefb1bf7411")
The pinned `#guard` in `LeanPi/LifecycleTraces.lean:214-217` checks at build time that `effects Variant.real steeringAcrossRuns` equals `[.started, .began, .queued, .none, .settled false, .started, .began, .delivered [7]]` and leaves `steering` empty after run 2 drains it.
:::
::::

On the passing variant `reportsQueued`, a `.fail` step that reaches settlement while messages are queued emits `.settled true` instead of `.settled false`, so L6 holds as a theorem.

::::theorem "thm_continuations_l6" (parent := "lifecycle_properties") (lean := "LeanPi.Lifecycle.reportsQueued, LeanPi.Lifecycle.reportsQueued_continuations") (uses := "lifecycle_step")
:::LeanPiDocs.pair LeanPi.Lifecycle.reportsQueued -docstrings -comments
`reportsQueued` turns on `failReportsQueued := true` (keeping `splitFail := false`) so a settling `.fail` step with nonempty queues reports `aborted = true`.
:::
:::LeanPiDocs.pair LeanPi.Lifecycle.reportsQueued_continuations (part := "signature") -docstrings -comments
Under the variant `reportsQueued`, for every reachable state $`s` and every event $`e`, if `(lifecycleStep reportsQueued s e).2 = .settled false`, then both $`s.\mathsf{steering} = []` and $`s.\mathsf{followUp} = []`.
:::
::::

:::proof "thm_continuations_l6"
`not_owed` shows `s.owed = 0` for every reachable state under `reportsQueued` (`splitFail = false`).
Case analysis on `e` then shows that `.settled false` can be emitted only when both `s.steering` and `s.followUp` are empty.
:::

In `steeringAcrossRuns`, run 2 drains message `7` from the steering queue even though run 1 settled with `aborted = false`.
Queue conservation (`real_conservation`, L5) accounts for every accepted message: each occurrence remains queued, is explicitly cleared, or is handed off once by a drain or continuation.
It does not bind a message to the run in which it was queued (D29).
Even under `reportsQueued`, if appending a drained message to the session file throws an IO error after kernel handoff, the message is dropped and not re-queued (D29).
