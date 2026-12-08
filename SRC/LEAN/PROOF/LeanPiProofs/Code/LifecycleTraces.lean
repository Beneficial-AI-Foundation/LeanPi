import PROOF.LeanPiProofs.Code.LifecycleTheorems

/-!
# Lifecycle traces checked at build time

Concrete event lists run through `lifecycleStep`, with natural numbers as messages and bash
records. Each `#guard` is a row part of the verification ledger (`FV-LEDGER.md`), named by the
`ledger:` comment above it:

- a canary shows that the states a property talks about are reached;
- a mutant shows that a named variant of the kernel breaks the property;
- a pinned failure shows a property that production does not have, with the variant that has it.
-/

namespace LeanPi.Lifecycle.Traces

open LeanPi.Lifecycle

abbrev S := LifecycleState Nat Nat
abbrev E := Event Nat Nat

/-- The effects of `events` from the initial state. -/
def effects (v : Variant) (events : List E) : List (Effect Nat Nat) :=
  (trace v (LifecycleState.init : S) events).2.map Prod.snd

/-- The state after `events`. -/
def final (v : Variant) (events : List E) : S :=
  (trace v (LifecycleState.init : S) events).1

/-- The end of a run with both queues one at a time. -/
def settle (interrupted aborted : Bool := false) : E := .settle interrupted aborted .oneAtATime .oneAtATime

/-- The start/settle sequence of `events`, as in `settled_once`. -/
def acks (v : Variant) (events : List E) : List Bool :=
  (effects v events).filterMap ack

/-- Whether a start/settle sequence alternates from idle. -/
def alternates : Bool → List Bool → Bool
  | _, [] => true
  | false, true :: rest => alternates true rest
  | true, false :: rest => alternates false rest
  | _, _ => false

/-- Whether some settlement reported as not aborted left a queued message: `continuations`
fails. -/
def strandsQueued (v : Variant) (events : List E) : Bool := Id.run do
  let mut s : S := .init
  for e in events do
    let (next, effect) := lifecycleStep v s e
    if effect == .settled false && !(s.steering.isEmpty && s.followUp.isEmpty) then return true
    s := next
  return false

/-- Whether some settlement left a held bash record unwritten: `settled_after_flush` fails. -/
def settlesHolding (v : Variant) (events : List E) : Bool := Id.run do
  let mut s : S := .init
  for e in events do
    let (next, effect) := lifecycleStep v s e
    if (match effect with | .settled _ => true | _ => false) && !s.pendingBash.isEmpty then return true
    s := next
  return false

/-- Whether, after an abort during a run, the run continues or a turn starts uncancelled before
the next prompt starts: `abort_stops_run` fails. -/
def continuesAfterAbort (v : Variant) (events : List E) : Bool := Id.run do
  let mut s : S := .init
  let mut aborted := false
  for e in events do
    let (next, effect) := lifecycleStep v s e
    if effect == .started then aborted := false
    if aborted && (match effect with | .continue _ _ _ => true | _ => false) then return true
    if aborted && e == .runBegin && !next.cancelled then return true
    if e == .abort && s.busy then aborted := true
    s := next
  return false

/-- Whether a turn starts with no new message: `continue_delivers` fails. A continuation that
leaves the drain to a later step is followed here by a `clear_queue` and that drain. -/
def emptyContinuation (v : Variant) (events : List E) : Bool :=
  (effects v events).any fun
    | .continue [] _ _ => true
    | _ => false

/-! ## Variants

Each race's fix is a switch of `Variant`. `fixed r` is production with race `r`'s fix, and
`old r` production with the earlier behaviour; once the fix lands in `Variant.real`, `fixed r` is
production itself. The failed-prompt fixes (R2, R4) build on each other.
-/

def abortFixed : Variant := { Variant.real with abortContinues := false }
def abortOld : Variant := { Variant.real with abortContinues := true }
def failFixed : Variant := { Variant.real with splitFail := false }
def failOld : Variant := { Variant.real with splitFail := true }
def bashFixed : Variant := { Variant.real with splitFail := false, failKeepsBash := false }
def bashOld : Variant := { Variant.real with splitFail := false, failKeepsBash := true }
def drainFixed : Variant := { Variant.real with separateDrain := false }
def drainOld : Variant := { Variant.real with separateDrain := true }
def compactFixed : Variant := { Variant.real with staleCompactEnd := false }
def compactOld : Variant := { Variant.real with staleCompactEnd := true }

/-- Compaction 1 (the `compact` command, then `Runtime.compact` as compaction 2) ends; a prompt
runs and settles; compaction 3 begins; compaction 1's task finally ends compaction 1; a prompt
arrives. -/
def staleEnd : List E :=
  [.compactBegin true, .compactBegin false, .compactEnd 2, .start, settle, .compactBegin true,
    .compactEnd 1, .start]

-- Single flight.

-- ledger: L1 canary
#guard effects Variant.real [.runBegin, .runBegin] == [.began, .alreadyRunning] &&
  effects Variant.real [.start, .start] == [.started, .rejectedBusy]

-- ledger: L1 mutant
#guard effects { runIgnoresRunning := true } [.runBegin, .runBegin] == [.began, .began]

-- Exclusion between a prompt and the `compact` command.

-- ledger: L2 canary
#guard effects Variant.real [.compactBegin true, .start] == [.compactionBegan 1, .rejectedCompacting] &&
  effects Variant.real [.start, .compactBegin true] == [.started, .rejectedBusy]

-- Rejected manual calls cannot acquire a generation and release the first call's ownership.
-- ledger: L2 canary
#guard effects Variant.real [.compactBegin true, .compactBegin true, .start, .compactEnd 1, .start] ==
  [.compactionBegan 1, .rejectedCompacting, .rejectedCompacting, .none, .started]

-- ledger: L2 mutant
#guard (final { compactIgnoresBusy := true } [.start, .compactBegin true]).busy &&
  (final { compactIgnoresBusy := true } [.start, .compactBegin true]).manual

-- RPC abort (row R1): before the fix, the end of a run continued with a follow-up queued
-- before the abort.

-- ledger: L3 canary
#guard (final Variant.real [.start, .enqueue true 1, .abort]).abortRequested &&
  (final Variant.real [.start, .enqueue true 1, .abort]).followUp == [1]

-- ledger: R1 canary
#guard (final Variant.real [.start, .enqueue true 1, .abort]).abortRequested &&
  (final Variant.real [.start, .enqueue true 1, .abort]).followUp == [1]

-- ledger: R1 failing
#guard continuesAfterAbort abortOld [.start, .enqueue true 1, .abort, settle]

-- ledger: R1 verdict
#guard !continuesAfterAbort abortFixed [.start, .enqueue true 1, .abort, settle] &&
  effects abortFixed [.start, .enqueue true 1, .abort, settle] ==
    [.started, .none, .none, .settled true] &&
  (final abortFixed [.start, .enqueue true 1, .abort, settle]).followUp == [1]

-- Before the abort took the lifecycle mutex, settle could see the external flag
-- before the kernel recorded the request. The same kernel runs both schedules.
def lateAbortRecord : List E := [.start, .enqueue true 7, settle false true, .abort]

-- ledger: R1 failing
#guard effects Variant.real lateAbortRecord == [.started, .none, .continue [7] false false, .none] &&
  (final Variant.real lateAbortRecord).followUp.isEmpty

-- ledger: R1 verdict
#guard effects Variant.real [.start, .enqueue true 7, .abort, settle false true] ==
    [.started, .none, .none, .settled true] &&
  (final Variant.real [.start, .enqueue true 7, .abort, settle false true]).followUp == [7]

-- ledger: L3 mutant
#guard continuesAfterAbort { abortFixed with abortForgotten := true }
  [.start, .enqueue true 1, .abort, settle]

-- ledger: R1 mutant
#guard continuesAfterAbort { abortFixed with abortForgotten := true }
  [.start, .enqueue true 1, .abort, settle]

-- Interactive interrupt.

-- ledger: L4 canary
#guard effects Variant.real [.enqueue false 1, .enqueue true 2, .clear, .abort] ==
  [.none, .none, .cleared [1] [2], .none]

-- ledger: L4 mutant
#guard (final { clearKeepsFollowUp := true } [.enqueue true 2, .clear, .abort]).followUp == [2]

-- Queue conservation.

-- ledger: L5 canary
#guard effects Variant.real
    [.enqueue false 1, .start, .prompt (some true) 2, .enqueue true 3, .drain .oneAtATime true,
      .drain .all false, .enqueue false 4, .clear] ==
  [.none, .started, .queued, .none, .delivered [1], .delivered [2, 3], .none, .cleared [4] []]

-- ledger: L5 mutant
#guard effects { drainKeeps := true } [.enqueue false 1, .drain .all true, .drain .all true] ==
  [.none, .delivered [1], .delivered [1]]

-- Continuations belong to their run (rows L6 and R3). A failed prompt settles as not aborted
-- with its queued messages still queued, as in Pi.

-- ledger: L6 canary
#guard effects Variant.real [.start, .enqueue true 1, settle] ==
  [.started, .none, .continue [1] false false]

-- ledger: R3 canary
#guard effects Variant.real [.start, .enqueue true 1, settle] ==
  [.started, .none, .continue [1] false false]

-- ledger: L6 failing
#guard strandsQueued Variant.real [.start, .enqueue true 1, .fail false true, .emitOwed false]

/-- The first run accepts steering and fails. The next run drains that message at startup. -/
def steeringAcrossRuns : List E :=
  [.start, .runBegin, .prompt (some false) 7, .runEnd, .fail false true,
   .start, .runBegin, .drain .oneAtATime true]

-- ledger: L6 failing
#guard effects Variant.real steeringAcrossRuns ==
    [.started, .began, .queued, .none, .settled false, .started, .began, .delivered [7]] &&
  (final Variant.real steeringAcrossRuns).steering.isEmpty

-- ledger: L6 mutant
#guard strandsQueued { LeanPi.Lifecycle.reportsQueued with settleIgnoresQueue := true }
  [.start, .enqueue true 1, settle]

-- ledger: R3 mutant
#guard strandsQueued { LeanPi.Lifecycle.reportsQueued with settleIgnoresQueue := true }
  [.start, .enqueue true 1, settle]

-- Settlement order (row R2): before the fix, a failed prompt cleared `busy` and emitted its
-- settlement in a later step, after the next prompt could be acknowledged.

-- ledger: L7 canary
#guard acks Variant.real [.start, settle, .start, settle] == [true, false, true, false]

-- ledger: R2 canary
#guard acks Variant.real [.start, settle, .start, settle] == [true, false, true, false]

-- ledger: R2 failing
#guard acks failOld [.start, .fail false false, .start, .emitOwed false] == [true, true, false]

-- ledger: R2 verdict
#guard acks failFixed [.start, .fail false true, .start, .emitOwed false] == [true, false, true]

-- ledger: L7 mutant
#guard acks { failFixed with startIgnoresBusy := true } [.start, .start] == [true, true]

-- ledger: R2 mutant
#guard acks { failFixed with startIgnoresBusy := true } [.start, .start] == [true, true]

-- Bash records: held during a run, written before its settlement (row R4): before the fix, a
-- failed prompt settled without writing them.

-- ledger: L8 canary
#guard effects Variant.real [.start, .record 1, settle, settle] ==
  [.started, .none, .flush [1] none, .settled false]

-- ledger: R4 canary
#guard effects Variant.real [.start, .record 1, settle, settle] ==
  [.started, .none, .flush [1] none, .settled false]

-- ledger: R4 failing
#guard settlesHolding bashOld [.start, .record 1, .fail false true, .emitOwed false] &&
  settlesHolding failOld [.start, .record 1, .fail false false, .emitOwed false]

-- ledger: R4 verdict
#guard !settlesHolding bashFixed [.start, .record 1, .fail false true, .fail false true] &&
  effects bashFixed [.start, .record 1, .fail false true, .fail false true] ==
    [.started, .none, .flush [1] none, .settled false]

-- ledger: L8 mutant
#guard effects { bashFixed with recordIgnoresBusy := true } [.start, .record 1] ==
    [.started, .flush [] (some 1)]

-- ledger: R4 mutant
#guard settlesHolding { bashFixed with settleSkipsBash := true } [.start, .record 1, settle]

-- A continuation delivers a message (row R7): before the fix, the end of a run decided to
-- continue in one step and drained the follow-up queue in another, so a `clear_queue` in between
-- left the next turn without a message.

-- ledger: R7 canary
#guard effects Variant.real [.start, .enqueue true 1, settle] ==
    [.started, .none, .continue [1] false false] &&
  effects Variant.real [.start, .enqueue false 1, .enqueue false 2, settle] ==
    [.started, .none, .none, .continue [1] false true]

-- ledger: R7 failing
#guard effects drainOld [.start, .enqueue true 1, settle, .clear, .drain .oneAtATime false] ==
    [.started, .none, .continue [] true false, .cleared [] [1], .delivered []]

-- ledger: R7 verdict
#guard effects drainFixed [.start, .enqueue true 1, settle, .clear] ==
    [.started, .none, .continue [1] false false, .cleared [] []]

-- ledger: R7 mutant
#guard emptyContinuation { drainFixed with continueWhenEmpty := true } [.start, settle]

-- A compaction ends only itself (row R8): before the fix, a compact task's late `finally` ended
-- a newer compaction, and a prompt could start during it.

-- ledger: R8 canary
#guard effects Variant.real [.compactBegin true, .compactBegin false, .compactEnd 2, .compactEnd 1] ==
  [.compactionBegan 1, .compactionBegan 2, .none, .none]

-- ledger: R8 failing
#guard (effects compactOld staleEnd).getLast? == some .started

-- ledger: R8 verdict
#guard (effects compactFixed staleEnd).getLast? == some .rejectedCompacting

-- ledger: R8 mutant
#guard (effects { compactFixed with staleCompactEnd := true } staleEnd).getLast? == some .started

end LeanPi.Lifecycle.Traces
