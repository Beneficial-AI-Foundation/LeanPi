import LeanPi.LifecycleTheorems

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
    if aborted && (match effect with | .continue _ _ => true | _ => false) then return true
    if aborted && e == .runBegin && !next.cancelled then return true
    if e == .abort && s.busy then aborted := true
    s := next
  return false

/-- Whether a turn starts with no new message: `continue_delivers` fails. A continuation that
leaves the drain to a later step is followed here by a `clear_queue` and that drain. -/
def emptyContinuation (v : Variant) (events : List E) : Bool :=
  (effects v events).any fun
    | .continue [] _ => true
    | _ => false

-- Single flight.

-- ledger: L1 canary
#guard effects Variant.real [.runBegin, .runBegin] == [.began, .alreadyRunning] &&
  effects Variant.real [.start, .start] == [.started, .rejectedBusy]

-- ledger: L1 mutant
#guard effects { runIgnoresRunning := true } [.runBegin, .runBegin] == [.began, .began]

-- Exclusion between a prompt and the `compact` command.

-- ledger: L2 canary
#guard effects Variant.real [.compactBegin true, .start] == [.none, .rejectedCompacting] &&
  effects Variant.real [.start, .compactBegin true] == [.started, .rejectedBusy]

-- ledger: L2 mutant
#guard (final { compactIgnoresBusy := true } [.start, .compactBegin true]).busy &&
  (final { compactIgnoresBusy := true } [.start, .compactBegin true]).manual

-- RPC abort: today's run continues with the queued follow-up after an abort.

-- ledger: L3 canary
#guard (final Variant.real [.start, .enqueue true 1, .abort]).abortRequested &&
  (final Variant.real [.start, .enqueue true 1, .abort]).followUp == [1]

-- ledger: L3 failing
#guard continuesAfterAbort Variant.real [.start, .enqueue true 1, .abort, settle] &&
  !continuesAfterAbort { Variant.real with abortContinues := false }
    [.start, .enqueue true 1, .abort, settle]

-- ledger: L3 mutant
#guard continuesAfterAbort { Variant.real with abortContinues := false, abortForgotten := true }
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

-- Continuations belong to their run. A failed prompt settles as not aborted with its queued
-- messages still queued, as in Pi.

-- ledger: L6 canary
#guard effects Variant.real [.start, .enqueue true 1, settle] == [.started, .none, .continue [] true]

-- ledger: L6 failing
#guard strandsQueued Variant.real [.start, .enqueue true 1, .fail false false, .emitOwed false] &&
  !strandsQueued { Variant.real with splitFail := false, failReportsQueued := true }
    [.start, .enqueue true 1, .fail false true]

-- ledger: L6 mutant
#guard strandsQueued
  { Variant.real with splitFail := false, failReportsQueued := true, settleIgnoresQueue := true }
  [.start, .enqueue true 1, settle]

-- Settlement order.

-- ledger: L7 canary
#guard acks Variant.real [.start, settle, .start, settle] == [true, false, true, false]

-- ledger: L7 failing
#guard acks Variant.real [.start, .fail false false, .start, .emitOwed false] == [true, true, false] &&
  acks { Variant.real with splitFail := false } [.start, .fail false true, .start] == [true, false, true]

-- ledger: L7 mutant
#guard acks { Variant.real with splitFail := false, startIgnoresBusy := true } [.start, .start] ==
  [true, true]

-- Bash records: held during a run, written before its settlement.

-- ledger: L8 canary
#guard effects Variant.real [.start, .record 1, settle, settle] ==
  [.started, .none, .flush [1] none, .settled false]

-- ledger: L8 failing
#guard settlesHolding Variant.real [.start, .record 1, .fail false false, .emitOwed false] &&
  !settlesHolding { Variant.real with splitFail := false } [.start, .record 1, .fail false true, .fail false true]

-- ledger: L8 mutant
#guard effects { Variant.real with splitFail := false, recordIgnoresBusy := true } [.start, .record 1] ==
  [.started, .flush [] (some 1)] &&
  settlesHolding { Variant.real with splitFail := false, settleSkipsBash := true } [.start, .record 1, settle]

-- A continuation delivers a message. Today the end of a run decides to continue in one step and
-- drains the follow-up queue in another, so a `clear_queue` in between leaves the turn empty.

-- ledger: R7 canary
#guard effects Variant.real [.start, .enqueue true 1, settle, .drain .oneAtATime false] ==
  [.started, .none, .continue [] true, .delivered [1]]

-- ledger: R7 failing
#guard effects Variant.real [.start, .enqueue true 1, settle, .clear, .drain .oneAtATime false] ==
    [.started, .none, .continue [] true, .cleared [] [1], .delivered []] &&
  effects { Variant.real with separateDrain := false } [.start, .enqueue true 1, settle, .clear] ==
    [.started, .none, .continue [1] false, .cleared [] []]

-- ledger: R7 mutant
#guard emptyContinuation { Variant.real with separateDrain := false, continueWhenEmpty := true }
  [.start, settle]

end LeanPi.Lifecycle.Traces
