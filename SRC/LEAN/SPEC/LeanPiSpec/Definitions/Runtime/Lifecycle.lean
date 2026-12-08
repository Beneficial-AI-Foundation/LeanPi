import CODE.LeanPi.Lifecycle

namespace LeanPi.Lifecycle

variable {α β : Type}

/-- The states that some list of events reaches from the initial state. -/
inductive Reachable (v : Variant) : LifecycleState α β → Prop
  | init : Reachable v .init
  | step {s : LifecycleState α β} (e : Event α β) : Reachable v s → Reachable v (lifecycleStep v s e).1

/-- Apply `events` in order from `s`: the final state and each event with its effect. -/
def «trace» (v : Variant) (s : LifecycleState α β) :
    List (Event α β) → LifecycleState α β × List (Event α β × Effect α β)
  | [] => (s, [])
  | e :: es =>
    let (next, effect) := lifecycleStep v s e
    let (final, rest) := «trace» v next es
    (final, (e, effect) :: rest)

/-- The messages an event put into the queues. -/
def accepted : Event α β × Effect α β → List α
  | (.enqueue _ m, _) => [m]
  | (.prompt _ m, .queued) => [m]
  | _ => []

/-- The messages an event took out of the queues: delivered to a run or removed by a clear. -/
def released : Event α β × Effect α β → List α
  | (_, .delivered ms) => ms
  | (_, .continue ms _ _) => ms
  | (_, .cleared st fu) => st ++ fu
  | _ => []

/-- `some true` for an acknowledged start, `some false` for a settlement. -/
def ack : Effect α β → Option Bool
  | .started => some true
  | .settled _ => some false
  | _ => none

/-- A sequence of starts and settlements that alternates, from a state that is busy iff `busy`. -/
def Alternates : Bool → List Bool → Prop
  | _, [] => True
  | false, true :: rest => Alternates true rest
  | true, false :: rest => Alternates false rest
  | _, _ => False

/-- The variant under which continuations belong to their run: a failed prompt that leaves
queued messages reports its settlement as aborted. -/
def reportsQueued : Variant := { Variant.real with splitFail := false, failReportsQueued := true }

def WorkerEntrySingleFlight : Prop :=
  ∀ {α β : Type} (s : LifecycleState α β) (_h : s.running = true),
    lifecycleStep .real s .runBegin = (s, .alreadyRunning)

def PromptStartSingleFlight : Prop :=
  ∀ {α β : Type} (s : LifecycleState α β) (_h : s.busy = true),
    lifecycleStep .real s .start = (s, .rejectedBusy)

end LeanPi.Lifecycle
