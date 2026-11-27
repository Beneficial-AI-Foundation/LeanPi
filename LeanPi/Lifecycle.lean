/-!
# Run lifecycle kernel

The state that RPC mode, JSON mode and interactive mode share across threads while a prompt
runs: whether a run is active, the steering and follow-up queues, the held bash records and
whether a compaction is in progress. The state has a private constructor, so the runtime can
change it only through `lifecycleStep`. `Agent.Queues` holds it in a mutex and applies one event
per critical section.

`lifecycleStep` is pure. It returns the new state and an effect, which tells the caller what to
do: deliver messages, write bash records, acknowledge a prompt or emit a settlement. The caller
performs the effect while it still holds the lock, so the order of effects is the order of
events.

Each event matches one critical section of the runtime (the file and function are named on each
constructor). The RPC runtime also holds its `lifecycle` mutex around a prompt, a bash record and
the end of a run, so several events can run back to back without other lifecycle work in
between. Events that run without that mutex (queue reads and drains, `clear_queue`, abort, the
start and end of `Agent.runMessages`, the error exit of a prompt task) can interleave between
them.

`Variant.real` is the behaviour that production runs. The other variants are earlier behaviours,
kept so that their traces still fail, and mutants that break one property each. The theorems
about the kernel are in `LeanPi.LifecycleTheorems`.
-/

namespace LeanPi.Lifecycle

/-- How many queued messages one drain takes. -/
inductive QueueMode where
  | oneAtATime | all
  deriving BEq, DecidableEq, Hashable, Repr, Inhabited

/-- Which behaviour `lifecycleStep` follows. Production always passes `real`. -/
inductive Variant where
  | real
  deriving BEq, DecidableEq, Hashable, Repr, Inhabited

/-- The shared run state. `α` is a queued message and `β` a bash record. -/
structure LifecycleState (α β : Type) where private mk ::
  /-- An `Agent.runMessages` call is active. -/
  running : Bool
  /-- The queue's abort flag, which `Agent.runMessages` polls. -/
  cancelled : Bool
  steering : List α
  followUp : List α
  /-- RPC and JSON mode: a prompt has started and has not settled. -/
  busy : Bool
  /-- Bash records that completed while busy, in completion order. -/
  pendingBash : List β
  /-- A compaction is in progress. -/
  compacting : Bool
  /-- The compaction in progress is the RPC `compact` command. -/
  manual : Bool
  /-- A failed prompt cleared `busy` and has not emitted its settlement yet. -/
  owed : Bool
  deriving DecidableEq, Hashable, Repr

/-- The state at startup: idle, with empty queues. -/
def LifecycleState.init : LifecycleState α β :=
  LifecycleState.mk false false [] [] false [] false false false

instance : Inhabited (LifecycleState α β) := ⟨LifecycleState.init⟩

/-- An operation on the shared state. Each constructor names the code that applies it. -/
inductive Event (α β : Type) where
  /-- `Queues.enqueue`: queue a steering or follow-up message. -/
  | enqueue (followUp : Bool) (message : α)
  /-- `Queues.pending true` (`clear_queue`, session reset and switch, shutdown). -/
  | clear
  /-- `Queues.drain`: take one queued message, or all of them, from one queue. -/
  | drain (mode : QueueMode) (steering : Bool)
  /-- `Queues.abort`. -/
  | abort
  /-- The start of `Agent.runMessages`. -/
  | runBegin
  /-- The end of `Agent.runMessages`. -/
  | runEnd
  /-- An RPC `prompt`, inside the lifecycle mutex: queue it, reject it or let it start.
  `behavior` is `some true` for `followUp`, `some false` for `steer`. -/
  | prompt (behavior : Option Bool) (message : α)
  /-- The prompt passed preflight (RPC), or JSON mode runs its next prompt: the run starts. -/
  | start
  /-- The `started` acknowledgement could not be written. -/
  | abandon
  /-- A bash command finished (`Runtime.recordBash`, inside the lifecycle mutex). -/
  | record (record : β)
  /-- `Runtime.flushPendingBash`, inside the lifecycle mutex. -/
  | flushHeld
  /-- A flush failed: hold the records it did not write again. -/
  | restore (records : List β)
  /-- The end of an RPC run, inside the lifecycle mutex: write held bash records, then continue
  with queued messages or settle. `interrupted` is the process signal flag and `aborted` the
  value the settlement reports. -/
  | settle (interrupted aborted : Bool)
  /-- The prompt task threw (`Rpc.startPrompt`). -/
  | fail
  /-- The prompt task emits the settlement of a failed run, reporting `aborted`. -/
  | emitOwed (aborted : Bool)
  /-- A compaction starts; `manual` for the RPC `compact` command. -/
  | compactBegin (manual : Bool)
  /-- A compaction ends. -/
  | compactEnd
  deriving DecidableEq, Repr

/-- What the caller does after an event. -/
inductive Effect (α β : Type) where
  | none
  /-- Deliver these messages, in order. -/
  | delivered (messages : List α)
  /-- These messages were removed. -/
  | cleared (steering followUp : List α)
  | began
  | alreadyRunning
  | queued
  /-- An RPC prompt without `streamingBehavior` arrived while busy. -/
  | rejectedBusy
  /-- A compaction is in progress. -/
  | rejectedCompacting
  /-- The prompt may start once it passes preflight. -/
  | mayStart
  /-- Acknowledge the prompt as started. -/
  | started
  /-- Write the held records, in order, then `next` if there is one. -/
  | flush (held : List β) (next : Option β)
  /-- Run another turn; first drain the follow-up queue if `drainFollowUp`. -/
  | continue (drainFollowUp : Bool)
  /-- Emit the run's settlement. -/
  | settled (aborted : Bool)
  deriving DecidableEq, Repr

/-- The messages one drain takes from `queue`. -/
def take (mode : QueueMode) (queue : List α) : List α :=
  match mode with
  | .all => queue
  | .oneAtATime => queue.take 1

/-- The messages one drain leaves in `queue`. -/
def keep (mode : QueueMode) (queue : List α) : List α :=
  match mode with
  | .all => []
  | .oneAtATime => queue.drop 1

/-- The kernel: apply `event` to `s` under variant `v`. -/
def lifecycleStep (v : Variant) (s : LifecycleState α β) (event : Event α β) :
    LifecycleState α β × Effect α β :=
  let _ := v
  match event with
  | .enqueue followUp message =>
    if followUp then ({ s with followUp := s.followUp ++ [message] }, .none)
    else ({ s with steering := s.steering ++ [message] }, .none)
  | .clear => ({ s with steering := [], followUp := [] }, .cleared s.steering s.followUp)
  | .drain mode steering =>
    if steering then ({ s with steering := keep mode s.steering }, .delivered (take mode s.steering))
    else ({ s with followUp := keep mode s.followUp }, .delivered (take mode s.followUp))
  | .abort => ({ s with cancelled := true }, .none)
  | .runBegin =>
    if s.running then (s, .alreadyRunning)
    else ({ s with running := true, cancelled := false }, .began)
  | .runEnd => ({ s with running := false }, .none)
  | .prompt behavior message =>
    if s.busy then
      match behavior with
      | none => (s, .rejectedBusy)
      | some true => ({ s with followUp := s.followUp ++ [message] }, .queued)
      | some false => ({ s with steering := s.steering ++ [message] }, .queued)
    else (s, .mayStart)
  | .start =>
    if s.busy then (s, .rejectedBusy)
    else if s.manual then (s, .rejectedCompacting)
    else ({ s with busy := true }, .started)
  | .abandon => ({ s with busy := false }, .none)
  | .record r =>
    if s.busy then ({ s with pendingBash := s.pendingBash ++ [r] }, .none)
    else ({ s with pendingBash := [] }, .flush s.pendingBash (some r))
  | .flushHeld => ({ s with pendingBash := [] }, .flush s.pendingBash none)
  | .restore records => ({ s with pendingBash := records ++ s.pendingBash }, .none)
  | .settle interrupted aborted =>
    if !s.pendingBash.isEmpty then ({ s with pendingBash := [] }, .flush s.pendingBash none)
    else if !s.busy then (s, .none)
    else if !(s.steering.isEmpty && s.followUp.isEmpty) && !interrupted then
      (s, .continue s.steering.isEmpty)
    else ({ s with busy := false }, .settled aborted)
  | .fail => ({ s with busy := false, owed := true }, .none)
  | .emitOwed aborted =>
    if s.owed then ({ s with owed := false }, .settled aborted) else (s, .none)
  | .compactBegin manual =>
    if manual && s.busy then (s, .rejectedBusy)
    else ({ s with compacting := true, manual := s.manual || manual }, .none)
  | .compactEnd => ({ s with compacting := false, manual := false }, .none)

end LeanPi.Lifecycle
