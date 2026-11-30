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

`Variant.real` is the behaviour that production runs. A `Variant` is a set of switches, each off
in production unless `Variant.real` says otherwise: earlier behaviours, kept so that their traces
still fail, and mutants that each break one property. The theorems about the kernel are in
`LeanPi.LifecycleTheorems`.
-/

namespace LeanPi.Lifecycle

/-- How many queued messages one drain takes. -/
inductive QueueMode where
  | oneAtATime | all
  deriving BEq, DecidableEq, Hashable, Repr, Inhabited

/-- Which behaviour `lifecycleStep` follows. Production always passes `Variant.real`. -/
structure Variant where
  /-- After an RPC abort, the end of the run still continues with queued messages, and the next
  turn starts uncancelled. -/
  abortContinues : Bool := false
  /-- A failed prompt clears `busy` in one step and emits its settlement in a later one, without
  writing held bash records. -/
  splitFail : Bool := false
  /-- A failed prompt settles without writing held bash records. -/
  failKeepsBash : Bool := false
  /-- The end of a run decides to continue in one step and drains the follow-up queue in a later
  one. -/
  separateDrain : Bool := false
  /-- The end of any compaction clears the compaction flags, even when a later compaction has
  started since. -/
  staleCompactEnd : Bool := false
  /-- A failed prompt that leaves queued messages reports its settlement as aborted. -/
  failReportsQueued : Bool := false
  -- Mutants.
  /-- `runBegin` ignores an active run. -/
  runIgnoresRunning : Bool := false
  /-- `start` ignores an active run. -/
  startIgnoresBusy : Bool := false
  /-- The `compact` command ignores an active run. -/
  compactIgnoresBusy : Bool := false
  /-- A drain delivers messages without removing them. -/
  drainKeeps : Bool := false
  /-- `clear` empties only the steering queue. -/
  clearKeepsFollowUp : Bool := false
  /-- The end of a run settles even with queued messages. -/
  settleIgnoresQueue : Bool := false
  /-- A bash record is written at once, even during a run. -/
  recordIgnoresBusy : Bool := false
  /-- The end of a run settles without writing held bash records. -/
  settleSkipsBash : Bool := false
  /-- The end of a run continues even with empty queues. -/
  continueWhenEmpty : Bool := false
  /-- An abort does not record that the run was aborted. -/
  abortForgotten : Bool := false
  deriving BEq, DecidableEq, Hashable, Repr, Inhabited

/-- The behaviour that production runs. -/
def Variant.real : Variant :=
  {}

/-- The shared run state. `α` is a queued message and `β` a bash record. -/
structure LifecycleState (α β : Type) where private mk ::
  /-- An `Agent.runMessages` call is active. -/
  running : Bool
  /-- The queue's abort flag, which `Agent.runMessages` polls. -/
  cancelled : Bool
  steering : List α
  followUp : List α
  /-- A prompt owns the adapter until settlement (RPC or JSON) or callback exit (interactive). -/
  busy : Bool
  /-- Bash records that completed while busy, in completion order. -/
  pendingBash : List β
  /-- A compaction is in progress. -/
  compacting : Bool
  /-- The compaction in progress is manual. -/
  manual : Bool
  /-- Failed prompts that cleared `busy` and have not emitted their settlements yet. -/
  owed : Nat
  /-- An RPC abort arrived during the current run. -/
  abortRequested : Bool
  /-- The number of compactions started, which names the latest one. -/
  compactGen : Nat
  deriving DecidableEq, Hashable, Repr

/-- The state at startup: idle, with empty queues. -/
def LifecycleState.init : LifecycleState α β :=
  LifecycleState.mk false false [] [] false [] false false 0 false 0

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
  /-- Release admission after an acknowledgement write fails or an interactive prompt exits. -/
  | abandon
  /-- A bash command finished (`Runtime.recordBash`, inside the lifecycle mutex). -/
  | record (record : β)
  /-- `Runtime.flushPendingBash`, inside the lifecycle mutex. -/
  | flushHeld
  /-- A flush failed: hold the records it did not write again. -/
  | restore (records : List β)
  /-- The end of an RPC run, inside the lifecycle mutex: write held bash records, then continue
  with queued messages or settle. `interrupted` is the process signal flag, `aborted` whether the
  run was aborted, and the modes are the steering and follow-up queue modes. -/
  | settle (interrupted aborted : Bool) (steeringMode followUpMode : QueueMode)
  /-- The prompt task threw (`Rpc.startPrompt`). `writeHeld` asks to write held bash records
  first; it is false once that write has failed. -/
  | fail (aborted writeHeld : Bool)
  /-- The prompt task emits the settlement of a failed run, reporting `aborted`. -/
  | emitOwed (aborted : Bool)
  /-- A compaction starts; `manual` for the RPC `compact` command. -/
  | compactBegin (manual : Bool)
  /-- The compaction that began as number `gen` ends. -/
  | compactEnd (gen : Nat)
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
  /-- Run another turn with `messages`, taken from the steering queue if `steering`. With
  `separateDrain`, `messages` is empty and the caller drains the follow-up queue itself if
  `drainFollowUp`. -/
  | continue (messages : List α) (drainFollowUp steering : Bool)
  /-- Emit the run's settlement. -/
  | settled (aborted : Bool)
  /-- A compaction began as number `gen`. -/
  | compactionBegan (gen : Nat)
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
  match event with
  | .enqueue followUp message =>
    if followUp then ({ s with followUp := s.followUp ++ [message] }, .none)
    else ({ s with steering := s.steering ++ [message] }, .none)
  | .clear =>
    if v.clearKeepsFollowUp then ({ s with steering := [] }, .cleared s.steering [])
    else ({ s with steering := [], followUp := [] }, .cleared s.steering s.followUp)
  | .drain mode steering =>
    let queue := if steering then s.steering else s.followUp
    let rest := if v.drainKeeps then queue else keep mode queue
    if steering then ({ s with steering := rest }, .delivered (take mode queue))
    else ({ s with followUp := rest }, .delivered (take mode queue))
  | .abort =>
    ({ s with cancelled := true, abortRequested := s.abortRequested || (s.busy && !v.abortForgotten) },
      .none)
  | .runBegin =>
    if s.running && !v.runIgnoresRunning then (s, .alreadyRunning)
    else ({ s with running := true, cancelled := s.abortRequested && !v.abortContinues }, .began)
  | .runEnd => ({ s with running := false }, .none)
  | .prompt behavior message =>
    if s.busy then
      match behavior with
      | none => (s, .rejectedBusy)
      | some true => ({ s with followUp := s.followUp ++ [message] }, .queued)
      | some false => ({ s with steering := s.steering ++ [message] }, .queued)
    else (s, .mayStart)
  | .start =>
    if s.busy && !v.startIgnoresBusy then (s, .rejectedBusy)
    else if s.manual then (s, .rejectedCompacting)
    else ({ s with busy := true, abortRequested := false }, .started)
  | .abandon => ({ s with busy := false }, .none)
  | .record r =>
    if s.busy && !v.recordIgnoresBusy then ({ s with pendingBash := s.pendingBash ++ [r] }, .none)
    else ({ s with pendingBash := [] }, .flush s.pendingBash (some r))
  | .flushHeld => ({ s with pendingBash := [] }, .flush s.pendingBash none)
  | .restore records => ({ s with pendingBash := records ++ s.pendingBash }, .none)
  | .settle interrupted aborted steeringMode followUpMode =>
    let stopped := interrupted || (s.abortRequested && !v.abortContinues)
    if !s.pendingBash.isEmpty && !v.settleSkipsBash then
      ({ s with pendingBash := [] }, .flush s.pendingBash none)
    else if !s.busy then (s, .none)
    else if (!(s.steering.isEmpty && s.followUp.isEmpty) || v.continueWhenEmpty) && !stopped &&
        !v.settleIgnoresQueue then
      if v.separateDrain then (s, .continue [] s.steering.isEmpty false)
      else if s.steering.isEmpty then
        ({ s with followUp := keep followUpMode s.followUp }, .continue (take followUpMode s.followUp) false false)
      else
        ({ s with steering := keep steeringMode s.steering }, .continue (take steeringMode s.steering) false true)
    else ({ s with busy := false }, .settled (aborted || stopped))
  | .fail aborted writeHeld =>
    if v.splitFail then ({ s with busy := false, owed := s.owed + 1 }, .none)
    else if !s.busy then (s, .none)
    else if writeHeld && !v.failKeepsBash && !s.pendingBash.isEmpty then
      ({ s with pendingBash := [] }, .flush s.pendingBash none)
    else
      let queued := v.failReportsQueued && !(s.steering.isEmpty && s.followUp.isEmpty)
      ({ s with busy := false }, .settled (aborted || (s.abortRequested && !v.abortContinues) || queued))
  | .emitOwed aborted =>
    if s.owed > 0 then ({ s with owed := s.owed - 1 }, .settled aborted) else (s, .none)
  | .compactBegin manual =>
    if manual && s.busy && !v.compactIgnoresBusy then (s, .rejectedBusy)
    else if manual && s.manual then (s, .rejectedCompacting)
    else
      ({ s with compacting := true, manual := s.manual || manual, compactGen := s.compactGen + 1 },
        .compactionBegan (s.compactGen + 1))
  | .compactEnd gen =>
    if v.staleCompactEnd || gen == s.compactGen then
      ({ s with compacting := false, manual := false }, .none)
    else (s, .none)

end LeanPi.Lifecycle
