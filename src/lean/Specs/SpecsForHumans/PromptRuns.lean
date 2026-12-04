import Specs.SecondarySpecs.Runtime.Lifecycle

namespace Specs.PromptRuns

open LeanPi LeanPi.Lifecycle

/-- PRIMARY SPEC
The run kernel refuses a second worker entry if a worker is already running and keeps the
state unchanged.
-/
def oneWorker : Prop :=
  ∀ {α β : Type} (s : LifecycleState α β) (_h : s.running = true),
    lifecycleStep .real s .runBegin = (s, .alreadyRunning)

/-- PRIMARY SPEC
The run kernel refuses a new prompt start while the current prompt is active.
-/
def onePrompt : Prop :=
  ∀ {α β : Type} (s : LifecycleState α β) (_h : s.busy = true),
    lifecycleStep .real s .start = (s, .rejectedBusy)

/-- PRIMARY SPEC
In any state reachable by the run kernel, an active prompt and manual history compaction
cannot be in progress at the same time.
-/
def promptExcludesManualCompaction : Prop :=
  ∀ {α β : Type} {s : LifecycleState α β} (_h : Reachable .real s),
    ¬ (s.busy = true ∧ s.manual = true)

/-- PRIMARY SPEC
Aborting an active prompt records the abort and preserves the queues. With the abort
recorded, settlement cannot continue the run, reports an abort if it settles, and cancels
a worker entry while no worker is already running. Only a start can clear the abort flag.
-/
def abortPreservesQueues : Prop :=
  ∀ {α β : Type} (s : LifecycleState α β),
    (s.busy = true → (lifecycleStep .real s .abort).1.abortRequested = true) ∧
    (lifecycleStep .real s .abort).1.steering = s.steering ∧
    (lifecycleStep .real s .abort).1.followUp = s.followUp ∧
    (s.abortRequested = true → ∀ i a sm fm ms d st,
      (lifecycleStep .real s (.settle i a sm fm)).2 ≠ .continue ms d st) ∧
    (s.abortRequested = true → ∀ i a sm fm b,
      (lifecycleStep .real s (.settle i a sm fm)).2 = .settled b → b = true) ∧
    (s.abortRequested = true → s.running = false → (lifecycleStep .real s .runBegin).1.cancelled = true) ∧
    (s.abortRequested = true → ∀ e, e ≠ .start → (lifecycleStep .real s e).1.abortRequested = true)

/-- PRIMARY SPEC
Clearing the two queues and then aborting leaves both queues empty and marks the worker
cancelled.
-/
def clearAndAbort : Prop :=
  ∀ {α β : Type} (s : LifecycleState α β),
    («trace» .real s [.clear, .abort]).1.steering = [] ∧ («trace» .real s [.clear, .abort]).1.followUp = [] ∧
    («trace» .real s [.clear, .abort]).1.cancelled = true

/-- PRIMARY SPEC
Over any sequence of run-kernel events, each accepted message or message already waiting
is still queued, handed to the run, or explicitly cleared.
-/
def queuedMessagesAccountedFor : Prop :=
  ∀ {α β : Type} (s : LifecycleState α β) (es : List (Event α β)),
    ((«trace» .real s es).2.flatMap accepted ++ s.steering ++ s.followUp).Perm
      ((«trace» .real s es).2.flatMap released ++ («trace» .real s es).1.steering ++
        («trace» .real s es).1.followUp)

/-- PRIMARY SPEC
If no settlement is owed at the start and an acknowledgment write does not fail,
start and settlement notifications alternate over any sequence of run-kernel events.
-/
def orderedSettlement : Prop :=
  ∀ {α β : Type} (s : LifecycleState α β) (_ho : s.owed = 0) (es : List (Event α β))
    (_hn : .abandon ∉ es),
    Alternates s.busy ((«trace» .real s es).2.filterMap (ack ∘ Prod.snd))

/-- PRIMARY SPEC
If the run kernel receives a shell command record while a prompt is active, it adds the
record to the end of the held records.
-/
def holdsShellRecords : Prop :=
  ∀ {α β : Type} (s : LifecycleState α β) (_h : s.busy = true) (r : β),
    (lifecycleStep .real s (.record r)).2 = .none ∧
    (lifecycleStep .real s (.record r)).1.pendingBash = s.pendingBash ++ [r]

/-- PRIMARY SPEC
In a reachable state, a settlement leaves no shell records waiting in the run kernel,
except for the failed-write path.
-/
def settlementAfterShellRecords : Prop :=
  ∀ {α β : Type} {s : LifecycleState α β} (_h : Reachable .real s) (e : Event α β)
    (b : Bool) (_hw : ∀ a, e ≠ .fail a false) (_he : (lifecycleStep .real s e).2 = .settled b),
    s.pendingBash = []

/-- PRIMARY SPEC
When a settlement asks the run to continue, it hands over a nonempty message batch in
the same step and requires no later queue drain.
-/
def continuationHasMessages : Prop :=
  ∀ {α β : Type} (s : LifecycleState α β) (i a : Bool) (sm fm : QueueMode)
    (ms : List α) (d st : Bool) (_h : (lifecycleStep .real s (.settle i a sm fm)).2 = .continue ms d st),
    ms ≠ [] ∧ d = false

/-- PRIMARY SPEC
Finishing a manual compaction has no effect if its identifier differs from the current
compaction’s identifier.
-/
def compactionEndsItsOwnTask : Prop :=
  ∀ {α β : Type} (s : LifecycleState α β) (gen : Nat) (_h : gen ≠ s.compactGen),
    lifecycleStep .real s (.compactEnd gen) = (s, .none)

end Specs.PromptRuns
