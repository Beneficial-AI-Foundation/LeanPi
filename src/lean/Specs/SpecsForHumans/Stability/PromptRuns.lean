import Specs.SecondarySpecs.Runtime.Lifecycle

namespace Specs.PromptRuns

open LeanPi LeanPi.Lifecycle

/-- PRIMARY SPEC
The production run kernel (the state machine that coordinates prompts, queues, and compactions)
rejects a second worker start while a worker is already running and leaves its state unchanged.
-/
def oneWorker : Prop :=
  ∀ {α β : Type} (s : LifecycleState α β) (_h : s.running = true),
    lifecycleStep .real s .runBegin = (s, .alreadyRunning)

/-- PRIMARY SPEC
The production run kernel rejects a new prompt start while a prompt is already active and
leaves its state unchanged.
-/
def onePrompt : Prop :=
  ∀ {α β : Type} (s : LifecycleState α β) (_h : s.busy = true),
    lifecycleStep .real s .start = (s, .rejectedBusy)

/-- PRIMARY SPEC
In every reachable production kernel state, a prompt cannot be active while manual compaction
holds admission. A new prompt can start after that admission is released, even if the
compaction task still has to emit its end notification. This exclusion applies to manual compaction only.
-/
def promptExcludesManualCompaction : Prop :=
  ∀ {α β : Type} {s : LifecycleState α β} (_h : Reachable .real s),
    ¬ (s.busy = true ∧ s.manual = true)

/-- PRIMARY SPEC
Aborting in the production run kernel leaves both the steering and follow-up queues unchanged
and records an abort flag if a prompt is active. While that abort flag is set, a settlement
step cannot continue the run and reports the run as aborted if it settles. If no worker is
running while that flag is set, a worker start marks the run cancelled. Only a prompt start
event can clear the abort flag.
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
From any state in the production run kernel, clearing the two queues (steering and follow-up)
and then aborting leaves both queues empty and marks the run cancelled.
-/
def clearAndAbort : Prop :=
  ∀ {α β : Type} (s : LifecycleState α β),
    («trace» .real s [.clear, .abort]).1.steering = [] ∧ («trace» .real s [.clear, .abort]).1.followUp = [] ∧
    («trace» .real s [.clear, .abort]).1.cancelled = true

/-- PRIMARY SPEC
Over any sequence of production run-kernel events from any state, the kernel conserves every
message already waiting or accepted into the steering and follow-up queues. Every occurrence is
still queued, handed to a run, or explicitly cleared, with no loss or duplication in the
kernel. This theorem stops at kernel handoff and does not cover later disk writes.
-/
def queuedMessagesAccountedFor : Prop :=
  ∀ {α β : Type} (s : LifecycleState α β) (es : List (Event α β)),
    ((«trace» .real s es).2.flatMap accepted ++ s.steering ++ s.followUp).Perm
      ((«trace» .real s es).2.flatMap released ++ («trace» .real s es).1.steering ++
        («trace» .real s es).1.followUp)

/-- PRIMARY SPEC
Suppose no settlement is owed at the start and no abandon event occurs (such as after a failed
acknowledgment write or an interactive prompt exit). Then over any sequence of production
run-kernel events, start and settlement notifications alternate. If any start or settlement
notification occurs, the first is a settlement when the initial state is busy and a start when
it is idle. This theorem governs notification
order only. It does not prove that a settlement arrives.
-/
def orderedSettlement : Prop :=
  ∀ {α β : Type} (s : LifecycleState α β) (_ho : s.owed = 0) (es : List (Event α β))
    (_hn : .abandon ∉ es),
    Alternates s.busy ((«trace» .real s es).2.filterMap (ack ∘ Prod.snd))

/-- PRIMARY SPEC
When a prompt is active, a shell command record sent to the production run kernel triggers no
write effect. The kernel appends that record to the end of the held shell records.
-/
def holdsShellRecords : Prop :=
  ∀ {α β : Type} (s : LifecycleState α β) (_h : s.busy = true) (r : β),
    (lifecycleStep .real s (.record r)).2 = .none ∧
    (lifecycleStep .real s (.record r)).1.pendingBash = s.pendingBash ++ [r]

/-- PRIMARY SPEC
In any state reachable from startup in the production run kernel, the kernel emits a settlement
only when no held shell records are waiting. The only exception is a failed prompt after
writing those held shell records already failed.
-/
def settlementAfterShellRecords : Prop :=
  ∀ {α β : Type} {s : LifecycleState α β} (_h : Reachable .real s) (e : Event α β)
    (b : Bool) (_hw : ∀ a, e ≠ .fail a false) (_he : (lifecycleStep .real s e).2 = .settled b),
    s.pendingBash = []

/-- PRIMARY SPEC
When a settlement step tells the run to continue, the production run kernel hands over at least
one queued message in that same step. The kernel sets the separate follow-up drain
flag to false because it has already supplied this continuation's batch.
-/
def continuationHasMessages : Prop :=
  ∀ {α β : Type} (s : LifecycleState α β) (i a : Bool) (sm fm : QueueMode)
    (ms : List α) (d st : Bool) (_h : (lifecycleStep .real s (.settle i a sm fm)).2 = .continue ms d st),
    ms ≠ [] ∧ d = false

/-- PRIMARY SPEC
Ending a compaction in the production run kernel changes nothing and emits no effect if its
generation number differs from the latest started compaction.
-/
def compactionEndsItsOwnTask : Prop :=
  ∀ {α β : Type} (s : LifecycleState α β) (gen : Nat) (_h : gen ≠ s.compactGen),
    lifecycleStep .real s (.compactEnd gen) = (s, .none)

end Specs.PromptRuns
