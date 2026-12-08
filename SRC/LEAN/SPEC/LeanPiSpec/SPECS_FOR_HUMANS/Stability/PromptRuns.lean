import SPEC.LeanPiSpec.Definitions.Runtime.Lifecycle

namespace Specs.PromptRuns

open LeanPi LeanPi.Lifecycle

/-! Starting, stopping and settling prompts in the production run controller. -/

/-- PRIMARY SPEC
LeanPi's real run controller (the step-by-step state machine that coordinates prompts,
waiting message queues, and conversation summaries) refuses a second worker start while a
worker is already running. It also refuses a new prompt start while a prompt is already
active. Each refusal leaves the controller state unchanged.
-/
def oneRunAtATime : Prop :=
  LeanPi.Lifecycle.WorkerEntrySingleFlight ∧ LeanPi.Lifecycle.PromptStartSingleFlight

/-- PRIMARY SPEC
In every state LeanPi's real run controller can reach from startup, a prompt cannot be
active while a manual conversation summary holds its slot. A new prompt can start after the
controller releases that slot, even if the summary task still has to send its end notice.
This limit applies to manual summaries only.
-/
def promptExcludesManualCompaction : Prop :=
  ∀ {α β : Type} {s : LifecycleState α β} (_h : Reachable .real s),
    ¬ (s.busy = true ∧ s.manual = true)

/-- PRIMARY SPEC
In LeanPi's real run controller, stopping (aborting) leaves both waiting message queues
(steering and follow-up) unchanged and records a stop request if a prompt is active. While
that stop request is recorded, the normal end-of-run step (settlement) cannot continue the
run and reports the run as stopped if that step ends the prompt. If no worker is running
while that stop request is recorded, starting a worker marks the run cancelled. Only a
prompt-start event can clear the stop request.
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
From any state in LeanPi's real run controller, clearing both waiting message queues
(steering and follow-up) and then stopping leaves both queues empty and marks the run
cancelled.
-/
def clearAndAbort : Prop :=
  ∀ {α β : Type} (s : LifecycleState α β),
    («trace» .real s [.clear, .abort]).1.steering = [] ∧ («trace» .real s [.clear, .abort]).1.followUp = [] ∧
    («trace» .real s [.clear, .abort]).1.cancelled = true

/-- PRIMARY SPEC
From any state, LeanPi's real run controller accounts for every message waiting or accepted
in its steering and follow-up queues over any sequence of events. Each copy of a message is
still waiting, handed to a run, or explicitly cleared, with no loss or duplication inside
the controller. This proof stops when the controller hands a message to the caller and does
not cover saving messages to disk later.
-/
def queuedMessagesAccountedFor : Prop :=
  ∀ {α β : Type} (s : LifecycleState α β) (es : List (Event α β)),
    ((«trace» .real s es).2.flatMap accepted ++ s.steering ++ s.followUp).Perm
      ((«trace» .real s es).2.flatMap released ++ («trace» .real s es).1.steering ++
        («trace» .real s es).1.followUp)

/-- PRIMARY SPEC
Suppose LeanPi's real run controller starts with no pending end notice and no abandon event
happens (such as after writing a start confirmation fails or an interactive prompt exits).
Then start notices and end notices alternate over any sequence of controller events. If any
notice occurs, the first is an end notice when the controller starts busy and a start notice
when it starts idle. This proof covers notice order only. It does not prove that an end
notice ever arrives.
-/
def orderedSettlement : Prop :=
  ∀ {α β : Type} (s : LifecycleState α β) (_ho : s.owed = 0) (es : List (Event α β))
    (_hn : .abandon ∉ es),
    Alternates s.busy ((«trace» .real s es).2.filterMap (ack ∘ Prod.snd))

/-- PRIMARY SPEC
When a prompt is active and LeanPi's real run controller receives a shell command record, it
issues no write instruction. The controller adds that record to the end of its held shell
records.
-/
def holdsShellRecords : Prop :=
  ∀ {α β : Type} (s : LifecycleState α β) (_h : s.busy = true) (r : β),
    (lifecycleStep .real s (.record r)).2 = .none ∧
    (lifecycleStep .real s (.record r)).1.pendingBash = s.pendingBash ++ [r]

/-- PRIMARY SPEC
In every state reachable from startup, LeanPi’s run controller holds no shell command
records in its buffer when it tells its caller to send an end notice, with one exception.
For a failed prompt, the caller can ask the controller to skip handing over any held
records. The proof covers the controller’s buffer. Records leave that buffer when the
controller hands them to its caller, before the caller attempts to write them. If a write of
held records fails while LeanPi is handling a failed prompt, the caller restores the
unwritten records and asks the controller to send the end notice with those records still
buffered.
-/
def settlementAfterShellRecords : Prop :=
  ∀ {α β : Type} {s : LifecycleState α β} (_h : Reachable .real s) (e : Event α β)
    (b : Bool) (_hw : ∀ a, e ≠ .fail a false) (_he : (lifecycleStep .real s e).2 = .settled b),
    s.pendingBash = []

/-- PRIMARY SPEC
When an end-of-run settlement step tells a run to continue, LeanPi's real run controller
hands over at least one waiting message in that same step. The controller sets the flag for
a separate follow-up queue read to false because it already supplied that continuation's
batch of messages.
-/
def continuationHasMessages : Prop :=
  ∀ {α β : Type} (s : LifecycleState α β) (i a : Bool) (sm fm : QueueMode)
    (ms : List α) (d st : Bool) (_h : (lifecycleStep .real s (.settle i a sm fm)).2 = .continue ms d st),
    ms ≠ [] ∧ d = false

/-- PRIMARY SPEC
In LeanPi's real run controller, ending a conversation summary changes nothing and triggers
no action if its sequence number differs from the latest started summary.
-/
def compactionEndsItsOwnTask : Prop :=
  ∀ {α β : Type} (s : LifecycleState α β) (gen : Nat) (_h : gen ≠ s.compactGen),
    lifecycleStep .real s (.compactEnd gen) = (s, .none)

end Specs.PromptRuns
