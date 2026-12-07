import LeanPi.Lifecycle

/-!
# Theorems about the run lifecycle kernel

Each theorem is stated for every variant whose switches it lists, so the same proof covers
`Variant.real` and shows which switch a mutant turns on. `Verified.lean` pins the axioms of the
production instances.

A run of the kernel is a list of events applied from a state; `trace` returns each event with
the effect it had.
-/

namespace LeanPi.Lifecycle

variable {α β : Type}

/-- The states that some list of events reaches from the initial state. -/
inductive Reachable (v : Variant) : LifecycleState α β → Prop
  | init : Reachable v .init
  | step {s : LifecycleState α β} (e : Event α β) : Reachable v s → Reachable v (lifecycleStep v s e).1

/-- Apply `events` in order from `s`: the final state and each event with its effect. -/
def trace (v : Variant) (s : LifecycleState α β) :
    List (Event α β) → LifecycleState α β × List (Event α β × Effect α β)
  | [] => (s, [])
  | e :: es =>
    let (next, effect) := lifecycleStep v s e
    let (final, rest) := trace v next es
    (final, (e, effect) :: rest)

theorem take_append_keep (mode : QueueMode) (q : List α) : take mode q ++ keep mode q = q := by
  cases mode
  · exact List.take_append_drop 1 q
  · simp [take, keep]

theorem take_eq_nil (mode : QueueMode) (q : List α) : take mode q = [] ↔ q = [] := by
  cases mode <;> cases q <;> simp [take]

/-! ## Single flight -/

/-- A second `Agent.runMessages` is turned away and changes nothing. -/
theorem runBegin_single (v : Variant) (hv : v.runIgnoresRunning = false)
    (s : LifecycleState α β) (h : s.running = true) :
    lifecycleStep v s .runBegin = (s, .alreadyRunning) := by
  simp [lifecycleStep, h, hv]

/-- A prompt cannot start while another one runs. -/
theorem start_single (v : Variant) (hv : v.startIgnoresBusy = false)
    (s : LifecycleState α β) (h : s.busy = true) :
    lifecycleStep v s .start = (s, .rejectedBusy) := by
  simp [lifecycleStep, h, hv]

/-! ## Exclusion between a prompt and the `compact` command -/

/-- No reachable state has a prompt running during a manual compaction. -/
theorem exclusion (v : Variant) (hv : v.compactIgnoresBusy = false) {s : LifecycleState α β}
    (h : Reachable v s) : ¬ (s.busy = true ∧ s.manual = true) := by
  induction h with
  | init => simp [LifecycleState.init]
  | step e _ ih =>
    cases e <;> simp only [lifecycleStep] <;> (repeat' split) <;> (try simp_all) <;> grind

/-! ## Queue conservation -/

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

theorem conservation_step (v : Variant) (hd : v.drainKeeps = false)
    (hc : v.clearKeepsFollowUp = false) (s : LifecycleState α β) (e : Event α β) :
    (accepted (e, (lifecycleStep v s e).2) ++ s.steering ++ s.followUp).Perm
      (released (e, (lifecycleStep v s e).2) ++ (lifecycleStep v s e).1.steering ++
        (lifecycleStep v s e).1.followUp) := by
  classical
  rw [List.perm_iff_count]
  intro x
  have hk : ∀ (mode : QueueMode) (q : List α),
      List.count x (take mode q) + List.count x (keep mode q) = List.count x q := fun mode q => by
    rw [← List.count_append, take_append_keep]
  cases e with
  | drain mode st =>
    have h1 := hk mode s.steering
    have h2 := hk mode s.followUp
    simp only [lifecycleStep]
    split <;> simp [accepted, released, List.count_append, hd] <;> omega
  | settle i a sm fm =>
    have h1 := hk sm s.steering
    have h2 := hk fm s.followUp
    simp only [lifecycleStep]
    (repeat' split) <;> simp [accepted, released, List.count_append] <;> omega
  | _ =>
    simp only [lifecycleStep, hc] <;> (repeat' split) <;>
      simp_all [accepted, released, List.count_append, List.count_cons] <;> omega

/-- Every message the queues accepted is delivered once, still queued, or removed by a clear. -/
theorem conservation (v : Variant) (hd : v.drainKeeps = false)
    (hc : v.clearKeepsFollowUp = false) (s : LifecycleState α β) (es : List (Event α β)) :
    ((trace v s es).2.flatMap accepted ++ s.steering ++ s.followUp).Perm
      ((trace v s es).2.flatMap released ++ (trace v s es).1.steering ++ (trace v s es).1.followUp) := by
  classical
  induction es generalizing s with
  | nil => simp [trace]
  | cons e es ih =>
    have h1 := List.perm_iff_count.mp (conservation_step v hd hc s e)
    have h2 := List.perm_iff_count.mp (ih (lifecycleStep v s e).1)
    rw [List.perm_iff_count]
    intro x
    have a := h1 x
    have b := h2 x
    simp only [trace, List.flatMap_cons, List.count_append] at a b ⊢
    omega

/-! ## Abort -/

/-- RPC abort: an abort during a run is recorded and keeps both queues; until the next prompt
starts, the end of the run never continues and reports the run as aborted, and a new turn starts
cancelled. -/
theorem abort_stops_run (v : Variant) (ha : v.abortContinues = false)
    (hf : v.abortForgotten = false) (s : LifecycleState α β) :
    (s.busy = true → (lifecycleStep v s .abort).1.abortRequested = true) ∧
    (lifecycleStep v s .abort).1.steering = s.steering ∧
    (lifecycleStep v s .abort).1.followUp = s.followUp ∧
    (s.abortRequested = true → ∀ i a sm fm ms d st,
      (lifecycleStep v s (.settle i a sm fm)).2 ≠ .continue ms d st) ∧
    (s.abortRequested = true → ∀ i a sm fm b,
      (lifecycleStep v s (.settle i a sm fm)).2 = .settled b → b = true) ∧
    (s.abortRequested = true → s.running = false → (lifecycleStep v s .runBegin).1.cancelled = true) ∧
    (s.abortRequested = true → ∀ e, e ≠ .start → (lifecycleStep v s e).1.abortRequested = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp [lifecycleStep, h, hf]
  · simp [lifecycleStep]
  · simp [lifecycleStep]
  · intro h i a sm fm ms d st
    simp only [lifecycleStep, h, ha]
    repeat' split <;> simp_all
  · intro h i a sm fm b
    simp only [lifecycleStep, h, ha]
    repeat' split <;> simp_all
  · intro h hr; simp [lifecycleStep, h, hr, ha]
  · intro h e he
    cases e <;> simp only [lifecycleStep] <;> (repeat' split) <;> simp_all

/-- Interactive interrupt: clearing the queues and then aborting leaves both queues empty and
the run cancelled, so no queued message is delivered afterwards. -/
theorem interrupt_clears (v : Variant) (hc : v.clearKeepsFollowUp = false) (s : LifecycleState α β) :
    (trace v s [.clear, .abort]).1.steering = [] ∧ (trace v s [.clear, .abort]).1.followUp = [] ∧
    (trace v s [.clear, .abort]).1.cancelled = true := by
  simp [trace, lifecycleStep, hc]

/-! ## Continuations belong to their run -/

/-- The failed-prompt path never leaves a settlement owed unless `splitFail`. -/
theorem not_owed (v : Variant) (hv : v.splitFail = false) {s : LifecycleState α β}
    (h : Reachable v s) : s.owed = 0 := by
  induction h with
  | init => simp [LifecycleState.init]
  | step e _ ih =>
    cases e <;> simp only [lifecycleStep, hv] <;> (repeat' split) <;> simp_all

/-- A settlement reported as not aborted leaves both queues empty: every queued continuation ran
in its run. -/
theorem continuations (v : Variant) (hq : v.failReportsQueued = true) (hs : v.splitFail = false)
    (hi : v.settleIgnoresQueue = false) {s : LifecycleState α β} (h : Reachable v s)
    (e : Event α β) (he : (lifecycleStep v s e).2 = .settled false) :
    s.steering = [] ∧ s.followUp = [] := by
  have ho := not_owed v hs h
  cases e <;> simp only [lifecycleStep, hq, hs, hi, ho] at he <;> (repeat' split at he) <;> grind

/-! ## Settlement order -/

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

/-- One event's part in the start/settle sequence, away from `abandon`. -/
theorem ack_step (v : Variant) (hs : v.splitFail = false) (hb : v.startIgnoresBusy = false)
    (s : LifecycleState α β) (ho : s.owed = 0) (e : Event α β) (he : e ≠ .abandon) :
    (lifecycleStep v s e).1.owed = 0 ∧
    (ack (lifecycleStep v s e).2 = none → (lifecycleStep v s e).1.busy = s.busy) ∧
    (ack (lifecycleStep v s e).2 = some true → s.busy = false ∧ (lifecycleStep v s e).1.busy = true) ∧
    (ack (lifecycleStep v s e).2 = some false → s.busy = true ∧ (lifecycleStep v s e).1.busy = false) := by
  cases e <;> simp only [lifecycleStep, hs, hb, ho] <;> (repeat' split) <;> simp_all [ack]

/-- On a working output channel (no `abandon`), each start owns exactly one settlement, emitted
before the next start. -/
theorem settled_once (v : Variant) (hs : v.splitFail = false) (hb : v.startIgnoresBusy = false)
    (s : LifecycleState α β) (ho : s.owed = 0) (es : List (Event α β))
    (hn : .abandon ∉ es) :
    Alternates s.busy ((trace v s es).2.filterMap (ack ∘ Prod.snd)) := by
  induction es generalizing s with
  | nil => simp [trace, Alternates]
  | cons e es ih =>
    have hn' : .abandon ∉ es := fun h => hn (List.mem_cons_of_mem _ h)
    have he : e ≠ .abandon := fun h => hn (h ▸ List.mem_cons_self)
    obtain ⟨ho', hnone, hstart, hsettle⟩ := ack_step v hs hb s ho e he
    have := ih (lifecycleStep v s e).1 ho' hn'
    simp only [trace, List.filterMap_cons, Function.comp]
    cases hack : ack (lifecycleStep v s e).2 with
    | none => simp only []; rw [← hnone hack]; exact this
    | some b =>
      cases b with
      | true =>
        obtain ⟨h1, h2⟩ := hstart hack
        simp only [h1, Alternates]; rw [h2] at this; exact this
      | false =>
        obtain ⟨h1, h2⟩ := hsettle hack
        simp only [h1, Alternates]; rw [h2] at this; exact this

/-! ## Bash records: held during a run, written before its settlement -/

/-- During a run a finished bash command is held, after the records already held. -/
theorem record_held (v : Variant) (hv : v.recordIgnoresBusy = false) (s : LifecycleState α β)
    (h : s.busy = true) (r : β) :
    (lifecycleStep v s (.record r)).2 = .none ∧
    (lifecycleStep v s (.record r)).1.pendingBash = s.pendingBash ++ [r] := by
  simp [lifecycleStep, h, hv]

/-- A settlement is emitted only once every held record has been released for writing; the only
exception is a failed prompt whose write of held records failed (`writeHeld = false`). -/
theorem settled_after_flush (v : Variant) (hs : v.splitFail = false) (hf : v.failKeepsBash = false)
    (hk : v.settleSkipsBash = false)
    {s : LifecycleState α β} (h : Reachable v s) (e : Event α β) (b : Bool)
    (hw : ∀ a, e ≠ .fail a false) (he : (lifecycleStep v s e).2 = .settled b) :
    s.pendingBash = [] := by
  have ho := not_owed v hs h
  cases e <;> simp only [lifecycleStep, hs, hf, hk, ho] at he <;> (repeat' split at he) <;> simp_all

/-! ## A continuation delivers a message -/

/-- When the end of a run continues, it takes the next queued messages in the same step, so a
`clear_queue` cannot leave the new turn without a message. -/
theorem continue_delivers (v : Variant) (hd : v.separateDrain = false)
    (hc : v.continueWhenEmpty = false) (s : LifecycleState α β) (i a : Bool)
    (sm fm : QueueMode) (ms : List α) (d st : Bool)
    (h : (lifecycleStep v s (.settle i a sm fm)).2 = .continue ms d st) :
    ms ≠ [] ∧ d = false := by
  simp only [lifecycleStep, hd, hc] at h
  repeat' split at h
  all_goals (try simp_all) <;> (obtain ⟨rfl, -, -⟩ := h; rw [take_eq_nil]; simp_all)

/-! ## A compaction ends only itself -/

/-- The end of a compaction other than the latest one changes nothing, so a task that finishes
late cannot end a newer compaction. -/
theorem compactEnd_own (v : Variant) (hv : v.staleCompactEnd = false) (s : LifecycleState α β)
    (gen : Nat) (h : gen ≠ s.compactGen) : lifecycleStep v s (.compactEnd gen) = (s, .none) := by
  simp [lifecycleStep, hv, h]

/-! ## Production instances

The properties for `Variant.real` cover admission, queued messages, finished shell commands,
and the order of run notifications. `Proofs.Code.LifecycleTraces` checks the same boundaries
on concrete sequences of events.
-/

/-- The kernel refuses a second worker entry while a worker is running and keeps the state. -/
theorem real_runBegin_single (s : LifecycleState α β) (h : s.running = true) :
    lifecycleStep .real s .runBegin = (s, .alreadyRunning) :=
  runBegin_single .real rfl s h

/-- The kernel refuses a second prompt start while the current prompt is active. -/
theorem real_start_single (s : LifecycleState α β) (h : s.busy = true) :
    lifecycleStep .real s .start = (s, .rejectedBusy) :=
  start_single .real rfl s h

/-- In every state the kernel can reach, an active prompt and manual history compaction are mutually exclusive. -/
theorem real_exclusion {s : LifecycleState α β} (h : Reachable .real s) :
    ¬ (s.busy = true ∧ s.manual = true) :=
  exclusion .real rfl h

/-- Clearing the queues and then aborting empties both queues and marks the worker cancelled. -/
theorem real_interrupt_clears (s : LifecycleState α β) :
    (trace .real s [.clear, .abort]).1.steering = [] ∧ (trace .real s [.clear, .abort]).1.followUp = [] ∧
    (trace .real s [.clear, .abort]).1.cancelled = true :=
  interrupt_clears .real rfl s

/-- Every queued message occurrence is accounted for after any event sequence. It is still
queued, passed to a run, or explicitly cleared. -/
theorem real_conservation (s : LifecycleState α β) (es : List (Event α β)) :
    ((trace .real s es).2.flatMap accepted ++ s.steering ++ s.followUp).Perm
      ((trace .real s es).2.flatMap released ++ (trace .real s es).1.steering ++
        (trace .real s es).1.followUp) :=
  conservation .real rfl rfl s es

/-- A finished shell command during an active prompt is held after the records already waiting. -/
theorem real_record_held (s : LifecycleState α β) (h : s.busy = true) (r : β) :
    (lifecycleStep .real s (.record r)).2 = .none ∧
    (lifecycleStep .real s (.record r)).1.pendingBash = s.pendingBash ++ [r] :=
  record_held .real rfl s h r

/-- Aborting an active prompt records the abort and preserves the message queues. Once the
abort is recorded, settlement cannot continue the run, and the next worker entry is cancelled
until a new prompt starts. -/
theorem real_abort_stops_run (s : LifecycleState α β) :
    (s.busy = true → (lifecycleStep .real s .abort).1.abortRequested = true) ∧
    (lifecycleStep .real s .abort).1.steering = s.steering ∧
    (lifecycleStep .real s .abort).1.followUp = s.followUp ∧
    (s.abortRequested = true → ∀ i a sm fm ms d st,
      (lifecycleStep .real s (.settle i a sm fm)).2 ≠ .continue ms d st) ∧
    (s.abortRequested = true → ∀ i a sm fm b,
      (lifecycleStep .real s (.settle i a sm fm)).2 = .settled b → b = true) ∧
    (s.abortRequested = true → s.running = false → (lifecycleStep .real s .runBegin).1.cancelled = true) ∧
    (s.abortRequested = true → ∀ e, e ≠ .start → (lifecycleStep .real s e).1.abortRequested = true) :=
  abort_stops_run .real rfl rfl s

/-- With no settlement already owed and no failed acknowledgment write, start and settlement
notifications alternate across any sequence of kernel events. -/
theorem real_settled_once (s : LifecycleState α β) (ho : s.owed = 0) (es : List (Event α β))
    (hn : .abandon ∉ es) :
    Alternates s.busy ((trace .real s es).2.filterMap (ack ∘ Prod.snd)) :=
  settled_once .real rfl rfl s ho es hn

/-- Except on the failed-write path, a settlement in any reachable state finds no shell
records still waiting in the kernel. -/
theorem real_settled_after_flush {s : LifecycleState α β} (h : Reachable .real s) (e : Event α β)
    (b : Bool) (hw : ∀ a, e ≠ .fail a false) (he : (lifecycleStep .real s e).2 = .settled b) :
    s.pendingBash = [] :=
  settled_after_flush .real rfl rfl rfl h e b hw he

/-- When settlement asks a run to continue, it hands over a nonempty batch of messages in
that step and requires no later drain. -/
theorem real_continue_delivers (s : LifecycleState α β) (i a : Bool) (sm fm : QueueMode)
    (ms : List α) (d st : Bool) (h : (lifecycleStep .real s (.settle i a sm fm)).2 = .continue ms d st) :
    ms ≠ [] ∧ d = false :=
  continue_delivers .real rfl rfl s i a sm fm ms d st h

/-- Ending a manual compaction has no effect if its identifier differs from the current one. -/
theorem real_compactEnd_own (s : LifecycleState α β) (gen : Nat) (h : gen ≠ s.compactGen) :
    lifecycleStep .real s (.compactEnd gen) = (s, .none) :=
  compactEnd_own .real rfl s gen h

/-- The variant under which continuations belong to their run: a failed prompt that leaves
queued messages reports its settlement as aborted. -/
def reportsQueued : Variant := { Variant.real with splitFail := false, failReportsQueued := true }

/-- In the variant that reports a failed prompt with waiting messages as aborted, a normal
settlement leaves both queues empty. -/
theorem reportsQueued_continuations {s : LifecycleState α β} (h : Reachable reportsQueued s)
    (e : Event α β) (he : (lifecycleStep reportsQueued s e).2 = .settled false) :
    s.steering = [] ∧ s.followUp = [] :=
  continuations reportsQueued rfl rfl rfl h e he

end LeanPi.Lifecycle
