import LeanPi.Lock

/-!
# Theorems about the lock client kernel

Each theorem is about every run of `lockStep` from `LockClient.init`: a list of events, each
applied to the client the previous one left, with the effect each returned (`Run`). A theorem is
stated for every variant whose switches it lists, so the same proof covers `LockVariant.real` and
shows which switch a mutant turns on. `Verified.lean` pins the axioms of the production instances.

- `acts_after_mkdir`: the client runs or commits its action only after a `mkdir` that created
  the lock.
- `commit_after_verify`: with `LockConfig.auth`, every commit follows a verify that found the
  lock still the client's; in between, the client only touches the lock and records the touch.
- `releaseRemove_after_check`: the client removes the lock at release only in answer to a stat
  that found the lock still the client's.
- `removeStale_after_stale_stat`: the client removes a lock as stale only after a stat that found
  it older than the stale age and a second stat that found the same lock, with nothing done in
  between.
- `attempts_le`: with an attempt limit of at least one, the client never counts more attempts,
  or calls `mkdir` more often, than the limit.
- `touch_when_due`: a renewing client whose last sample is `renewMs` or more old touches the lock.

## The kernel through the client's fields

`LockClient` has a private constructor, and `lockStep` calls two private helpers. `stepView`
is the same step written over the client's three fields (`LockClient.view`), and
`lockStep_view` proves the two equal. The theorems below, and the lock models in `src/lean/Specs/Models/`,
reason through `stepView`.
-/

namespace LeanPi.Lock

/-! ## The kernel through the client's fields -/

/-- A client's fields: its phase, whether a renew guards a commit, and the attempts counted. -/
abbrev View := LockPhase × Bool × Nat

/-- The client's fields. -/
def LockClient.view (s : LockClient) : View := (s.phase, s.toCommit, s.attempts)

/-- After an attempt failed (`lockStep`'s `retry`): give up at the attempt limit, otherwise wait,
or (after removing a stale lock) try again at once. -/
def retryView (cfg : LockConfig) (s : View) (afterRemoval : Bool) : View × LockEffect :=
  match cfg.maxAttempts with
  | some limit =>
    if s.2.2 + 1 ≥ limit then ((.failed, s.2.1, s.2.2 + 1), .gaveUp)
    else if afterRemoval then ((.mkdir, s.2.1, s.2.2 + 1), .mkdir)
    else ((.wait, s.2.1, s.2.2 + 1), .wait)
  | none => if afterRemoval then ((.mkdir, s.2.1, s.2.2), .mkdir) else ((.wait, s.2.1, s.2.2), .wait)

/-- The end of a renew (`lockStep`'s `resume`): back to the action, or on to the commit. -/
def resumeView (s : View) : View × LockEffect :=
  if s.2.1 then ((.commit, false, s.2.2), .commit) else ((.action, s.2.1, s.2.2), .runAction)

/-- `lockStep` through the client's fields. -/
def stepView (v : LockVariant) (cfg : LockConfig) (s : View) (event : LockEvent) : View × LockEffect :=
  match s.1, event with
  | .idle, .begin => ((.mkdir, s.2), .mkdir)
  | .mkdir, .mkdirResult created =>
    if created || v.ignoreHeldLock then ((.record, s.2), .record) else ((.stat, s.2), .stat)
  | .stat, .statResult present ageMs =>
    if present && ageMs > cfg.staleMs then ((.stat2, s.2), .stat2) else retryView cfg s false
  | .stat2, .stat2Result same =>
    if same then ((.removeStale, s.2), .removeStale) else retryView cfg s false
  | .removeStale, .removed => retryView cfg s true
  | .wait, .waited expired =>
    if expired then ((.failed, s.2), .gaveUp) else ((.mkdir, s.2), .mkdir)
  | .record, .recorded =>
    if cfg.renews then ((.startClock, s.2), .startClock) else ((.action, s.2), .runAction)
  | .startClock, .clockStarted => ((.verify, false, s.2.2), .verify)
  | .verify, .verifyResult owned =>
    if owned || v.skipOwnershipCheck then ((.sample, s.2), .sample)
    else ((.releaseStat, false, s.2.2), .lost)
  | .sample, .sampleResult elapsedMs =>
    if elapsedMs ≥ cfg.renewMs && !v.noTouch then ((.touch, s.2), .touch) else resumeView s
  | .touch, .touched => ((.recordTouch, s.2), .recordTouch)
  | .recordTouch, .touchRecorded => resumeView s
  | .action, .renew =>
    if cfg.renews then ((.verify, false, s.2.2), .verify) else (s, .runAction)
  | .action, .commitRequested =>
    if cfg.renews && cfg.renewBeforeCommit && !v.noRenewBeforeCommit then
      ((.verify, true, s.2.2), .verify)
    else ((.commit, s.2), .commit)
  | .releaseStat, .finish => (s, .releaseStat)
  | .releaseStat, .releaseResult owned =>
    if owned then ((.releaseRemove, s.2), .releaseRemove) else ((.done, s.2), .done)
  | .releaseRemove, .releaseRemoved => ((.done, s.2), .done)
  | phase, .finish =>
    if phase.held then ((.releaseStat, false, s.2.2), .releaseStat) else (s, .none)
  | _, _ => (s, .none)

/-- `whnf` turns an `if` into this form; this folds it back. -/
theorem rec_decide {P : Prop} [Decidable P] {α : Sort u} (a b : α) :
    Bool.rec (motive := fun x => x.Reflects P → α) (fun _ => b) (fun _ => a) (decide P)
      (Decidable.reflects_decide P) = if P then a else b := rfl

/-- A step's result through the client's fields. -/
def viewOf (r : LockClient × LockEffect) : View × LockEffect := (r.1.view, r.2)

/-- `lockStep` and `stepView` agree. `whnf` unfolds the private helpers where they occur. -/
theorem lockStep_view (v : LockVariant) (cfg : LockConfig) (s : LockClient) (e : LockEvent) :
    viewOf (lockStep v cfg s e) = stepView v cfg s.view e := by
  obtain ⟨phase, toCommit, attempts⟩ := s
  obtain ⟨staleMs, renews, renewMs, _ | limit, renewBeforeCommit⟩ := cfg <;>
  cases toCommit <;>
  cases phase <;> cases e <;> simp only [lockStep, stepView, LockClient.view] <;> (try split) <;>
    (try split) <;> (try rfl)
  all_goals (conv => lhs; arg 1; whnf)
  all_goals simp only [rec_decide, viewOf, LockClient.view, retryView]
  all_goals (try split) <;> simp_all

theorem step_view (v : LockVariant) (cfg : LockConfig) (s : LockClient) (e : LockEvent) :
    (lockStep v cfg s e).1.view = (stepView v cfg s.view e).1 :=
  congrArg Prod.fst (lockStep_view v cfg s e)

theorem step_effect (v : LockVariant) (cfg : LockConfig) (s : LockClient) (e : LockEvent) :
    (lockStep v cfg s e).2 = (stepView v cfg s.view e).2 :=
  congrArg Prod.snd (lockStep_view v cfg s e)

theorem step_phase (v : LockVariant) (cfg : LockConfig) (s : LockClient) (e : LockEvent) :
    (lockStep v cfg s e).1.phase = (stepView v cfg s.view e).1.1 :=
  congrArg Prod.fst (step_view v cfg s e)

theorem step_toCommit (v : LockVariant) (cfg : LockConfig) (s : LockClient) (e : LockEvent) :
    (lockStep v cfg s e).1.toCommit = (stepView v cfg s.view e).1.2.1 :=
  congrArg (fun x => x.2.1) (step_view v cfg s e)

theorem step_attempts (v : LockVariant) (cfg : LockConfig) (s : LockClient) (e : LockEvent) :
    (lockStep v cfg s e).1.attempts = (stepView v cfg s.view e).1.2.2 :=
  congrArg (fun x => x.2.2) (step_view v cfg s e)

/-- A client is its fields. -/
theorem LockClient.view_inj {a b : LockClient} (h : a.view = b.view) : a = b := by
  obtain ⟨_, _, _⟩ := a
  obtain ⟨_, _, _⟩ := b
  simp_all [LockClient.view]

theorem init_view : LockClient.init.view = (.idle, false, 0) := rfl

/-! ## Runs -/

/-- `Run v cfg s h`: some events lead from `LockClient.init` to `s`, and `h` lists each of them
with the effect it returned, in order. -/
inductive Run (v : LockVariant) (cfg : LockConfig) : LockClient → List (LockEvent × LockEffect) → Prop
  | init : Run v cfg LockClient.init []
  | step {s : LockClient} {h : List (LockEvent × LockEffect)} (e : LockEvent) :
      Run v cfg s h → Run v cfg (lockStep v cfg s e).1 (h ++ [(e, (lockStep v cfg s e).2)])

/-- Apply `events` in order from `s`: the final client and each event with its effect. -/
def trace (v : LockVariant) (cfg : LockConfig) (s : LockClient) :
    List LockEvent → LockClient × List (LockEvent × LockEffect)
  | [] => (s, [])
  | e :: es =>
    let r := lockStep v cfg s e
    let t := trace v cfg r.1 es
    (t.1, (e, r.2) :: t.2)

/-- Every trace from `LockClient.init` is a run. -/
theorem trace_run (v : LockVariant) (cfg : LockConfig) (es : List LockEvent) :
    Run v cfg (trace v cfg .init es).1 (trace v cfg .init es).2 := by
  suffices ∀ s h, Run v cfg s h → Run v cfg (trace v cfg s es).1 (h ++ (trace v cfg s es).2) by
    simpa using this _ _ Run.init
  induction es with
  | nil => intro s h hr; simpa [trace] using hr
  | cons e es ih =>
    intro s h hr
    have := ih _ _ (Run.step e hr)
    simpa [trace] using this

/-- The `mkdir` calls in a history. -/
def mkdirs (h : List (LockEvent × LockEffect)) : Nat :=
  (h.filter fun x => x.2 == .mkdir).length

/-- The phases after a successful `mkdir`: holding the lock, releasing it, or done. -/
def LockPhase.acquired (p : LockPhase) : Bool :=
  p.held || p == .releaseStat || p == .releaseRemove || p == .done

/-! ## Single steps through the client's fields -/

/-- From a phase before the lock is taken, only a `mkdir` that created the lock reaches a phase
that holds it. -/
theorem stepView_acquired (v : LockVariant) (hv : v.ignoreHeldLock = false) (cfg : LockConfig)
    (ph : LockPhase) (tc : Bool) (att : Nat) (e : LockEvent) (hn : ph.acquired = false)
    (ha : (stepView v cfg (ph, tc, att) e).1.1.acquired = true) :
    e = .mkdirResult true ∧ (stepView v cfg (ph, tc, att) e).2 = .record := by
  obtain ⟨_, _, _, _ | limit, _⟩ := cfg <;> cases ph <;> cases e <;>
    simp only [stepView, retryView, resumeView] at ha ⊢ <;>
    (repeat' (first | split at ha | split)) <;>
    simp_all [LockPhase.acquired, LockPhase.held]

/-- The action runs or commits only from a phase that holds the lock. -/
theorem stepView_acting (v : LockVariant) (cfg : LockConfig) (ph : LockPhase) (tc : Bool)
    (att : Nat) (e : LockEvent)
    (he : (stepView v cfg (ph, tc, att) e).2 = .runAction ∨ (stepView v cfg (ph, tc, att) e).2 = .commit) :
    ph.held = true := by
  obtain ⟨_, _, _, _ | limit, _⟩ := cfg <;> cases ph <;> cases e <;>
    simp only [stepView, retryView, resumeView] at he ⊢ <;>
    (repeat' (first | split at he | split)) <;>
    simp_all [LockPhase.held]

/-! ## Acting only after a successful `mkdir` -/

theorem acquired_of_run (v : LockVariant) (hv : v.ignoreHeldLock = false) (cfg : LockConfig)
    {s : LockClient} {h : List (LockEvent × LockEffect)} (hr : Run v cfg s h) :
    s.phase.acquired → (.mkdirResult true, .record) ∈ h := by
  induction hr with
  | init => simp [LockClient.init, LockPhase.acquired, LockPhase.held]
  | step e hr ih =>
    rename_i s h
    intro hacq
    by_cases hs : s.phase.acquired
    · exact List.mem_append_left _ (ih hs)
    · rw [step_phase] at hacq
      obtain ⟨he, heff⟩ :=
        stepView_acquired v hv cfg s.phase s.toCommit s.attempts e (by simpa using hs) hacq
      subst he
      apply List.mem_append_right
      rw [step_effect]
      simp only [LockClient.view] at heff ⊢
      simp [heff]

/-- The client runs or commits its action only after a `mkdir` that created the lock. -/
theorem acts_after_mkdir (v : LockVariant) (hv : v.ignoreHeldLock = false) (cfg : LockConfig)
    {s : LockClient} {h : List (LockEvent × LockEffect)} (hr : Run v cfg s h) (e : LockEvent)
    (he : (lockStep v cfg s e).2 = .runAction ∨ (lockStep v cfg s e).2 = .commit) :
    (.mkdirResult true, .record) ∈ h := by
  apply acquired_of_run v hv cfg hr
  rw [step_effect] at he
  have := stepView_acting v cfg s.phase s.toCommit s.attempts e he
  simp [LockPhase.acquired, this]

theorem real_acts_after_mkdir (cfg : LockConfig) {s : LockClient}
    {h : List (LockEvent × LockEffect)} (hr : Run .real cfg s h) (e : LockEvent)
    (he : (lockStep .real cfg s e).2 = .runAction ∨ (lockStep .real cfg s e).2 = .commit) :
    (.mkdirResult true, .record) ∈ h :=
  acts_after_mkdir .real rfl cfg hr e he

/-! ## A commit follows a verify that found the lock still the client's -/

/-- The phases of a renew between its verify and its end. -/
def LockPhase.renewing (p : LockPhase) : Bool := p == .sample || p == .touch || p == .recordTouch

/-- One step of a renew that guards a commit: it stays in the renew (touching the lock,
recording the touch, or ignoring the event), commits, or leaves it some other way. -/
theorem stepView_renewing (v : LockVariant) (ph : LockPhase) (att : Nat) (e : LockEvent)
    (hp : ph.renewing = true) :
    ((stepView v .auth (ph, true, att) e).1.1.renewing = true ∧
        (stepView v .auth (ph, true, att) e).1.2.1 = true ∧
        ((stepView v .auth (ph, true, att) e).2 = .touch ∨
          (stepView v .auth (ph, true, att) e).2 = .recordTouch ∨
          (stepView v .auth (ph, true, att) e).2 = .none)) ∨
      (stepView v .auth (ph, true, att) e).1.1.renewing = false := by
  cases ph <;> cases e <;> simp only [stepView, resumeView, LockPhase.renewing] at hp ⊢ <;>
    (repeat' (first | split at hp | split)) <;> simp_all [LockPhase.held, LockConfig.auth]

/-- With `LockConfig.auth`, a renew that guards a commit starts only with a verify that found
the lock still the client's. -/
theorem stepView_enter_renewing (v : LockVariant) (hv : v.skipOwnershipCheck = false)
    (ph : LockPhase) (tc : Bool) (att : Nat) (e : LockEvent) (hp : ph.renewing = false)
    (hn : (stepView v .auth (ph, tc, att) e).1.1.renewing = true)
    (ht : (stepView v .auth (ph, tc, att) e).1.2.1 = true) :
    e = .verifyResult true ∧ (stepView v .auth (ph, tc, att) e).2 = .sample := by
  cases ph <;> cases e <;> simp only [stepView, retryView, resumeView, LockPhase.renewing] at hp hn ht ⊢ <;>
    (repeat' (first | split at hn | split at ht | split)) <;>
    simp_all [LockPhase.held, LockConfig.auth]

/-- With `LockConfig.auth` and a renew before each commit, a commit comes only from a renew
that guards it. -/
theorem stepView_commit (v : LockVariant) (hv : v.noRenewBeforeCommit = false) (ph : LockPhase)
    (tc : Bool) (att : Nat) (e : LockEvent)
    (he : (stepView v .auth (ph, tc, att) e).2 = .commit) : ph.renewing = true ∧ tc = true := by
  cases ph <;> cases e <;> simp only [stepView, retryView, resumeView, LockPhase.renewing] at he ⊢ <;>
    (repeat' (first | split at he | split)) <;>
    simp_all [LockPhase.held, LockConfig.auth]

/-- The history since a verify that found the lock still the client's, in which the client only
touched the lock, recorded the touch, or ignored events. -/
def VerifiedSince (h : List (LockEvent × LockEffect)) : Prop :=
  ∃ h₁ h₂, h = h₁ ++ (.verifyResult true, .sample) :: h₂ ∧
    ∀ x ∈ h₂, x.2 = .touch ∨ x.2 = .recordTouch ∨ x.2 = .none

theorem verifiedSince_of_run (v : LockVariant) (hv : v.skipOwnershipCheck = false)
    {s : LockClient} {h : List (LockEvent × LockEffect)} (hr : Run v .auth s h) :
    s.phase.renewing = true → s.toCommit = true → VerifiedSince h := by
  induction hr with
  | init => simp [LockClient.init, LockPhase.renewing]
  | step e hr ih =>
    rename_i s h
    intro hn ht
    rw [step_phase] at hn
    rw [step_toCommit] at ht
    simp only [LockClient.view] at hn ht
    by_cases hs : s.phase.renewing = true ∧ s.toCommit = true
    · obtain ⟨h₁, h₂, rfl, hall⟩ := ih hs.1 hs.2
      have hstep := stepView_renewing v s.phase s.attempts e hs.1
      rw [hs.2] at hn
      rcases hstep with ⟨-, -, heff⟩ | hout
      · refine ⟨h₁, h₂ ++ [(e, (lockStep v .auth s e).2)], by simp, ?_⟩
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hall x hx
        · simp only [List.mem_singleton] at hx
          subst hx
          rw [step_effect]
          simpa [LockClient.view, hs.2] using heff
      · rw [hout] at hn
        exact absurd hn (by simp)
    · have hp : s.phase.renewing = false := by
        cases hr' : s.phase.renewing
        · rfl
        · cases ht' : s.toCommit
          · -- A renew that does not guard a commit never starts guarding one.
            exfalso
            revert hn ht
            cases hph : s.phase <;> simp only [hph, LockPhase.renewing] at hr' <;>
              cases e <;> simp only [stepView, resumeView, LockPhase.renewing] <;>
              (repeat' split) <;> simp_all [LockPhase.held]
          · exact absurd ⟨hr', ht'⟩ hs
      obtain ⟨he, heff⟩ := stepView_enter_renewing v hv s.phase s.toCommit s.attempts e hp hn ht
      subst he
      refine ⟨h, [], ?_, by simp⟩
      rw [step_effect]
      simp [LockClient.view, heff]

/-- With `LockConfig.auth`, every commit follows a verify that found the lock still the
client's, and in between the client only touched the lock, recorded the touch, or ignored
events: it ran no action. -/
theorem commit_after_verify (v : LockVariant) (hv₁ : v.skipOwnershipCheck = false)
    (hv₂ : v.noRenewBeforeCommit = false) {s : LockClient} {h : List (LockEvent × LockEffect)}
    (hr : Run v .auth s h) (e : LockEvent) (he : (lockStep v .auth s e).2 = .commit) :
    VerifiedSince h := by
  rw [step_effect] at he
  have := stepView_commit v hv₂ s.phase s.toCommit s.attempts e he
  exact verifiedSince_of_run v hv₁ hr this.1 this.2

theorem real_commit_after_verify {s : LockClient} {h : List (LockEvent × LockEffect)}
    (hr : Run .real .auth s h) (e : LockEvent) (he : (lockStep .real .auth s e).2 = .commit) :
    VerifiedSince h :=
  commit_after_verify .real rfl rfl hr e he

/-! ## Removing the lock at release -/

/-- The client removes the lock at release only in answer to a stat that found the lock still
the client's. -/
theorem releaseRemove_after_check (v : LockVariant) (cfg : LockConfig) (s : LockClient)
    (e : LockEvent) (he : (lockStep v cfg s e).2 = .releaseRemove) :
    s.phase = .releaseStat ∧ e = .releaseResult true := by
  rw [step_effect] at he
  simp only [LockClient.view] at he
  revert he
  obtain ⟨_, _, _, _ | limit, _⟩ := cfg <;> cases s.phase <;> cases e <;>
    simp only [stepView, retryView, resumeView] <;> (repeat' split) <;> simp_all

/-! ## Removing a stale lock -/

/-- The history since a stat that found a lock older than `staleMs`, in which every event was
ignored. -/
def StaleSince (staleMs : Nat) (h : List (LockEvent × LockEffect)) : Prop :=
  ∃ h₁ h₂ age, h = h₁ ++ (.statResult true age, .stat2) :: h₂ ∧ staleMs < age ∧
    ∀ x ∈ h₂, x.2 = .none

theorem staleSince_of_run (v : LockVariant) (cfg : LockConfig) {s : LockClient}
    {h : List (LockEvent × LockEffect)} (hr : Run v cfg s h) :
    s.phase = .stat2 → StaleSince cfg.staleMs h := by
  induction hr with
  | init => simp [LockClient.init]
  | step e hr ih =>
    rename_i s h
    intro hn
    rw [step_phase] at hn
    simp only [LockClient.view] at hn
    by_cases hs : s.phase = .stat2
    · -- In `stat2` the client ignores every event but the second stat's result.
      obtain ⟨h₁, h₂, age, rfl, hage, hall⟩ := ih hs
      refine ⟨h₁, h₂ ++ [(e, (lockStep v cfg s e).2)], age, by simp, hage, ?_⟩
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hall x hx
      · simp only [List.mem_singleton] at hx
        subst hx
        rw [step_effect]
        simp only [LockClient.view]
        revert hn
        obtain ⟨_, _, _, _ | limit, _⟩ := cfg <;> rw [hs] <;> cases e <;>
          simp only [stepView, retryView] <;> (repeat' split) <;> simp_all [LockPhase.held]
    · revert hn
      rw [step_effect]
      simp only [LockClient.view]
      obtain ⟨_, _, _, _ | limit, _⟩ := cfg <;> cases hph : s.phase <;> cases e <;>
        simp only [stepView, retryView, resumeView] <;> (repeat' split) <;> simp_all [LockPhase.held] <;>
        exact ⟨h, [], _, rfl, by omega, by simp⟩

/-- The client removes a lock as stale only after a stat that found it older than the stale age
and a second stat that found the same lock, with every event in between ignored. -/
theorem removeStale_after_stale_stat (v : LockVariant) (cfg : LockConfig) {s : LockClient}
    {h : List (LockEvent × LockEffect)} (hr : Run v cfg s h) (e : LockEvent)
    (he : (lockStep v cfg s e).2 = .removeStale) :
    e = .stat2Result true ∧ StaleSince cfg.staleMs h := by
  rw [step_effect] at he
  simp only [LockClient.view] at he
  have : s.phase = .stat2 ∧ e = .stat2Result true := by
    revert he
    obtain ⟨_, _, _, _ | limit, _⟩ := cfg <;> cases s.phase <;> cases e <;>
      simp only [stepView, retryView, resumeView] <;> (repeat' split) <;> simp_all
  exact ⟨this.2, staleSince_of_run v cfg hr this.1⟩

/-! ## The attempt limit -/

/-- Whether an attempt is in progress: started and not yet counted as failed. -/
def LockPhase.trying (p : LockPhase) : Bool :=
  !(p == .idle || p == .wait || p == .failed)

/-- One for an attempt in progress. -/
def LockPhase.tryingCount (p : LockPhase) : Nat := if p.trying then 1 else 0

/-- One for a `mkdir` call. -/
def LockEffect.mkdirCount (e : LockEffect) : Nat := if e = .mkdir then 1 else 0

theorem mkdirs_append (h : List (LockEvent × LockEffect)) (x : LockEvent × LockEffect) :
    mkdirs (h ++ [x]) = mkdirs h + x.2.mkdirCount := by
  simp only [mkdirs, LockEffect.mkdirCount, List.filter_append, List.length_append,
    List.filter_cons, List.filter_nil]
  split <;> simp_all

/-- One step keeps the attempt count within the limit, and counts every `mkdir`: an attempt in
progress has called `mkdir` once more than the attempts counted. -/
theorem stepView_attempts (v : LockVariant) (cfg : LockConfig) (limit : Nat)
    (hl : cfg.maxAttempts = some limit) (ph : LockPhase) (tc : Bool) (att : Nat) (e : LockEvent)
    (hle : att ≤ limit) (hlt : ph ≠ .failed → att < limit) :
    (stepView v cfg (ph, tc, att) e).1.2.2 ≤ limit ∧
      ((stepView v cfg (ph, tc, att) e).1.1 ≠ .failed → (stepView v cfg (ph, tc, att) e).1.2.2 < limit) ∧
      (stepView v cfg (ph, tc, att) e).1.2.2 + (stepView v cfg (ph, tc, att) e).1.1.tryingCount =
        att + ph.tryingCount + (stepView v cfg (ph, tc, att) e).2.mkdirCount := by
  obtain ⟨_, _, _, _ | l, _⟩ := cfg
  · simp at hl
  · simp only [Option.some.injEq] at hl
    subst hl
    cases ph <;> cases e <;> simp only [stepView, retryView, resumeView] <;> (repeat' split) <;>
      simp_all [LockPhase.tryingCount, LockEffect.mkdirCount, LockPhase.trying, LockPhase.held] <;>
      omega

theorem attempts_of_run (v : LockVariant) (cfg : LockConfig) (limit : Nat)
    (hl : cfg.maxAttempts = some limit) (h1 : 1 ≤ limit) {s : LockClient}
    {h : List (LockEvent × LockEffect)} (hr : Run v cfg s h) :
    s.attempts ≤ limit ∧ (s.phase ≠ .failed → s.attempts < limit) ∧
      mkdirs h = s.attempts + s.phase.tryingCount := by
  induction hr with
  | init => simp [LockClient.init, LockPhase.tryingCount, LockPhase.trying, mkdirs]; omega
  | step e hr ih =>
    rename_i s h
    obtain ⟨hle, hlt, hm⟩ := ih
    obtain ⟨h₁, h₂, h₃⟩ := stepView_attempts v cfg limit hl s.phase s.toCommit s.attempts e hle hlt
    rw [step_attempts, step_phase, mkdirs_append, step_effect]
    simp only [LockClient.view]
    exact ⟨h₁, h₂, by omega⟩

/-- With an attempt limit of at least one, the client never counts more attempts, or calls
`mkdir` more often, than the limit. -/
theorem attempts_le (v : LockVariant) (cfg : LockConfig) (limit : Nat)
    (hl : cfg.maxAttempts = some limit) (h1 : 1 ≤ limit) {s : LockClient}
    {h : List (LockEvent × LockEffect)} (hr : Run v cfg s h) :
    s.attempts ≤ limit ∧ mkdirs h ≤ limit := by
  obtain ⟨hle, hlt, hm⟩ := attempts_of_run v cfg limit hl h1 hr
  refine ⟨hle, ?_⟩
  rw [hm]
  by_cases hf : s.phase = .failed
  · simp [hf, LockPhase.tryingCount, LockPhase.trying]; omega
  · have := hlt hf
    simp only [LockPhase.tryingCount]
    split <;> omega

/-- The settings.json and trust.json client: at most ten attempts, and at most ten `mkdir` calls. -/
theorem config_attempts_le (v : LockVariant) {s : LockClient} {h : List (LockEvent × LockEffect)}
    (hr : Run v .config s h) : s.attempts ≤ 10 ∧ mkdirs h ≤ 10 :=
  attempts_le v .config 10 rfl (by decide) hr

/-! ## Touching when a renew is due -/

/-- A renewing client whose last sample is `renewMs` or more old touches the lock. -/
theorem touch_when_due (v : LockVariant) (hv : v.noTouch = false) (cfg : LockConfig)
    (s : LockClient) (hs : s.phase = .sample) (elapsedMs : Nat) (he : cfg.renewMs ≤ elapsedMs) :
    (lockStep v cfg s (.sampleResult elapsedMs)).2 = .touch ∧
      (lockStep v cfg s (.sampleResult elapsedMs)).1.phase = .touch := by
  rw [step_effect, step_phase]
  simp [LockClient.view, stepView, hs, hv, he]

/-- The auth.json client touches its lock when its last sample is 2 s or more old. -/
theorem real_auth_touch_when_due (s : LockClient) (hs : s.phase = .sample) (elapsedMs : Nat)
    (he : 2000 ≤ elapsedMs) :
    (lockStep .real .auth s (.sampleResult elapsedMs)).2 = .touch ∧
      (lockStep .real .auth s (.sampleResult elapsedMs)).1.phase = .touch :=
  touch_when_due .real rfl .auth s hs elapsedMs he

end LeanPi.Lock
