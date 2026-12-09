import PROOF.LeanPiProofs.Models.AuthLockKernel

/-!
# The auth.json lock with LeanPi's kernel refines the model

Row K10 of `FV-LEDGER.md`. `SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockKernel.lean` holds the system, in which each LeanPi
process takes every lock decision from its own `LockClient`. With LeanPi's production client
(`LockVariant.real`), no Pi refresher and `MaxPause + MaxGap ≤ 8`, each step of that system is one step of
the abstract model `AuthLockAll` (`SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/AuthLockAll.lean`) on the state without the clients
and the ghost lock generations:

- `sim_step`: one model action per system step. The kernel's effects at each LeanPi step are read
  off `stepView` (`e_*`); the coupling `Coupled` gives each client's phase and commit flag.
- `refines`: every reachable state of the system abstracts to a reachable state of the model.
- `safe` and `safe_production` (K10): the model's properties hold on every reachable state.
- The replays at the end: the canaries (two refreshers, a Pi writer's cached probe, and a stat
  window of 11 ticks, which breaks LeanPi's ownership), and a client that never touches its lock
  (`noTouch`).
-/

namespace AuthLockKernel

open LeanPi.Lock
open AuthLockAll (Role_IndT PC_IndT TPC_IndT Breach_IndT)
open scoped AuthLockAll

-- The simulation proofs run one simp set over every case of a split; not every case needs all of it.
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P]

/-! ## The model's names for the enum constructors -/

@[simp] theorem pc_Idle : (AuthLockAll.PC_EnumClass.Idle : PCT) = PC_IndT.Idle := rfl
@[simp] theorem pc_Want : (AuthLockAll.PC_EnumClass.Want : PCT) = PC_IndT.Want := rfl
@[simp] theorem pc_Stat1 : (AuthLockAll.PC_EnumClass.Stat1 : PCT) = PC_IndT.Stat1 := rfl
@[simp] theorem pc_Clock1 : (AuthLockAll.PC_EnumClass.Clock1 : PCT) = PC_IndT.Clock1 := rfl
@[simp] theorem pc_Stat2 : (AuthLockAll.PC_EnumClass.Stat2 : PCT) = PC_IndT.Stat2 := rfl
@[simp] theorem pc_RmStale : (AuthLockAll.PC_EnumClass.RmStale : PCT) = PC_IndT.RmStale := rfl
@[simp] theorem pc_Mkdir0 : (AuthLockAll.PC_EnumClass.Mkdir0 : PCT) = PC_IndT.Mkdir0 := rfl
@[simp] theorem pc_Probe : (AuthLockAll.PC_EnumClass.Probe : PCT) = PC_IndT.Probe := rfl
@[simp] theorem pc_ProbeFail : (AuthLockAll.PC_EnumClass.ProbeFail : PCT) = PC_IndT.ProbeFail := rfl
@[simp] theorem pc_Record : (AuthLockAll.PC_EnumClass.Record : PCT) = PC_IndT.Record := rfl
@[simp] theorem pc_StartClock : (AuthLockAll.PC_EnumClass.StartClock : PCT) = PC_IndT.StartClock := rfl
@[simp] theorem pc_Verify0 : (AuthLockAll.PC_EnumClass.Verify0 : PCT) = PC_IndT.Verify0 := rfl
@[simp] theorem pc_Sample0 : (AuthLockAll.PC_EnumClass.Sample0 : PCT) = PC_IndT.Sample0 := rfl
@[simp] theorem pc_Touch0 : (AuthLockAll.PC_EnumClass.Touch0 : PCT) = PC_IndT.Touch0 := rfl
@[simp] theorem pc_Rec0 : (AuthLockAll.PC_EnumClass.Rec0 : PCT) = PC_IndT.Rec0 := rfl
@[simp] theorem pc_Check1 : (AuthLockAll.PC_EnumClass.Check1 : PCT) = PC_IndT.Check1 := rfl
@[simp] theorem pc_Read : (AuthLockAll.PC_EnumClass.Read : PCT) = PC_IndT.Read := rfl
@[simp] theorem pc_Send : (AuthLockAll.PC_EnumClass.Send : PCT) = PC_IndT.Send := rfl
@[simp] theorem pc_Http : (AuthLockAll.PC_EnumClass.Http : PCT) = PC_IndT.Http := rfl
@[simp] theorem pc_HSample : (AuthLockAll.PC_EnumClass.HSample : PCT) = PC_IndT.HSample := rfl
@[simp] theorem pc_HTouch : (AuthLockAll.PC_EnumClass.HTouch : PCT) = PC_IndT.HTouch := rfl
@[simp] theorem pc_HRec : (AuthLockAll.PC_EnumClass.HRec : PCT) = PC_IndT.HRec := rfl
@[simp] theorem pc_Stage : (AuthLockAll.PC_EnumClass.Stage : PCT) = PC_IndT.Stage := rfl
@[simp] theorem pc_PreVerify : (AuthLockAll.PC_EnumClass.PreVerify : PCT) = PC_IndT.PreVerify := rfl
@[simp] theorem pc_PSample : (AuthLockAll.PC_EnumClass.PSample : PCT) = PC_IndT.PSample := rfl
@[simp] theorem pc_PTouch : (AuthLockAll.PC_EnumClass.PTouch : PCT) = PC_IndT.PTouch := rfl
@[simp] theorem pc_PRec : (AuthLockAll.PC_EnumClass.PRec : PCT) = PC_IndT.PRec := rfl
@[simp] theorem pc_Rename : (AuthLockAll.PC_EnumClass.Rename : PCT) = PC_IndT.Rename := rfl
@[simp] theorem pc_Check2 : (AuthLockAll.PC_EnumClass.Check2 : PCT) = PC_IndT.Check2 := rfl
@[simp] theorem pc_Write : (AuthLockAll.PC_EnumClass.Write : PCT) = PC_IndT.Write := rfl
@[simp] theorem pc_Release : (AuthLockAll.PC_EnumClass.Release : PCT) = PC_IndT.Release := rfl
@[simp] theorem pc_RelStat : (AuthLockAll.PC_EnumClass.RelStat : PCT) = PC_IndT.RelStat := rfl
@[simp] theorem pc_RelRm : (AuthLockAll.PC_EnumClass.RelRm : PCT) = PC_IndT.RelRm := rfl
@[simp] theorem role_RSync : (AuthLockAll.Role_EnumClass.RSync : RoleT) = Role_IndT.RSync := rfl
@[simp] theorem role_RWriter : (AuthLockAll.Role_EnumClass.RWriter : RoleT) = Role_IndT.RWriter := rfl
@[simp] theorem role_RRefresher : (AuthLockAll.Role_EnumClass.RRefresher : RoleT) = Role_IndT.RRefresher := rfl
@[simp] theorem role_RLean : (AuthLockAll.Role_EnumClass.RLean : RoleT) = Role_IndT.RLean := rfl
@[simp] theorem tpc_TOff : (AuthLockAll.TPC_EnumClass.TOff : TPCT) = TPC_IndT.TOff := rfl
@[simp] theorem tpc_TWait : (AuthLockAll.TPC_EnumClass.TWait : TPCT) = TPC_IndT.TWait := rfl
@[simp] theorem tpc_TUtimes : (AuthLockAll.TPC_EnumClass.TUtimes : TPCT) = TPC_IndT.TUtimes := rfl
@[simp] theorem breach_CommitOwned : (AuthLockAll.Breach_EnumClass.CommitOwned : BreachT) = Breach_IndT.CommitOwned := rfl
@[simp] theorem breach_StaleCommit : (AuthLockAll.Breach_EnumClass.StaleCommit : BreachT) = Breach_IndT.StaleCommit := rfl
@[simp] theorem breach_ReleaseOwn : (AuthLockAll.Breach_EnumClass.ReleaseOwn : BreachT) = Breach_IndT.ReleaseOwn := rfl
@[simp] theorem breach_TakeoverObserved : (AuthLockAll.Breach_EnumClass.TakeoverObserved : BreachT) = Breach_IndT.TakeoverObserved := rfl
@[simp] theorem breach_RefreshReuse : (AuthLockAll.Breach_EnumClass.RefreshReuse : BreachT) = Breach_IndT.RefreshReuse := rfl
@[simp] theorem breach_Monotone : (AuthLockAll.Breach_EnumClass.Monotone : BreachT) = Breach_IndT.Monotone := rfl
@[simp] theorem breach_Sibling : (AuthLockAll.Breach_EnumClass.Sibling : BreachT) = Breach_IndT.Sibling := rfl

/-! ## The abstraction -/

/-- The model's theory for a run. -/
def thOf (pr : Params P) : AuthLockAll.Theory P RoleT PCT TPCT BreachT :=
  { role := pr.role, MaxPause := pr.MaxPause, MaxGap := pr.MaxGap }

/-- The model's state: the system's state without the lock clients and the ghost lock generations. -/
def abs (c : CState P) : AuthLockAll.State (AuthLockAll.FieldAbstractType P RoleT PCT TPCT BreachT) :=
  { now := c.now, pc := c.pc, tpc := c.tpc, lockOn := c.lockOn, mtimeAt := c.mtimeAt,
    lockProbe := c.lockProbe, owns := c.owns, holder := c.holder, recMatch := c.recMatch,
    recTickAt := c.recTickAt, obs := c.obs, obsSame := c.obsSame, obsStale := c.obsStale,
    seenOn := c.seenOn, seenAt := c.seenAt, gap := c.gap, cached := c.cached,
    comp := c.comp, lost := c.lost, lostAt := c.lostAt, late := c.late, sampleAt := c.sampleAt,
    httpAt := c.httpAt, updAt := c.updAt, pollAt := c.pollAt, stA := c.stA, stB := c.stB,
    snapA := c.snapA, snapB := c.snapB, spent := c.spent, bad := c.bad, committed := c.committed }

/-- The model's transition relation, at the system's theory. -/
abbrev Tr [Inhabited P] (pr : Params P) :=
  (AuthLockAll.relationalTransitionSystem P RoleT PCT TPCT BreachT).tr (thOf pr)

open Veil

variable [Inhabited P]


/-! ## The production kernel's effects -/

section Real

omit [DecidableEq P] [Inhabited P]

variable (pr : Params P) (k : LockClient)

theorem e_start : (ak pr LockClient.init .begin).2 = .mkdir := by
  rw [(ak_fields pr _ _).2.2]; simp [init_view, stepView]

theorem e_mkdir (hv : pr.variant = .real) (hk : k.phase = .mkdir) (b : Bool) :
    (ak pr k (.mkdirResult b)).2 = if b then .record else .stat := by
  rw [(ak_fields pr k _).2.2]; cases b <;> simp [LockClient.view, hk, stepView, hv, LockVariant.real]

theorem e_stat (hk : k.phase = .stat) (b : Bool) (a : Nat) :
    (afterWait pr (ak pr k (.statResult b a))).2 = if b = true ∧ a > 30000 then .stat2 else .mkdir := by
  have hv := ak_view pr k (.statResult b a)
  simp only [LockClient.view, hk, stepView, retryView, LockConfig.auth] at hv
  split at hv
  · rename_i hb
    obtain ⟨-, -, h3⟩ := view_parts hv
    have : b = true ∧ a > 30000 := by simpa using hb
    have e : (afterWait pr (ak pr k (.statResult b a))).2 = .stat2 := by
      simp only [afterWait, h3, reduceCtorEq, ite_false]
    rw [e]; simp only [this, eq_self_iff_true, and_self, ↓reduceIte]
  · rename_i hb
    simp only [Bool.false_eq_true, ite_false] at hv
    obtain ⟨h1, -, h3⟩ := view_parts hv
    have hw := m_wait pr _ h1
    have : ¬ (b = true ∧ a > 30000) := by simpa using hb
    have e : (afterWait pr (ak pr k (.statResult b a))).2 = .mkdir := by
      simp only [afterWait, h3, ite_true]; exact hw.2
    rw [e]; simp only [this, ↓reduceIte]

theorem e_stat2 (hk : k.phase = .stat2) (b : Bool) :
    (afterWait pr (ak pr k (.stat2Result b))).2 = if b then .removeStale else .mkdir := by
  have hv := ak_view pr k (.stat2Result b)
  simp only [LockClient.view, hk, stepView, retryView, LockConfig.auth] at hv
  split at hv
  · rename_i hb
    obtain ⟨-, -, h3⟩ := view_parts hv
    have e : (afterWait pr (ak pr k (.stat2Result b))).2 = .removeStale := by
      simp only [afterWait, h3, reduceCtorEq, ite_false]
    rw [e]; simp only [hb, ↓reduceIte]
  · rename_i hb
    simp only [Bool.false_eq_true, ite_false] at hv
    obtain ⟨h1, -, h3⟩ := view_parts hv
    have hw := m_wait pr _ h1
    have e : (afterWait pr (ak pr k (.stat2Result b))).2 = .mkdir := by
      simp only [afterWait, h3, ite_true]; exact hw.2
    rw [e]; simp only [hb, Bool.false_eq_true, ↓reduceIte]

theorem e_removed (hk : k.phase = .removeStale) : (ak pr k .removed).2 = .mkdir := by
  rw [(ak_fields pr k _).2.2]; simp [LockClient.view, hk, stepView, retryView, LockConfig.auth]

theorem e_recorded (hk : k.phase = .record) : (ak pr k .recorded).2 = .startClock := by
  rw [(ak_fields pr k _).2.2]; simp [LockClient.view, hk, stepView, LockConfig.auth]

theorem e_clock (hk : k.phase = .startClock) : (ak pr k .clockStarted).2 = .verify := by
  rw [(ak_fields pr k _).2.2]; simp [LockClient.view, hk, stepView]

theorem e_verify (hv : pr.variant = .real) (hk : k.phase = .verify) (b : Bool) :
    (verifyStep pr k b).2 = if b then .sample else .lost := by
  simp only [verifyStep]; rw [(ak_fields pr k _).2.2]
  cases b <;> simp [LockClient.view, hk, stepView, hv, LockVariant.real]

theorem e_poll (hv : pr.variant = .real) (hk : k.phase = .action) (b : Bool) :
    (pollStep pr k b).2 = if b then .sample else .lost := by
  have h1 := ak_fields pr k .renew
  simp only [LockClient.view, hk, stepView, LockConfig.auth, ite_true] at h1
  simp only [pollStep, h1.2.2, ite_true]
  exact e_verify pr _ hv h1.1 b

theorem e_sample (hv : pr.variant = .real) (hk : k.phase = .sample) (e : Nat) :
    (ak pr k (.sampleResult e)).2 =
      if e ≥ 2000 then .touch else if k.toCommit then .commit else .runAction := by
  rw [(ak_fields pr k _).2.2]
  by_cases he : e ≥ 2000 <;> cases ht : k.toCommit <;>
    simp [LockClient.view, hk, ht, he, stepView, hv, LockVariant.real, LockConfig.auth, resumeView]

theorem e_touched (hk : k.phase = .touch) : (ak pr k .touched).2 = .recordTouch :=
  (m_touched pr k hk).1

theorem e_touchRecorded (hk : k.phase = .recordTouch) :
    (ak pr k .touchRecorded).2 = if k.toCommit then .commit else .runAction := by
  rw [(ak_fields pr k _).2.2]
  cases ht : k.toCommit <;> simp [LockClient.view, hk, ht, stepView, resumeView]

theorem e_stage (hv : pr.variant = .real) (hk : k.phase = .action) :
    (ak pr k .commitRequested).2 = .verify := by
  rw [(ak_fields pr k _).2.2]; simp [LockClient.view, hk, stepView, hv, LockVariant.real, LockConfig.auth]

theorem e_release (hk : k.phase = .releaseStat) (b : Bool) :
    (ak pr k (.releaseResult b)).2 = if b then .releaseRemove else .done := by
  rw [(ak_fields pr k _).2.2]; cases b <;> simp [LockClient.view, hk, stepView]

end Real

/-- Prove an `if` of propositions from both branches, whatever the condition's form. -/
theorem ite_intro {c : Prop} {_ : Decidable c} {a b : Prop} (ha : c → a) (hb : ¬ c → b) : ite c a b := by
  by_cases h : c
  · simpa [h] using ha h
  · simpa [h] using hb h

omit [DecidableEq P] in
theorem age_stale (a b : Nat) : (a - b) * 1000 > 30000 ↔ a > b + 30 := by omega

omit [DecidableEq P] in
theorem age_renew (a b : Nat) : (a - b) * 1000 ≥ 2000 ↔ a ≥ b + 2 := by omega

omit [DecidableEq P] [Inhabited P] in
@[simp] theorem newA_lateRename (pr : Params P) (c : CState P) (p : P) (x : P → Bool) :
    newA pr { c with lateRename := x } p = newA pr c p := rfl

omit [DecidableEq P] [Inhabited P] in
@[simp] theorem newB_lateRename (pr : Params P) (c : CState P) (p : P) (x : P → Bool) :
    newB pr { c with lateRename := x } p = newB pr c p := rfl

omit [DecidableEq P] [Inhabited P] in
theorem commitBreach_lateRename (pr : Params P) (c : CState P) (p : P) (x : P → Bool) (b : BreachT) :
    commitBreach pr { c with lateRename := x } p b ↔ commitBreach pr c p b := Iff.rfl

/-! ## One model step per system step -/

theorem sim_respond (pr : Params P) (c c' : CState P) (p : P)
    (h : step pr c (.respond p) = some c') : Tr pr (abs c) (.Respond p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.Respond.ext.derived_eq, AuthLockAll.Respond.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    refine ⟨by simpa [abs] using hg.1, by simpa [abs] using hg.2, ?_⟩
    by_cases hs : c.spent (c.snapA p) = true <;> by_cases hl : pr.role p = .RLean <;>
      simp only [hs, hl, ite_true, ite_false, Bool.false_eq_true] at h <;> cases h <;>
      simp [abs, thOf, AuthLockAll.isLean, hs, hl, upd, setBad] <;>
      (intro a; by_cases ha : c.snapA p = a <;> simp [ha])
  · intro h; cases h

theorem sim_start (pr : Params P) (c c' : CState P) (p : P)
    (h : step pr c (.start p) = some c') : Tr pr (abs c) (.Start p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.Start.ext.derived_eq, AuthLockAll.Start.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    by_cases hl : pr.role p = .RLean <;>
      simp only [hl, ite_true, ite_false, e_start pr] at h <;> cases h <;>
      simp [abs, hg.1, hg.2, upd]
  · intro h; cases h

theorem sim_check1 (pr : Params P) (c c' : CState P) (p : P)
    (h : step pr c (.check1 p) = some c') : Tr pr (abs c) (.Check1 p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.Check1.ext.derived_eq, AuthLockAll.Check1.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    cases h
    refine ⟨by simpa [abs] using hg, ?_⟩
    by_cases hm : c.comp p = true <;> simp [abs, hm, upd]
  · intro h; cases h

theorem sim_check2 (pr : Params P) (c c' : CState P) (p : P)
    (h : step pr c (.check2 p) = some c') : Tr pr (abs c) (.Check2 p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.Check2.ext.derived_eq, AuthLockAll.Check2.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    cases h
    refine ⟨by simpa [abs] using hg, ?_⟩
    by_cases hm : c.comp p = true <;> simp [abs, hm, upd]
  · intro h; cases h

theorem sim_read (pr : Params P) (c c' : CState P) (p : P)
    (h : step pr c (.read p) = some c') : Tr pr (abs c) (.Read p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.Read.ext.derived_eq, AuthLockAll.Read.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    cases h
    refine ⟨by simpa [abs] using hg, ?_⟩
    simp only [abs, thOf, AuthLockAll.isSync, AuthLockAll.isWriter, role_RSync, role_RWriter]
    by_cases h1 : pr.role p = .RSync <;> by_cases h2 : pr.role p = .RWriter <;> simp [h1, h2, upd]
  · intro h; cases h

theorem sim_send (pr : Params P) (c c' : CState P) (p : P)
    (h : step pr c (.send p) = some c') : Tr pr (abs c) (.Send p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.Send.ext.derived_eq, AuthLockAll.Send.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    cases h
    exact ⟨by simpa [abs] using hg, by simp [abs, upd]⟩
  · intro h; cases h

theorem sim_stage (pr : Params P) (hv : pr.variant = .real) (c c' : CState P) (p : P) (hc : Coupled pr c)
    (h : step pr c (.stage p) = some c') : Tr pr (abs c) (.Stage p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.Stage.ext.derived_eq, AuthLockAll.Stage.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    have hk : (c.lk p).phase = .action := by simpa [hg.1, Match] using hc p hg.2
    simp only [e_stage pr _ hv hk, ite_true] at h
    cases h
    exact ⟨by simpa [abs] using hg.1, by simp [abs, upd]⟩
  · intro h; cases h

theorem sim_startClock (pr : Params P) (c c' : CState P) (p : P) (hc : Coupled pr c)
    (h : step pr c (.startClock p) = some c') : Tr pr (abs c) (.StartClock p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.StartClock.ext.derived_eq, AuthLockAll.StartClock.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    have hk : (c.lk p).phase = .startClock := by simpa [hg.1, Match] using hc p hg.2
    simp only [e_clock pr _ hk, ite_true] at h
    cases h
    exact ⟨by simpa [abs] using hg.1, by simp [abs, upd]⟩
  · intro h; cases h

theorem sim_record (pr : Params P) (c c' : CState P) (p : P) (hc : Coupled pr c)
    (h : step pr c (.record p) = some c') : Tr pr (abs c) (.Record p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.Record.ext.derived_eq, AuthLockAll.Record.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    have hk : (c.lk p).phase = .record := by simpa [hg.1, Match] using hc p hg.2
    simp only [e_recorded pr _ hk, ite_true] at h
    cases h
    refine ⟨by simpa [abs] using hg.1, ?_⟩
    by_cases hx : c.lockOn = true ∧ c.lockProbe = true <;> simp [abs, upd, hx]
  · intro h; cases h

theorem sim_verify0 (pr : Params P) (hv : pr.variant = .real) (c c' : CState P) (p : P) (hc : Coupled pr c)
    (h : step pr c (.verify0 p) = some c') : Tr pr (abs c) (.Verify0 p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.Verify0.ext.derived_eq, AuthLockAll.Verify0.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    have hm := hc p hg.2
    simp only [hg.1, Match] at hm
    have hk := hm.1
    simp only [e_verify pr _ hv hk] at h
    refine ⟨by simpa [abs] using hg.1, ?_⟩
    by_cases hb : c.lockOn = true ∧ c.recMatch p = true
    · have hb' : (c.lockOn && c.recMatch p) = true := by simp [hb]
      simp only [hb', ite_true] at h
      cases h
      simp [abs, hb, upd, verified]
    · have hb' : (c.lockOn && c.recMatch p) = false := by simpa using hb
      simp only [hb', Bool.false_eq_true, ite_false, reduceCtorEq] at h
      cases h
      simp only [abs]
      apply ite_intro
      · intro h1; exact absurd h1 hb
      · intro _; simp [upd]
  · intro h; cases h

theorem sim_preVerify (pr : Params P) (hv : pr.variant = .real) (c c' : CState P) (p : P) (hc : Coupled pr c)
    (h : step pr c (.preVerify p) = some c') : Tr pr (abs c) (.PreVerify p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.PreVerify.ext.derived_eq, AuthLockAll.PreVerify.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    have hm := hc p hg.2
    simp only [hg.1, Match] at hm
    have hk := hm.1
    simp only [e_verify pr _ hv hk] at h
    refine ⟨by simpa [abs] using hg.1, ?_⟩
    by_cases hb : c.lockOn = true ∧ c.recMatch p = true
    · have hb' : (c.lockOn && c.recMatch p) = true := by simp [hb]
      simp only [hb', ite_true] at h
      cases h
      simp [abs, hb, upd, verified]
    · have hb' : (c.lockOn && c.recMatch p) = false := by simpa using hb
      simp only [hb', Bool.false_eq_true, ite_false, reduceCtorEq] at h
      cases h
      simp only [abs]
      apply ite_intro
      · intro h1; exact absurd h1 hb
      · intro _; simp [upd]
  · intro h; cases h

theorem sim_poll (pr : Params P) (hv : pr.variant = .real) (c c' : CState P) (p : P) (hc : Coupled pr c)
    (h : step pr c (.poll p) = some c') : Tr pr (abs c) (.Poll p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.Poll.ext.derived_eq, AuthLockAll.Poll.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    have hk : (c.lk p).phase = .action := by simpa [hg.1, Match] using hc p hg.2
    simp only [e_poll pr _ hv hk] at h
    refine ⟨by simpa [abs] using hg.1, by simpa [abs, thOf, AuthLockAll.isLean] using hg.2, ?_⟩
    by_cases hb : c.lockOn = true ∧ c.recMatch p = true
    · have hb' : (c.lockOn && c.recMatch p) = true := by simp [hb]
      simp only [hb', ite_true] at h
      cases h
      simp [abs, hb, upd, verified]
    · have hb' : (c.lockOn && c.recMatch p) = false := by simpa using hb
      simp only [hb', Bool.false_eq_true, ite_false, reduceCtorEq] at h
      cases h
      simp only [abs]
      apply ite_intro
      · intro h1; exact absurd h1 hb
      · intro _; simp [upd]
  · intro h; cases h

theorem sim_relStat (pr : Params P) (c c' : CState P) (p : P) (hc : Coupled pr c)
    (h : step pr c (.relStat p) = some c') : Tr pr (abs c) (.RelStat p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.RelStat.ext.derived_eq, AuthLockAll.RelStat.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    have hk : (c.lk p).phase = .releaseStat := by simpa [hg.1, Match] using hc p hg.2
    simp only [e_release pr _ hk] at h
    refine ⟨by simpa [abs] using hg.1, ?_⟩
    by_cases hb : c.lockOn = true ∧ c.recMatch p = true
    · have hb' : (c.lockOn && c.recMatch p) = true := by simp [hb]
      simp only [hb', ite_true] at h
      cases h
      simp [abs, hb, upd]
    · have hb' : (c.lockOn && c.recMatch p) = false := by simpa using hb
      simp only [hb', Bool.false_eq_true, ite_false, reduceCtorEq] at h
      cases h
      simp only [abs]
      apply ite_intro
      · intro h1; exact absurd h1 hb
      · intro _; simp [upd]
  · intro h; cases h

theorem sim_relRm (pr : Params P) (c c' : CState P) (p : P) (hc : Coupled pr c)
    (h : step pr c (.relRm p) = some c') : Tr pr (abs c) (.RelRm p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.RelRm.ext.derived_eq, AuthLockAll.RelRm.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    have hk : (c.lk p).phase = .releaseRemove := by simpa [hg.1, Match] using hc p hg.2
    simp only [(m_releaseRemoved pr _ hk).1, ite_true] at h
    refine ⟨by simpa [abs] using hg.1, ?_⟩
    by_cases hon : c.lockOn = true <;> by_cases ho : c.owns p = true <;>
      simp only [hon, ho, ite_true, ite_false, Bool.false_eq_true, not_true, not_false_eq_true] at h <;>
      cases h <;> simp [abs, hon, ho, upd, removeLock, setBad]
  · intro h; cases h

theorem sim_abort (pr : Params P) (c c' : CState P) (p : P) (hc : Coupled pr c)
    (h : step pr c (.abort p) = some c') : Tr pr (abs c) (.Abort p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.Abort.ext.derived_eq, AuthLockAll.Abort.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    refine ⟨by simpa [abs] using hg, ?_⟩
    by_cases hl : pr.role p = .RLean
    · have hk : (c.lk p).phase = .action := by simpa [hg, Match] using hc p hl
      have hf := (m_finish pr (c.lk p) (by simp [hk, LockPhase.held])).1
      simp only [hl, ite_true, hf] at h
      cases h
      simp [abs, thOf, AuthLockAll.isLean, hl, upd]
    · simp only [hl, ite_false] at h
      cases h
      simp [abs, thOf, AuthLockAll.isLean, hl, upd]
  · intro h; cases h

theorem sim_release (pr : Params P) (c c' : CState P) (p : P)
    (h : step pr c (.release p) = some c') : Tr pr (abs c) (.Release p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.Release.ext.derived_eq, AuthLockAll.Release.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    refine ⟨by simpa [abs] using hg, ?_⟩
    by_cases hm : c.comp p = true <;> by_cases hon : c.lockOn = true <;> by_cases ho : c.owns p = true <;>
      by_cases ht : c.tpc p = .TWait <;>
      simp only [hm, hon, ho, ht, ite_true, ite_false, Bool.false_eq_true, not_true, not_false_eq_true,
        true_and, false_and, and_true, and_false] at h <;>
      cases h <;> simp [abs, hm, hon, ho, ht, upd, removeLock, setBad]
  · intro h; cases h

theorem sim_probeFail (pr : Params P) (c c' : CState P) (p : P)
    (h : step pr c (.probeFail p) = some c') : Tr pr (abs c) (.ProbeFail p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.ProbeFail.ext.derived_eq, AuthLockAll.ProbeFail.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    refine ⟨by simpa [abs] using hg, ?_⟩
    by_cases hon : c.lockOn = true <;> by_cases ho : c.owns p = true <;>
      simp only [hon, ho, ite_true, ite_false, Bool.false_eq_true, not_true, not_false_eq_true] at h <;>
      cases h <;> simp [abs, hon, ho, upd, removeLock, setBad]
  · intro h; cases h

theorem sim_rmStale (pr : Params P) (c c' : CState P) (p : P) (hc : Coupled pr c)
    (h : step pr c (.rmStale p) = some c') : Tr pr (abs c) (.RmStale p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.RmStale.ext.derived_eq, AuthLockAll.RmStale.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    refine ⟨by simpa [abs] using hg, ?_⟩
    by_cases hl : pr.role p = .RLean
    · have hk : (c.lk p).phase = .removeStale := by simpa [hg, Match] using hc p hl
      simp only [hl, ite_true, e_removed pr _ hk] at h
      by_cases hon : c.lockOn = true <;> by_cases ho : c.obsSame p = true <;>
        simp only [hon, ho, ite_true, ite_false, Bool.false_eq_true, not_true, not_false_eq_true] at h <;>
        cases h <;> simp [abs, thOf, AuthLockAll.isLean, hl, hon, ho, upd, removeLock, setBad]
    · simp only [hl, ite_false] at h
      by_cases hon : c.lockOn = true <;> by_cases ho : c.obsSame p = true <;>
        simp only [hon, ho, ite_true, ite_false, Bool.false_eq_true, not_true, not_false_eq_true] at h <;>
        cases h <;> simp [abs, thOf, AuthLockAll.isLean, hl, hon, ho, upd, removeLock, setBad]
  · intro h; cases h

theorem sim_timerStat (pr : Params P) (c c' : CState P) (p : P)
    (h : step pr c (.timerStat p) = some c') : Tr pr (abs c) (.TimerStat p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.TimerStat.ext.derived_eq, AuthLockAll.TimerStat.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    refine ⟨by simpa [abs] using hg.1, by simpa [abs] using hg.2, ?_⟩
    by_cases hb : c.lockOn = true ∧ c.recMatch p = true
    · simp only [hb, and_self, ite_true] at h
      cases h
      simp [abs, hb, upd]
    · simp only [hb, ite_false] at h
      cases h
      simp only [abs]
      apply ite_intro
      · intro h1; exact absurd h1 hb
      · intro _; simp [upd]
  · intro h; cases h

theorem sim_tick (pr : Params P) (hall : ∀ p, p ∈ pr.procs) (c c' : CState P)
    (h : step pr c .tick = some c') : Tr pr (abs c) .Tick (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    cases h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.Tick.ext.derived_eq, AuthLockAll.Tick.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    simp only [abs, thOf, AuthLockAll.holding, AuthLockAll.overdue, AuthLockAll.instant,
      AuthLockAll.isLean, readFrom, getFrom, id, dsimpFieldRepresentationGet, pc_Idle, pc_Want,
      pc_Stat1, pc_Clock1, pc_Stat2, pc_RmStale, pc_Mkdir0, pc_Http, tpc_TUtimes, tpc_TWait, role_RLean,
      ge_iff_le]
    refine ⟨fun q => by simpa [holding, overdue, instant] using hg.1 q (hall q),
      fun q hq hs => hg.2 q (hall q) ⟨hq, hs⟩, ?_⟩
    simp only [holding, overdue, instant]
    congr 1
  · intro h; cases h

theorem sim_mkdir (pr : Params P) (hv : pr.variant = .real) (c c' : CState P) (p : P) (hc : Coupled pr c)
    (h : step pr c (.mkdir p) = some c') : Tr pr (abs c) (.Mkdir p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.Mkdir.ext.derived_eq, AuthLockAll.Mkdir.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    refine ⟨by simpa [abs] using hg, ?_⟩
    by_cases hl : pr.role p = .RLean
    · have hw : c.pc p = .Want := by
        rcases hg with hg | hg
        · exact hg
        · have := hc p hl; simp [hg, Match] at this
      have hk : (c.lk p).phase = .mkdir := by simpa [hw, Match] using hc p hl
      simp only [hl, ite_true, e_mkdir pr _ hv hk] at h
      by_cases hon : c.lockOn = true <;> simp only [hon, ↓reduceIte, reduceCtorEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, true_and, false_and, and_true, and_false, not_true, not_false_eq_true, true_or, false_or, or_true, or_false] at h <;> cases h <;>
        simp [abs, thOf, AuthLockAll.isLean, hl, hon, hw, upd, createLock, newMtime]
    · simp only [hl, ite_false] at h
      by_cases hon : c.lockOn = true <;> by_cases hm : c.pc p = .Mkdir0 <;>
        simp only [hon, hm, ↓reduceIte, reduceCtorEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, true_and, false_and, and_true, and_false, not_true, not_false_eq_true, true_or, false_or, or_true, or_false] at h <;> cases h <;>
        simp [abs, thOf, AuthLockAll.isLean, hl, hon, hm, upd, createLock, newMtime]
  · intro h; cases h

theorem sim_stat1 (pr : Params P) (c c' : CState P) (p : P)
    (h : step pr c (.stat1 p) = some c') : Tr pr (abs c) (.Stat1 p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.Stat1.ext.derived_eq, AuthLockAll.Stat1.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    refine ⟨by simpa [abs] using hg, ?_⟩
    by_cases hon : c.lockOn = true <;> simp only [hon, ↓reduceIte, reduceCtorEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, true_and, false_and, and_true, and_false, not_true, not_false_eq_true, true_or, false_or, or_true, or_false] at h <;> cases h <;>
      simp [abs, hon, upd]
  · intro h; cases h

theorem sim_clock1 (pr : Params P) (c c' : CState P) (p : P) (hc : Coupled pr c)
    (h : step pr c (.clock1 p) = some c') : Tr pr (abs c) (.Clock1 p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.Clock1.ext.derived_eq, AuthLockAll.Clock1.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    refine ⟨by simpa [abs] using hg, ?_⟩
    by_cases hl : pr.role p = .RLean
    · have hk : (c.lk p).phase = .stat := by simpa [hg, Match] using hc p hl
      simp only [hl, ite_true, e_stat pr _ hk, age_stale] at h
      by_cases hon : c.seenOn p = true <;> by_cases ha : c.now > c.seenAt p + 30 <;>
        simp only [hon, ha, ↓reduceIte, reduceCtorEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, true_and, false_and, and_true, and_false, not_true, not_false_eq_true, true_or, false_or, or_true, or_false] at h <;> cases h <;>
        simp [abs, thOf, AuthLockAll.isLean, AuthLockAll.isSync, hl, hon, ha, upd]
    · simp only [hl, ite_false] at h
      by_cases hs : pr.role p = .RSync
      · by_cases hon : c.seenOn p = true <;> by_cases ha : c.seenAt p + 10 < c.now <;>
          simp only [hon, ha, hs, gt_iff_lt, decide_true, decide_false, ↓reduceIte, reduceCtorEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, true_and, false_and, and_true, and_false, not_true, not_false_eq_true, true_or, false_or, or_true, or_false] at h <;> cases h <;>
          simp [abs, thOf, AuthLockAll.isLean, AuthLockAll.isSync, hl, hon, ha, hs, upd]
      · by_cases hon : c.seenOn p = true <;> by_cases ha : c.seenAt p + 30 < c.now <;>
          simp only [hon, ha, hs, gt_iff_lt, decide_true, decide_false, ↓reduceIte, reduceCtorEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, true_and, false_and, and_true, and_false, not_true, not_false_eq_true, true_or, false_or, or_true, or_false] at h <;> cases h <;>
          simp [abs, thOf, AuthLockAll.isLean, AuthLockAll.isSync, hl, hon, ha, hs, upd]
  · intro h; cases h

theorem sim_stat2 (pr : Params P) (c c' : CState P) (p : P) (hc : Coupled pr c)
    (h : step pr c (.stat2 p) = some c') : Tr pr (abs c) (.Stat2 p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.Stat2.ext.derived_eq, AuthLockAll.Stat2.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    have hk : (c.lk p).phase = .stat2 := by simpa [hg.1, Match] using hc p hg.2
    simp only [e_stat2 pr _ hk] at h
    refine ⟨by simpa [abs] using hg.1, ?_⟩
    by_cases hb : c.lockOn = true ∧ c.obs p = true
    · have hb' : (c.lockOn && c.obs p) = true := by simp [hb]
      simp only [hb', ite_true] at h
      cases h
      simp [abs, hb, upd]
    · have hb' : (c.lockOn && c.obs p) = false := by simpa using hb
      simp only [hb', Bool.false_eq_true, ite_false, reduceCtorEq] at h
      cases h
      simp only [abs]
      apply ite_intro
      · intro h1; exact absurd h1 hb
      · intro _; simp [upd]
  · intro h; cases h

theorem sim_probe (pr : Params P) (c c' : CState P) (p : P)
    (h : step pr c (.probe p) = some c') : Tr pr (abs c) (.Probe p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.Probe.ext.derived_eq, AuthLockAll.Probe.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    refine ⟨by simpa [abs] using hg, ?_⟩
    by_cases hon : c.lockOn = true
    · by_cases hca : c.cached p = true <;>
        by_cases ha : pr.role p = .RWriter ∨ pr.role p = .RRefresher <;>
        by_cases hpr : c.lockProbe = true <;>
        simp only [hon, hca, ha, hpr, ↓reduceIte, reduceCtorEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, true_and, false_and, and_true, and_false, not_true, not_false_eq_true, true_or, false_or, or_true, or_false] at h <;> cases h <;>
        simp [abs, thOf, AuthLockAll.piAsync, hon, hca, ha, hpr, upd]
    · simp only [hon, ↓reduceIte, reduceCtorEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, true_and, false_and, and_true, and_false, not_true, not_false_eq_true, true_or, false_or, or_true, or_false] at h
      cases h
      simp [abs, hon, upd]
  · intro h; cases h

theorem sim_sample (pr : Params P) (hv : pr.variant = .real) (c c' : CState P) (p : P) (hc : Coupled pr c)
    (h : step pr c (.sample p) = some c') : Tr pr (abs c) (.Sample p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.Sample.ext.derived_eq, AuthLockAll.Sample.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    obtain ⟨hx, hl⟩ := hg
    refine ⟨by simpa [abs] using hx, ?_⟩
    have hm := hc p hl
    rcases hx with hx | hx | hx <;> simp only [hx, Match] at hm <;>
      simp only [e_sample pr _ hv hm.1, hm.2, age_renew] at h <;>
      by_cases ht : c.now ≥ c.sampleAt p + 2 <;>
      simp only [hx, ht, ↓reduceIte, reduceCtorEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, true_and, false_and, and_true, and_false, not_true, not_false_eq_true, true_or, false_or, or_true, or_false] at h <;> cases h <;>
      simp [abs, hx, ht, upd]
  · intro h; cases h

theorem sim_touch (pr : Params P) (c c' : CState P) (p : P) (hc : Coupled pr c)
    (h : step pr c (.touch p) = some c') : Tr pr (abs c) (.Touch p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.Touch.ext.derived_eq, AuthLockAll.Touch.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    obtain ⟨hx, hl⟩ := hg
    have hk : (c.lk p).phase = .touch := by
      have hm := hc p hl
      rcases hx with hx | hx | hx <;> simp only [hx, Match] at hm <;> exact hm.1
    simp only [e_touched pr _ hk, ite_true] at h
    refine ⟨by simpa [abs] using hx, ?_⟩
    by_cases hon : c.lockOn = true <;> simp only [hon, ↓reduceIte, reduceCtorEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, true_and, false_and, and_true, and_false, not_true, not_false_eq_true, true_or, false_or, or_true, or_false] at h <;> cases h <;>
      rcases hx with hx | hx | hx <;> simp [abs, hon, hx, upd, newMtime]
  · intro h; cases h

theorem sim_recordTouch (pr : Params P) (c c' : CState P) (p : P) (hc : Coupled pr c)
    (h : step pr c (.recordTouch p) = some c') : Tr pr (abs c) (.RecordTouch p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.RecordTouch.ext.derived_eq, AuthLockAll.RecordTouch.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    obtain ⟨hx, hl⟩ := hg
    refine ⟨by simpa [abs] using hx, ?_⟩
    have hm := hc p hl
    rcases hx with hx | hx | hx <;> simp only [hx, Match] at hm <;>
      simp only [e_touchRecorded pr _ hm.1, hm.2] at h <;>
      simp only [hx, ↓reduceIte, reduceCtorEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, true_and, false_and, and_true, and_false, not_true, not_false_eq_true, true_or, false_or, or_true, or_false] at h <;> cases h <;>
      by_cases hy : c.lockOn = true ∧ c.lockProbe = true <;> simp [abs, hx, hy, upd]
  · intro h; cases h

theorem sim_timerUtimes (pr : Params P) (c c' : CState P) (p : P)
    (h : step pr c (.timerUtimes p) = some c') : Tr pr (abs c) (.TimerUtimes p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.TimerUtimes.ext.derived_eq, AuthLockAll.TimerUtimes.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    refine ⟨by simpa [abs] using hg, ?_⟩
    by_cases hon : c.lockOn = true <;> by_cases hi : c.pc p = .Idle <;>
      simp only [hon, hi, ne_eq, decide_true, decide_false, Bool.or_false, Bool.or_true, ↓reduceIte, reduceCtorEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, true_and, false_and, and_true, and_false, not_true, not_false_eq_true, true_or, false_or, or_true, or_false] at h <;>
      cases h <;> simp [abs, hon, hi, upd, newMtime]
  · intro h; cases h

theorem sim_rename (pr : Params P) (c c' : CState P) (p : P) (hc : Coupled pr c)
    (h : step pr c (.rename p) = some c') : Tr pr (abs c) (.Rename p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.Rename.ext.derived_eq, AuthLockAll.Rename.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    have hk : (c.lk p).phase = .commit := by simpa [hg.1, Match] using hc p hg.2
    have hf := (m_finish pr (c.lk p) (by simp [hk, LockPhase.held])).1
    simp only [hf, ite_true] at h
    cases h
    refine ⟨by simpa [abs] using hg.1, ?_⟩
    have hr := hg.2
    clear hc hk hf hg
    simp only [abs, thOf, AuthLockAll.isRefresher, AuthLockAll.isWriter, id, hr, role_RLean, role_RWriter,
      role_RRefresher, ne_eq, upd, pc_RelStat, pc_Release, breach_CommitOwned, breach_StaleCommit,
      breach_Monotone, breach_Sibling, commit, newA, newB, refresher, newA_lateRename, newB_lateRename,
      commitBreach_lateRename, ↓reduceIte, reduceCtorEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, true_and, false_and, and_true, and_false, not_true, not_false_eq_true, true_or, false_or, or_true, or_false]
    all_goals (try (apply ite_intro <;> intro))
    all_goals (try (apply ite_intro <;> intro))
    all_goals (try (apply ite_intro <;> intro))
    all_goals (try (apply ite_intro <;> intro))
    all_goals simp only [AuthLockAll.State.mk.injEq, true_and, and_true]
    all_goals refine ⟨?_, ?_, ?_⟩
    all_goals (try (funext x; by_cases hx : p = x <;> simp [hx, upd]; done))
    all_goals (funext a b; by_cases hq : p = a <;> cases b <;> grind [commitBreach, newA, newB, refresher])
  · intro h; cases h

theorem sim_write (pr : Params P) (c c' : CState P) (p : P)
    (h : step pr c (.write p) = some c') : Tr pr (abs c) (.Write p) (abs c') := by
  revert h; simp only [step]
  split
  · rename_i hg
    intro h
    (simp only [Tr, AuthLockAll.relationalTransitionSystem, AuthLockAll.Next, AuthLockAll.NextAct, AuthLockAll.Write.ext.derived_eq, AuthLockAll.Write.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    cases h
    refine ⟨by simpa [abs] using hg, ?_⟩
    clear hg
    cases hr : pr.role p <;>
    simp only [abs, thOf, AuthLockAll.isRefresher, AuthLockAll.isWriter, id, hr, role_RLean, role_RWriter,
      role_RRefresher, ne_eq, upd, pc_RelStat, pc_Release, breach_CommitOwned, breach_StaleCommit,
      breach_Monotone, breach_Sibling, commit, newA, newB, refresher, newA_lateRename, newB_lateRename,
      commitBreach_lateRename, ↓reduceIte, reduceCtorEq, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, true_and, false_and, and_true, and_false, not_true, not_false_eq_true, true_or, false_or, or_true, or_false]
    all_goals (try (apply ite_intro <;> intro))
    all_goals (try (apply ite_intro <;> intro))
    all_goals (try (apply ite_intro <;> intro))
    all_goals (try (apply ite_intro <;> intro))
    all_goals simp only [AuthLockAll.State.mk.injEq, true_and, and_true]
    all_goals refine ⟨?_, ?_, ?_⟩
    all_goals (try (funext x; by_cases hx : p = x <;> simp [hx, upd]; done))
    all_goals (funext a b; by_cases hq : p = a <;> cases b <;> grind [commitBreach, newA, newB, refresher])
  · intro h; cases h

/-! ## Refinement -/

/-- Every step of the system is a step of the model, with LeanPi's production client. -/
theorem sim_step (pr : Params P) (hv : pr.variant = .real) (hall : ∀ p, p ∈ pr.procs)
    (c c' : CState P) (l : Label P) (hc : Coupled pr c) (h : step pr c l = some c') :
    ∃ al, Tr pr (abs c) al (abs c') := by
  cases l with
  | tick => exact ⟨_, sim_tick pr hall c c' h⟩
  | start p => exact ⟨_, sim_start pr c c' p h⟩
  | mkdir p => exact ⟨_, sim_mkdir pr hv c c' p hc h⟩
  | stat1 p => exact ⟨_, sim_stat1 pr c c' p h⟩
  | clock1 p => exact ⟨_, sim_clock1 pr c c' p hc h⟩
  | stat2 p => exact ⟨_, sim_stat2 pr c c' p hc h⟩
  | rmStale p => exact ⟨_, sim_rmStale pr c c' p hc h⟩
  | probe p => exact ⟨_, sim_probe pr c c' p h⟩
  | probeFail p => exact ⟨_, sim_probeFail pr c c' p h⟩
  | record p => exact ⟨_, sim_record pr c c' p hc h⟩
  | startClock p => exact ⟨_, sim_startClock pr c c' p hc h⟩
  | verify0 p => exact ⟨_, sim_verify0 pr hv c c' p hc h⟩
  | check1 p => exact ⟨_, sim_check1 pr c c' p h⟩
  | read p => exact ⟨_, sim_read pr c c' p h⟩
  | send p => exact ⟨_, sim_send pr c c' p h⟩
  | respond p => exact ⟨_, sim_respond pr c c' p h⟩
  | abort p => exact ⟨_, sim_abort pr c c' p hc h⟩
  | poll p => exact ⟨_, sim_poll pr hv c c' p hc h⟩
  | sample p => exact ⟨_, sim_sample pr hv c c' p hc h⟩
  | touch p => exact ⟨_, sim_touch pr c c' p hc h⟩
  | recordTouch p => exact ⟨_, sim_recordTouch pr c c' p hc h⟩
  | stage p => exact ⟨_, sim_stage pr hv c c' p hc h⟩
  | preVerify p => exact ⟨_, sim_preVerify pr hv c c' p hc h⟩
  | rename p => exact ⟨_, sim_rename pr c c' p hc h⟩
  | check2 p => exact ⟨_, sim_check2 pr c c' p h⟩
  | write p => exact ⟨_, sim_write pr c c' p h⟩
  | release p => exact ⟨_, sim_release pr c c' p h⟩
  | relStat p => exact ⟨_, sim_relStat pr c c' p hc h⟩
  | relRm p => exact ⟨_, sim_relRm pr c c' p hc h⟩
  | timerStat p => exact ⟨_, sim_timerStat pr c c' p h⟩
  | timerUtimes p => exact ⟨_, sim_timerUtimes pr c c' p h⟩

omit [DecidableEq P] in
/-- The model's initial state is the system's, abstracted. -/
theorem init_abs (pr : Params P) :
    (AuthLockAll.relationalTransitionSystem P RoleT PCT TPCT BreachT).init (thOf pr) (abs (init : CState P)) := by
  simp only [AuthLockAll.relationalTransitionSystem, AuthLockAll.Init]
  rw [AuthLockAll.initializer.ext.tr]
  simp only [substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet,
    fieldRepresentationSetSimpPost, readFrom]
  simp only [setIn]
  simp [abs, init, thOf]

/-- The system refines the model: with LeanPi's production client, no Pi refresher and
`MaxPause + MaxGap ≤ 8`, every reachable state of the system is coupled and abstracts to a reachable state
of `AuthLockAll`. -/
theorem refines (pr : Params P) (hv : pr.variant = .real) (hall : ∀ p, p ∈ pr.procs)
    (hmax : pr.MaxPause + pr.MaxGap ≤ 8) (hpi : ∀ p, pr.role p ≠ .RRefresher) {c : CState P} (hr : Reachable pr c) :
    Coupled pr c ∧
      (AuthLockAll.relationalTransitionSystem P RoleT PCT TPCT BreachT).reachable (thOf pr) (abs c) := by
  induction hr with
  | init =>
    refine ⟨coupled_init pr, .init _ ?_ (init_abs pr)⟩
    simp only [AuthLockAll.relationalTransitionSystem, AuthLockAll.Assumptions, AuthLockAll.stall_bound,
      AuthLockAll.no_pi_refresher, thOf, readFrom, role_RRefresher]
    exact ⟨hmax, hpi⟩
  | step l _ hs ih =>
    obtain ⟨hc, hreach⟩ := ih
    obtain ⟨al, htr⟩ := sim_step pr hv hall _ _ l hc hs
    exact ⟨coupled_step pr _ _ l hc hs, .step _ _ hreach ⟨al, htr⟩⟩

/-! ## The result -/

/-- Row K10. With LeanPi's production client, any number of LeanPi refreshers, starting Pis and Pi
writers but no Pi refresher, any number of operations, each hold late by at most `MaxPause` ticks
and each process late by at most `MaxGap` ticks between a stat and its clock read,
`MaxPause + MaxGap ≤ 8`, from a lock path with no lock: LeanPi commits only while the lock is its
own, removes only its own lock, and never commits after its lock was removed in an earlier tick; no
process judges a lock stale or reaches a stale removal, so no stale takeover happens; no modelled
token version is spent twice, no commit lowers a stored version, and every commit keeps the other
provider's entry. -/
theorem safe (pr : Params P) (hv : pr.variant = .real) (hall : ∀ p, p ∈ pr.procs)
    (hmax : pr.MaxPause + pr.MaxGap ≤ 8) (hpi : ∀ p, pr.role p ≠ .RRefresher) {c : CState P} (hr : Reachable pr c) :
    (∀ p, pr.role p = .RLean →
      c.bad p .CommitOwned = false ∧ c.bad p .ReleaseOwn = false ∧
        c.bad p .TakeoverObserved = false ∧ c.bad p .StaleCommit = false) ∧
    (∀ p, c.bad p .RefreshReuse = false ∧ c.bad p .Monotone = false ∧ c.bad p .Sibling = false) ∧
    (∀ p, c.obsStale p = false ∧ c.pc p ≠ .RmStale) := by
  have hreach := (refines pr hv hall hmax hpi hr).2
  have hinv := AuthLockAll.reachable_invariants P RoleT PCT TPCT BreachT (thOf pr) (abs c) hreach
  simp only [AuthLockAll.Clauses, AuthLockAll.Invariants, AuthLockAll.lean_commit_owned,
    AuthLockAll.lean_release_own, AuthLockAll.lean_takeover_observed, AuthLockAll.lean_fresh_commit,
    AuthLockAll.no_refresh_reuse, AuthLockAll.monotone, AuthLockAll.sibling, AuthLockAll.isLean,
    AuthLockAll.dead_paths, AuthLockAll.not_stale, readFrom, getFrom, id, dsimpFieldRepresentationGet] at hinv
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, -, -, -, hd, -, -, hs, -⟩ := hinv
  simp only [abs, thOf, role_RLean, breach_CommitOwned, breach_ReleaseOwn, breach_TakeoverObserved,
    breach_StaleCommit, breach_RefreshReuse, breach_Monotone, breach_Sibling, pc_RmStale] at h1 h2 h3 h4 h5 h6 h7 hd hs
  exact ⟨fun p hl => ⟨by simpa using h1 p hl, by simpa using h2 p hl, by simpa using h3 p hl,
    by simpa using h4 p hl⟩, fun p => ⟨by simpa using h5 p, by simpa using h6 p, by simpa using h7 p⟩,
    fun p => ⟨by simpa using hs p, (hd p).2.1⟩⟩

omit [DecidableEq P] [Inhabited P] in
/-- With `LockVariant.real`, LeanPi's client steps are `lockStep .real .auth`, production's. -/
theorem ak_production (pr : Params P) (hv : pr.variant = .real) : ak pr = lockStep .real .auth := by
  funext k e
  simp [ak, LockModel.authStep, hv]

/-- `safe` for production's client: `lockStep .real .auth`. -/
theorem safe_production (pr : Params P) (hv : pr.variant = .real) (hall : ∀ p, p ∈ pr.procs)
    (hmax : pr.MaxPause + pr.MaxGap ≤ 8) (hpi : ∀ p, pr.role p ≠ .RRefresher) {c : CState P} (hr : Reachable pr c) :
    ak pr = lockStep .real .auth ∧
    (∀ p, pr.role p = .RLean →
      c.bad p .CommitOwned = false ∧ c.bad p .ReleaseOwn = false ∧
        c.bad p .TakeoverObserved = false ∧ c.bad p .StaleCommit = false) ∧
    (∀ p, c.bad p .RefreshReuse = false ∧ c.bad p .Monotone = false ∧ c.bad p .Sibling = false) ∧
    (∀ p, c.obsStale p = false ∧ c.pc p ≠ .RmStale) :=
  ⟨ak_production pr hv, safe pr hv hall hmax hpi hr⟩

-- ledger: K10 verdict
/-- info: 'AuthLockKernel.safe_production' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AuthLockKernel.safe_production

/-! ## K10 replays

Processes 0 and 1 run LeanPi, 2 a Pi writer and 3 a starting Pi (`mix .RLean .RWriter`). -/

/-- LeanPi process `p` takes the lock, renews, refreshes, commits and releases. -/
def leanRefresh (p : Fin 4) : List (Label (Fin 4)) :=
  [.start p, .mkdir p, .record p, .startClock p, .verify0 p, .sample p, .read p, .send p, .poll p,
    .sample p, .respond p, .stage p, .preVerify p, .sample p, .rename p, .relStat p, .relRm p]

/-- The Pi writer takes the lock, writes provider B and releases. -/
def piWrites : List (Label (Fin 4)) :=
  [.start 2, .mkdir 2, .probe 2, .check1 2, .read 2, .check2 2, .write 2, .release 2]

/-- No breach of any kind, for any process. -/
def clean (c : CState (Fin 4)) : Bool :=
  [0, 1, 2, 3].all fun p => [.CommitOwned, .StaleCommit, .ReleaseOwn, .TakeoverObserved,
    .RefreshReuse, .Monotone, .Sibling].all fun b => !c.bad p b

-- Canary: two LeanPi refreshers spend consecutive token versions, the Pi writer writes provider B
-- between them, and every commit lands with no breach.
-- ledger: K10 canary
#guard (run (mix .RLean .RWriter 8) init (leanRefresh 0 ++ piWrites ++ leanRefresh 1)).any fun c =>
  clean c && c.committed 0 && c.committed 1 && c.committed 2 && c.spent 0 && c.spent 1 &&
    !c.spent 2 && c.stA == 2 && c.stB == 1

-- Canary for the cached probe: the Pi writer takes the lock twice. Right after its second probe
-- it has recorded the lock's mtime without rewriting it (`lockProbe` stays false), and both
-- writes land with no breach.
-- ledger: K10 canary
#guard (run (mix .RLean .RWriter 8) init (piWrites ++ piWrites.take 3)).any (fun c =>
    c.cached 2 && !c.lockProbe && c.recMatch 2) &&
  (run (mix .RLean .RWriter 8) init (piWrites ++ piWrites)).any fun c =>
    clean c && c.cached 2 && c.stB == 2

/-- The starting Pi stats LeanPi 0's lock and is late before it reads the clock. LeanPi 0
refreshes and releases; 11 ticks pass; LeanPi 1 takes a new lock and stages its refresh. The
starting Pi judges the mtime it saw stale and removes LeanPi 1's lock; LeanPi 1 renames. -/
def gapRemoves : List (Label (Fin 4)) :=
  [.start 0, .mkdir 0, .start 3, .mkdir 3, .stat1 3] ++ (leanRefresh 0).drop 2 ++
    List.replicate 11 .tick ++ (leanRefresh 1).take 14 ++ [.clock1 3, .rmStale 3, .rename 1]

/-- The run's settings with `MaxGap` ticks allowed between a stat and its clock read. -/
def mixGap (maxGap : Nat) : Params (Fin 4) := { mix .RLean .RWriter 0 with MaxGap := maxGap }

-- The window between a stat and its clock read: with 11 ticks in it, the starting Pi removes a
-- lock taken after its stat and LeanPi commits without its lock, though no hold is ever late.
-- Production's bound (`MaxPause + MaxGap ≤ 8`) does not allow that window.
-- ledger: K10 canary
#guard (run (mixGap 11) init gapRemoves).any (fun c => c.bad 1 .CommitOwned && c.late 1 == 0) &&
  (run (mixGap 8) init gapRemoves).isNone

/-- LeanPi 0 sends its request and polls every tick for 11 s; the starting Pi finds the lock stale,
takes it over and releases it; LeanPi 0's response spends token version 0, its renew before
`rename` finds the lock gone, and it releases without committing; LeanPi 1 then refreshes from
version 0 again. -/
def untouched : List (Label (Fin 4)) :=
  [.start 0, .mkdir 0, .record 0, .startClock 0, .verify0 0, .sample 0, .read 0, .send 0] ++
    (List.replicate 11 [.poll 0, .sample 0, .tick]).flatten ++
    [.start 3, .mkdir 3, .stat1 3, .clock1 3, .rmStale 3, .mkdir 3, .probe 3, .read 3, .release 3,
      .respond 0, .stage 0, .preVerify 0, .relStat 0] ++
    [.start 1, .mkdir 1, .record 1, .startClock 1, .verify0 1, .sample 1, .read 1, .send 1, .poll 1,
      .sample 1, .respond 1]

-- Mutant: a client that never touches its lock lets the starting Pi take it over; the token LeanPi
-- spent is never stored, and the next refresh spends it again. Production cannot run this schedule.
-- ledger: K10 mutant
#guard (run (mix .RLean .RWriter 0 { noTouch := true }) init untouched).any
    (fun c => c.bad 1 .RefreshReuse && !c.committed 0) &&
  (run (mix .RLean .RWriter 0) init untouched).isNone

end AuthLockKernel
