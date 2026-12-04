import Specs.Models.ConfigLockAll
import Specs.Models.LockModel
import Proofs.Code.LockTheorems

/-!
# The settings.json and trust.json lock with LeanPi's kernel, for any number of processes

Row K9 of `FV-LEDGER.md`. The system here has any finite number of LeanPi and Pi writers; each
LeanPi process holds its own `LeanPi.Lock.LockClient` and takes every lock decision from
`LockModel.configStep`, that is `LeanPi.Lock.lockStep` with `LockConfig.config` and the run's
attempt limit, and each Pi process counts its own attempts. Its other steps are those of the
abstract model `ConfigLockAll` (`src/lean/Specs/Models/ConfigLockAll.lean`), one action each, so a stat, the
clock read that judges its result, and the `rmdir` that follows stay separate steps.

- `step` is the system as a function: a state and a step give the next state, or `none` when the
  step is not enabled. The `#guard` replays below run it.
- `refines`: with `LockVariant.real`, the abstraction `abs` maps the initial state to the
  model's, and every step to a step of the model or to no step at all. Breach flags map to
  themselves, so a breach here is a breach there.
- `safe`: with `MaxPause + MaxGap ≤ 10`, every reachable state has no lock judged stale, no
  LeanPi commit or removal without its own lock, no lost entry when the file is present at the start,
  the file is a trust file or Pi locks first, and keeps every distrust decision in a trust file.
  `safe_production` states it for the attempt limit of `LockConfig.config`.
-/

namespace ConfigLockKernel

open LeanPi.Lock
open ConfigLockAll (PC_IndT)
open scoped ConfigLockAll

/-- The program counters, as the model's enumeration. -/
abbrev PCT := PC_IndT

/-- A run's settings. -/
structure Params (P : Type) where
  /-- Every process. -/
  procs : List P
  /-- The processes that run LeanPi; the others run Pi. -/
  lean : P → Bool
  trustFile : Bool
  startExists : Bool
  piLockFirst : Bool
  MaxPause : Nat
  /-- How many ticks a process may be late between a stat and its clock read. -/
  MaxGap : Nat
  /-- Each process's `mkdir` attempts (production: ten). -/
  attempts : Nat
  /-- LeanPi's lock client: `LockVariant.real` in production. -/
  variant : LockVariant

/-- The system's state: the model's fields, each LeanPi process's lock client, and each Pi
process's attempts. -/
structure CState (P : Type) where
  pc : P → PCT
  lk : P → LockClient
  piTries : P → Nat
  lockOn : Bool
  lockAge : Nat
  owns : P → Bool
  holder : P
  obs : P → Bool
  recMatch : P → Bool
  seenOn : P → Bool
  seenAge : P → Nat
  gap : P → Nat
  fileExists : Bool
  initKept : Bool
  fileHas : P → Bool
  snapCur : P → P → Bool
  snapInit : P → Bool
  read : P → Bool
  committed : P → Bool
  late : P → Nat
  dataLost : Bool
  leanNotOwned : Bool
  leanReleasedOther : Bool
  staleSeen : Bool
  tookOver : Bool

/-- A step of one process, or of the clock. -/
inductive Label (P : Type) where
  | tick
  | start (p : P)
  | checkFile (p : P)
  | computeAbsent (p : P)
  | mkdir (p : P)
  | stat1 (p : P)
  | clock1 (p : P)
  | stat2 (p : P)
  | rmStale (p : P)
  | probeWrite (p : P)
  | probeStat (p : P)
  | record (p : P)
  | read (p : P)
  | write (p : P)
  | release (p : P)
  | relStat (p : P)
  | relRm (p : P)

variable {P : Type} [DecidableEq P]

/-- `f` with `p`'s value replaced. -/
def upd {α : Type} (f : P → α) (p : P) (x : α) : P → α := fun q => if p = q then x else f q

/-- LeanPi's lock client step, with the run's attempt limit and variant. -/
def kstep (pr : Params P) (k : LockClient) (e : LockEvent) : LockClient × LockEffect :=
  LockModel.configStep pr.attempts pr.variant k e

/-- LeanPi's shell answers a wait at once (a 20 ms sleep, no model time). -/
def afterWait (pr : Params P) (r : LockClient × LockEffect) : LockClient × LockEffect :=
  if r.2 = .wait then kstep pr r.1 (.waited false) else r

/-- `p` is in a hold: from its successful `mkdir` through the end of its release. -/
def holding (pr : Params P) (c : CState P) (p : P) : Prop :=
  (pr.lean p = true ∧ (c.pc p = .Record ∨ c.pc p = .Read ∨ c.pc p = .Write ∨ c.pc p = .RelStat ∨
    c.pc p = .RelRm)) ∨
  (¬ pr.lean p = true ∧ (c.pc p = .Probe ∨ c.pc p = .ProbeStat ∨ c.pc p = .Read ∨
    c.pc p = .Write ∨ c.pc p = .Release))

instance (pr : Params P) (c : CState P) (p : P) : Decidable (holding pr c p) := by
  unfold holding; infer_instance

/-- The initial state. -/
def init [Inhabited P] (pr : Params P) : CState P where
  pc _ := .Idle
  lk _ := LockClient.init
  piTries _ := 0
  lockOn := false
  lockAge := 0
  owns _ := false
  holder := default
  obs _ := false
  recMatch _ := false
  seenOn _ := false
  seenAge _ := 0
  gap _ := 0
  fileExists := pr.startExists
  initKept := true
  fileHas _ := true
  snapCur _ _ := true
  snapInit _ := true
  read _ := false
  committed _ := false
  late _ := 0
  dataLost := false
  leanNotOwned := false
  leanReleasedOther := false
  staleSeen := false
  tookOver := false

/-- `p` creates the lock directory. -/
def createLock (c : CState P) (p : P) : CState P :=
  { c with lockOn := true, lockAge := 0, owns := fun q => decide (q = p), holder := p,
           obs := fun _ => false, recMatch := fun _ => false, late := upd c.late p 0 }

/-- The lock directory is removed. -/
def removeLock (c : CState P) : CState P :=
  { c with lockOn := false, lockAge := 0, owns := fun _ => false, obs := fun _ => false,
           recMatch := fun _ => false }

/-- `p` writes its snapshot plus its own entry, in place. -/
def commit (pr : Params P) (c : CState P) (p : P) : CState P :=
  { c with
    dataLost := if (∃ q ∈ pr.procs, q ≠ p ∧ c.fileHas q = true ∧ ¬ c.snapCur p q = true) ∨
        (c.initKept = true ∧ ¬ c.snapInit p = true) then true else c.dataLost
    leanNotOwned := if pr.lean p = true ∧ ¬ c.owns p = true then true else c.leanNotOwned
    fileExists := true
    initKept := c.snapInit p
    fileHas := fun q => decide (q = p) || c.snapCur p q
    snapCur := fun a b => c.snapCur a b && (decide (a = p) || decide (b ≠ p))
    committed := upd c.committed p true }

/-- Pi's retry after a busy lock: count the attempt, give up at the limit. -/
def piRetry (pr : Params P) (c : CState P) (p : P) : CState P :=
  { c with piTries := upd c.piTries p (c.piTries p + 1),
           pc := upd c.pc p (if c.piTries p + 1 ≥ pr.attempts then .Idle else .Want) }

/-- The next state after a step, or `none` when the step is not enabled. -/
def step (pr : Params P) (c : CState P) : Label P → Option (CState P)
  | .tick =>
    if (∀ p ∈ pr.procs, holding pr c p → c.late p < pr.MaxPause) ∧
        (∀ p ∈ pr.procs, c.pc p = .Clock1 ∧ c.seenOn p = true → c.gap p < pr.MaxGap) then
      some { c with lockAge := if c.lockOn then c.lockAge + 1 else 0,
                    late := fun q => if holding pr c q then c.late q + 1 else c.late q,
                    gap := fun q => if c.pc q = .Clock1 ∧ c.seenOn q = true then c.gap q + 1 else c.gap q,
                    seenAge := fun q => if c.pc q = .Clock1 then c.seenAge q + 1 else c.seenAge q }
    else none
  | .start p =>
    if c.pc p = .Idle then
      if pr.lean p then
        let r := kstep pr LockClient.init .begin
        some { c with read := upd c.read p false, lk := upd c.lk p r.1,
                      pc := upd c.pc p (if r.2 = .mkdir then .Want else .Idle) }
      else
        some { c with read := upd c.read p false, piTries := upd c.piTries p 0,
                      pc := upd c.pc p .Check }
    else none
  | .checkFile p =>
    if c.pc p = .Check then
      let pc' : PCT := if pr.trustFile ∨ pr.piLockFirst ∨ c.fileExists then .Want else .Compute
      some { c with pc := upd c.pc p pc' }
    else none
  | .computeAbsent p =>
    if c.pc p = .Compute then
      some { c with snapCur := fun a q => if p = a then decide ¬c.committed q = true else c.snapCur a q,
                    snapInit := upd c.snapInit p (decide ¬pr.startExists = true), read := upd c.read p true,
                    pc := upd c.pc p .Want }
    else none
  | .mkdir p =>
    if c.pc p = .Want ∨ c.pc p = .Mkdir0 then
      if pr.lean p then
        let r := kstep pr (c.lk p) (.mkdirResult (!c.lockOn))
        let c1 := if c.lockOn then c else createLock c p
        some { c1 with lk := upd c.lk p r.1,
                       pc := upd c.pc p (if r.2 = .record then .Record else .Stat1) }
      else if c.lockOn then
        if c.pc p = .Mkdir0 then some (piRetry pr c p)
        else some { c with pc := upd c.pc p .Stat1 }
      else
        some { createLock c p with pc := upd c.pc p .Probe }
    else none
  | .stat1 p =>
    if c.pc p = .Stat1 then
      some { c with obs := if c.lockOn then upd c.obs p true else c.obs,
                    seenOn := upd c.seenOn p c.lockOn, seenAge := upd c.seenAge p c.lockAge,
                    gap := upd c.gap p 0, pc := upd c.pc p .Clock1 }
    else none
  | .clock1 p =>
    if c.pc p = .Clock1 then
      let c1 := { c with staleSeen := if c.seenOn p ∧ c.seenAge p > 10 then true else c.staleSeen }
      if pr.lean p then
        let r2 := afterWait pr (kstep pr (c.lk p) (.statResult (c.seenOn p) (c.seenAge p * 1000)))
        let pc' : PCT := if r2.2 = .stat2 then .Stat2 else if r2.2 = .gaveUp then .Idle else .Want
        some { c1 with lk := upd c.lk p r2.1, pc := upd c.pc p pc' }
      else if c.seenOn p then
        if c.seenAge p > 10 then some { c1 with pc := upd c.pc p .RmStale }
        else some (piRetry pr c1 p)
      else some { c1 with pc := upd c.pc p .Mkdir0 }
    else none
  | .stat2 p =>
    if c.pc p = .Stat2 ∧ pr.lean p then
      let r2 := afterWait pr (kstep pr (c.lk p) (.stat2Result (c.lockOn && c.obs p)))
      let pc' : PCT := if r2.2 = .removeStale then .RmStale else if r2.2 = .gaveUp then .Idle else .Want
      some { c with lk := upd c.lk p r2.1, pc := upd c.pc p pc' }
    else none
  | .rmStale p =>
    if c.pc p = .RmStale then
      let c1 := if c.lockOn then { removeLock c with tookOver := true } else c
      if pr.lean p then
        let r := kstep pr (c.lk p) .removed
        some { c1 with lk := upd c.lk p r.1, pc := upd c.pc p (if r.2 = .mkdir then .Want else .Idle) }
      else some { c1 with pc := upd c.pc p .Mkdir0 }
    else none
  | .probeWrite p =>
    if c.pc p = .Probe then
      if c.lockOn then
        some { c with lockAge := 0, obs := fun _ => false, recMatch := fun _ => false,
                      pc := upd c.pc p .ProbeStat }
      else some { c with pc := upd c.pc p .Idle }
    else none
  | .probeStat p =>
    if c.pc p = .ProbeStat then
      some { c with pc := upd c.pc p (if c.lockOn then (if c.read p then .Write else .Read) else .Idle) }
    else none
  | .record p =>
    if c.pc p = .Record ∧ pr.lean p then
      let r := kstep pr (c.lk p) .recorded
      some { c with recMatch := upd c.recMatch p c.lockOn, lk := upd c.lk p r.1,
                    pc := upd c.pc p (if r.2 = .runAction then .Read else .RelStat) }
    else none
  | .read p =>
    if c.pc p = .Read then
      some { c with snapCur := fun a q => if p = a then c.fileHas q else c.snapCur a q,
                    snapInit := upd c.snapInit p c.initKept, read := upd c.read p true,
                    pc := upd c.pc p .Write }
    else none
  | .write p =>
    if c.pc p = .Write then
      if pr.lean p then
        let gate := kstep pr (c.lk p) .commitRequested
        let c1 := if gate.2 = .commit then commit pr c p else c
        let r := kstep pr gate.1 .finish
        some { c1 with lk := upd c.lk p r.1,
                       pc := upd c.pc p (if r.2 = .releaseStat then .RelStat else .Write) }
      else some { commit pr c p with pc := upd c.pc p .Release }
    else none
  | .release p =>
    if c.pc p = .Release then
      let c1 := if c.lockOn then removeLock c else c
      some { c1 with pc := upd c.pc p .Idle }
    else none
  | .relStat p =>
    if c.pc p = .RelStat ∧ pr.lean p then
      let r := kstep pr (c.lk p) (.releaseResult (c.lockOn && c.recMatch p))
      some { c with lk := upd c.lk p r.1,
                    pc := upd c.pc p (if r.2 = .releaseRemove then .RelRm else .Idle) }
    else none
  | .relRm p =>
    if c.pc p = .RelRm ∧ pr.lean p then
      let other : Bool := if ¬ c.owns p = true then true else c.leanReleasedOther
      let c1 := if c.lockOn then { removeLock c with leanReleasedOther := other } else c
      let r := kstep pr (c.lk p) .releaseRemoved
      some { c1 with lk := upd c.lk p r.1, pc := upd c.pc p (if r.2 = .done then .Idle else .RelRm) }
    else none

/-- The states some steps reach from the initial state. -/
inductive Reachable [Inhabited P] (pr : Params P) : CState P → Prop
  | init : Reachable pr (init pr)
  | step {c c' : CState P} (l : Label P) : Reachable pr c → step pr c l = some c' → Reachable pr c'

end ConfigLockKernel

namespace ConfigLockKernel

open LeanPi.Lock
open ConfigLockAll (PC_IndT)
open scoped ConfigLockAll

variable {P : Type} [DecidableEq P]

/-! ## The abstraction -/

@[simp] theorem pc_Idle : (ConfigLockAll.PC_EnumClass.Idle : PCT) = PC_IndT.Idle := rfl
@[simp] theorem pc_Check : (ConfigLockAll.PC_EnumClass.Check : PCT) = PC_IndT.Check := rfl
@[simp] theorem pc_Compute : (ConfigLockAll.PC_EnumClass.Compute : PCT) = PC_IndT.Compute := rfl
@[simp] theorem pc_Want : (ConfigLockAll.PC_EnumClass.Want : PCT) = PC_IndT.Want := rfl
@[simp] theorem pc_Stat1 : (ConfigLockAll.PC_EnumClass.Stat1 : PCT) = PC_IndT.Stat1 := rfl
@[simp] theorem pc_Clock1 : (ConfigLockAll.PC_EnumClass.Clock1 : PCT) = PC_IndT.Clock1 := rfl
@[simp] theorem pc_Stat2 : (ConfigLockAll.PC_EnumClass.Stat2 : PCT) = PC_IndT.Stat2 := rfl
@[simp] theorem pc_RmStale : (ConfigLockAll.PC_EnumClass.RmStale : PCT) = PC_IndT.RmStale := rfl
@[simp] theorem pc_Mkdir0 : (ConfigLockAll.PC_EnumClass.Mkdir0 : PCT) = PC_IndT.Mkdir0 := rfl
@[simp] theorem pc_Probe : (ConfigLockAll.PC_EnumClass.Probe : PCT) = PC_IndT.Probe := rfl
@[simp] theorem pc_ProbeStat : (ConfigLockAll.PC_EnumClass.ProbeStat : PCT) = PC_IndT.ProbeStat := rfl
@[simp] theorem pc_Record : (ConfigLockAll.PC_EnumClass.Record : PCT) = PC_IndT.Record := rfl
@[simp] theorem pc_Read : (ConfigLockAll.PC_EnumClass.Read : PCT) = PC_IndT.Read := rfl
@[simp] theorem pc_Write : (ConfigLockAll.PC_EnumClass.Write : PCT) = PC_IndT.Write := rfl
@[simp] theorem pc_Release : (ConfigLockAll.PC_EnumClass.Release : PCT) = PC_IndT.Release := rfl
@[simp] theorem pc_RelStat : (ConfigLockAll.PC_EnumClass.RelStat : PCT) = PC_IndT.RelStat := rfl
@[simp] theorem pc_RelRm : (ConfigLockAll.PC_EnumClass.RelRm : PCT) = PC_IndT.RelRm := rfl

/-- The model's theory for a run. -/
def thOf (pr : Params P) : ConfigLockAll.Theory P PCT :=
  { lean := pr.lean, trustFile := pr.trustFile, startExists := pr.startExists,
    piLockFirst := pr.piLockFirst, MaxPause := pr.MaxPause, MaxGap := pr.MaxGap }

/-- The model's state: the system's state without the lock clients and Pi's attempt counts. -/
def abs (c : CState P) : ConfigLockAll.State (ConfigLockAll.FieldAbstractType P PCT) :=
  { pc := c.pc, lockOn := c.lockOn, lockAge := c.lockAge, owns := c.owns, holder := c.holder,
    obs := c.obs, recMatch := c.recMatch, seenOn := c.seenOn, seenAge := c.seenAge, gap := c.gap,
    fileExists := c.fileExists, initKept := c.initKept,
    fileHas := c.fileHas, snapCur := c.snapCur, snapInit := c.snapInit, read := c.read,
    committed := c.committed, late := c.late, dataLost := c.dataLost,
    leanNotOwned := c.leanNotOwned, leanReleasedOther := c.leanReleasedOther,
    staleSeen := c.staleSeen, tookOver := c.tookOver }

/-! ## LeanPi's lock client and its program counter -/

/-- The kernel phase that LeanPi's client is in at each program counter of a LeanPi process. -/
def phaseOf : PCT → Option LockPhase
  | .Want => some .mkdir
  | .Stat1 => some .stat
  | .Clock1 => some .stat
  | .Stat2 => some .stat2
  | .RmStale => some .removeStale
  | .Record => some .record
  | .Read => some .action
  | .Write => some .action
  | .RelStat => some .releaseStat
  | .RelRm => some .releaseRemove
  | _ => none

/-- No LeanPi process is at a step of Pi's program, and each one's client is in the phase its
program counter needs. -/
def Coupled (pr : Params P) (c : CState P) : Prop :=
  ∀ p, pr.lean p = true →
    (c.pc p ≠ .Check ∧ c.pc p ≠ .Compute ∧ c.pc p ≠ .Mkdir0 ∧ c.pc p ≠ .Probe ∧
      c.pc p ≠ .ProbeStat ∧ c.pc p ≠ .Release) ∧
    ∀ ph, phaseOf (c.pc p) = some ph → (c.lk p).phase = ph

/-- A step that sets `p`'s program counter to `x` and its client to `k`, and changes no other
process's program counter or client, keeps the clients coupled if `p`'s new pair is. -/
theorem coupled_upd (pr : Params P) (c c' : CState P) (p : P) (x : PCT) (k : LockClient)
    (hc : Coupled pr c) (hpc : c'.pc = upd c.pc p x) (hlk : c'.lk = upd c.lk p k)
    (hp : pr.lean p = true →
      (x ≠ .Check ∧ x ≠ .Compute ∧ x ≠ .Mkdir0 ∧ x ≠ .Probe ∧ x ≠ .ProbeStat ∧ x ≠ .Release) ∧
        ∀ ph, phaseOf x = some ph → k.phase = ph) : Coupled pr c' := by
  intro q hq
  by_cases hqp : p = q
  · subst hqp
    simp only [hpc, hlk, upd, ite_true]
    exact hp hq
  · simp only [hpc, hlk, upd, hqp, ite_false]
    exact hc q hq

/-- A step that changes only Pi's state, and `p`'s program counter to `x`, keeps the clients
coupled when `p` runs Pi. -/
theorem coupled_pi_pc (pr : Params P) (c c' : CState P) (p : P) (x : PCT) (hc : Coupled pr c)
    (hp : pr.lean p = false) (hpc : c'.pc = upd c.pc p x) (hlk : c'.lk = c.lk) : Coupled pr c' := by
  intro q hq
  have hqp : p ≠ q := by rintro rfl; simp_all
  have := hc q hq
  simp only [hpc, hlk, upd, hqp, ite_false]
  exact this

/-- The configuration `kstep` runs the kernel with. -/
abbrev ccfg (pr : Params P) : LockConfig := { LockConfig.config with maxAttempts := some pr.attempts }

omit [DecidableEq P] in
theorem kstep_phase (pr : Params P) (k : LockClient) (e : LockEvent) :
    (kstep pr k e).1.phase = (stepView pr.variant (ccfg pr) k.view e).1.1 :=
  step_phase _ _ k e

omit [DecidableEq P] in
theorem kstep_effect (pr : Params P) (k : LockClient) (e : LockEvent) :
    (kstep pr k e).2 = (stepView pr.variant (ccfg pr) k.view e).2 :=
  step_effect _ _ k e

/-- The model's transition relation, at the system's theory. -/
abbrev Tr [Inhabited P] (pr : Params P) := (ConfigLockAll.relationalTransitionSystem P PCT).tr (thOf pr)

/-! ## What the kernel does at each LeanPi step

With `LockVariant.real`, read off `stepView`. -/

section Kernel

omit [DecidableEq P]

variable (pr : Params P)

theorem k_start : (kstep pr LockClient.init .begin).2 = .mkdir ∧
    (kstep pr LockClient.init .begin).1.phase = .mkdir := by
  simp [kstep_phase, kstep_effect, stepView, init_view]

theorem k_mkdir (hv : pr.variant.ignoreHeldLock = false) (k : LockClient) (hk : k.phase = .mkdir) (b : Bool) :
    (kstep pr k (.mkdirResult b)).2 = (if b then .record else .stat) ∧
      (kstep pr k (.mkdirResult b)).1.phase = (if b then .record else .stat) := by
  simp only [kstep_phase, kstep_effect, LockClient.view, hk, stepView, hv]
  cases b <;> simp

/-- One kernel step, as equations on the new phase and the effect. -/
theorem kstep_eq (k : LockClient) (e : LockEvent) :
    (kstep pr k e).1.phase = (stepView pr.variant (ccfg pr) k.view e).1.1 ∧
      (kstep pr k e).2 = (stepView pr.variant (ccfg pr) k.view e).2 :=
  ⟨kstep_phase pr k e, kstep_effect pr k e⟩

/-- A wait the kernel asked for, answered at once: back to `mkdir`. -/
theorem k_waited (k : LockClient) (hk : k.phase = .wait) :
    (kstep pr k (.waited false)).2 = .mkdir ∧ (kstep pr k (.waited false)).1.phase = .mkdir := by
  simp [kstep_phase, kstep_effect, LockClient.view, hk, stepView]

theorem k_stat (k : LockClient) (hk : k.phase = .stat) (on : Bool) (age : Nat) :
    let r1 := kstep pr k (.statResult on (age * 1000))
    let r2 := afterWait pr r1
    (on = true ∧ age > 10 ∧ r2.2 = .stat2 ∧ r2.1.phase = .stat2) ∨
      (¬ (on = true ∧ age > 10) ∧
        ((r2.2 = .gaveUp ∧ r2.1.phase = .failed) ∨ (r2.2 = .mkdir ∧ r2.1.phase = .mkdir))) := by
  intro r1 r2
  obtain ⟨h2, h1⟩ := kstep_eq pr k (.statResult on (age * 1000))
  simp only [LockClient.view, hk, stepView, LockConfig.config, retryView] at h1 h2
  split at h1
  · rename_i hc
    simp only [hc, ite_true] at h2
    simp only [Bool.and_eq_true] at hc
    have hage : age * 1000 > 10000 := by simpa using hc.2
    left
    refine ⟨hc.1, by omega, ?_, ?_⟩ <;> simp [r2, r1, afterWait, h1, h2]
  · rename_i hc
    simp only [hc, ite_false, Bool.false_eq_true] at h2
    have hs : ¬ (on = true ∧ age > 10) := by
      intro ⟨h3, h4⟩; apply hc; simp [h3]; omega
    right
    refine ⟨hs, ?_⟩
    split at h1
    · rename_i hl
      simp only [hl, ite_true] at h2
      left
      simp [r2, r1, afterWait, h1, h2]
    · rename_i hl
      simp only [hl, ite_false, Bool.false_eq_true] at h1 h2
      right
      have := k_waited pr (kstep pr k (.statResult on (age * 1000))).1 h2
      simp [r2, r1, afterWait, h1, this]

theorem k_stat2 (k : LockClient) (hk : k.phase = .stat2) (same : Bool) :
    let r1 := kstep pr k (.stat2Result same)
    let r2 := afterWait pr r1
    (same = true ∧ r2.2 = .removeStale ∧ r2.1.phase = .removeStale) ∨
      (same = false ∧
        ((r2.2 = .gaveUp ∧ r2.1.phase = .failed) ∨ (r2.2 = .mkdir ∧ r2.1.phase = .mkdir))) := by
  intro r1 r2
  obtain ⟨h2, h1⟩ := kstep_eq pr k (.stat2Result same)
  simp only [LockClient.view, hk, stepView, retryView] at h1 h2
  cases same
  · simp only [Bool.false_eq_true, ite_false] at h1 h2
    right
    refine ⟨rfl, ?_⟩
    split at h1
    · rename_i hl
      simp only [hl, ite_true] at h2
      left
      simp [r2, r1, afterWait, h1, h2]
    · rename_i hl
      simp only [hl, ite_false] at h1 h2
      right
      have := k_waited pr (kstep pr k (.stat2Result false)).1 h2
      simp [r2, r1, afterWait, h1, this]
  · simp only [ite_true] at h1 h2
    left
    refine ⟨rfl, ?_, ?_⟩ <;> simp [r2, r1, afterWait, h1, h2]

theorem k_removed (k : LockClient) (hk : k.phase = .removeStale) :
    ((kstep pr k .removed).2 = .gaveUp ∧ (kstep pr k .removed).1.phase = .failed) ∨
      ((kstep pr k .removed).2 = .mkdir ∧ (kstep pr k .removed).1.phase = .mkdir) := by
  simp only [kstep_phase, kstep_effect, LockClient.view, hk, stepView,
    retryView]
  by_cases hl : pr.attempts ≤ k.attempts + 1 <;> simp [hl]

theorem k_recorded (k : LockClient) (hk : k.phase = .record) :
    (kstep pr k .recorded).2 = .runAction ∧ (kstep pr k .recorded).1.phase = .action := by
  simp [kstep_phase, kstep_effect, LockClient.view, hk, stepView, LockConfig.config]

theorem k_write (k : LockClient) (hk : k.phase = .action) :
    (kstep pr k .commitRequested).2 = .commit ∧
      (kstep pr (kstep pr k .commitRequested).1 .finish).2 = .releaseStat ∧
      (kstep pr (kstep pr k .commitRequested).1 .finish).1.phase = .releaseStat := by
  have h1 := kstep_effect pr k .commitRequested
  have h2 := kstep_phase pr k .commitRequested
  simp only [LockClient.view, hk, stepView, LockConfig.config] at h1 h2
  simp only [Bool.false_and, Bool.false_eq_true, ite_false] at h1 h2
  have h3 := kstep_effect pr (kstep pr k .commitRequested).1 .finish
  have h4 := kstep_phase pr (kstep pr k .commitRequested).1 .finish
  simp only [LockClient.view, h2, stepView] at h3 h4
  exact ⟨h1, by simpa [LockPhase.held] using h3, by simpa [LockPhase.held] using h4⟩

theorem k_release (k : LockClient) (hk : k.phase = .releaseStat) (b : Bool) :
    (kstep pr k (.releaseResult b)).2 = (if b then .releaseRemove else .done) ∧
      (kstep pr k (.releaseResult b)).1.phase = (if b then .releaseRemove else .done) := by
  simp only [kstep_phase, kstep_effect, LockClient.view, hk, stepView]
  cases b <;> simp

theorem k_releaseRemoved (k : LockClient) (hk : k.phase = .releaseRemove) :
    (kstep pr k .releaseRemoved).2 = .done ∧ (kstep pr k .releaseRemoved).1.phase = .done := by
  simp [kstep_phase, kstep_effect, LockClient.view, hk, stepView]

end Kernel

/-- Prove an `if` of propositions from both branches, whatever the condition's form. -/
theorem ite_intro {c : Prop} {_ : Decidable c} {a b : Prop} (ha : c → a) (hb : ¬ c → b) : ite c a b := by
  by_cases h : c
  · simpa [h] using ha h
  · simpa [h] using hb h

open Veil

variable [Inhabited P]

theorem sim_read (pr : Params P) (c c' : CState P) (p : P) (hc : Coupled pr c)
    (h : step pr c (.read p) = some c') :
    Coupled pr c' ∧ Tr pr (abs c) (.Read p) (abs c') := by
  simp only [step] at h
  split at h
  · cases h
    rename_i hpc
    constructor
    · intro q hq
      obtain ⟨hn, hph⟩ := hc q hq
      by_cases hqp : p = q
      · subst hqp
        simp only [upd, ite_true]
        refine ⟨by decide, fun ph hph' => ?_⟩
        simp only [phaseOf] at hph'
        have := hph .action (by simp [hpc, phaseOf])
        simp_all
      · simp only [upd, hqp, ite_false]
        exact ⟨hn, hph⟩
    · (simp only [Tr, ConfigLockAll.relationalTransitionSystem, ConfigLockAll.Next, ConfigLockAll.NextAct, ConfigLockAll.Read.ext.derived_eq, ConfigLockAll.Read.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
      simp only [abs, pc_Read, pc_Write, hpc, true_and]
      rfl
  · cases h

theorem sim_checkFile (pr : Params P) (c c' : CState P) (p : P) (hc : Coupled pr c)
    (h : step pr c (.checkFile p) = some c') :
    Coupled pr c' ∧ Tr pr (abs c) (.CheckFile p) (abs c') := by
  simp only [step] at h
  split at h
  · cases h
    rename_i hpc
    have hp : pr.lean p = false := by
      cases hl : pr.lean p
      · rfl
      · exact absurd hpc (hc p hl).1.1
    constructor
    · exact coupled_pi_pc pr c _ p _ hc hp rfl rfl
    · (simp only [Tr, ConfigLockAll.relationalTransitionSystem, ConfigLockAll.Next, ConfigLockAll.NextAct, ConfigLockAll.CheckFile.ext.derived_eq, ConfigLockAll.CheckFile.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
      simp only [abs, thOf, pc_Check, pc_Want, pc_Compute, hpc, true_and]
      split <;> rfl
  · cases h

omit [DecidableEq P] [Inhabited P] in
/-- A Pi process: no LeanPi process is at a Pi-only program counter. -/
theorem pi_of_pc (pr : Params P) (c : CState P) (p : P) (hc : Coupled pr c) (x : PCT)
    (hx : x = .Check ∨ x = .Compute ∨ x = .Mkdir0 ∨ x = .Probe ∨ x = .ProbeStat ∨ x = .Release)
    (hpc : c.pc p = x) : pr.lean p = false := by
  cases hl : pr.lean p
  · rfl
  · obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, -⟩ := hc p hl
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

theorem sim_computeAbsent (pr : Params P) (c c' : CState P) (p : P) (hc : Coupled pr c)
    (h : step pr c (.computeAbsent p) = some c') :
    Coupled pr c' ∧ Tr pr (abs c) (.ComputeAbsent p) (abs c') := by
  simp only [step] at h
  split at h
  · cases h
    rename_i hpc
    have hp := pi_of_pc pr c p hc _ (by simp) hpc
    refine ⟨coupled_pi_pc pr c _ p _ hc hp rfl rfl, ?_⟩
    (simp only [Tr, ConfigLockAll.relationalTransitionSystem, ConfigLockAll.Next, ConfigLockAll.NextAct, ConfigLockAll.ComputeAbsent.ext.derived_eq, ConfigLockAll.ComputeAbsent.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    simp only [abs, thOf, pc_Compute, pc_Want, hpc, true_and]
    rfl
  · cases h

theorem sim_probeWrite (pr : Params P) (c c' : CState P) (p : P) (hc : Coupled pr c)
    (h : step pr c (.probeWrite p) = some c') :
    Coupled pr c' ∧ Tr pr (abs c) (.ProbeWrite p) (abs c') := by
  simp only [step] at h
  split at h
  · rename_i hpc
    have hp := pi_of_pc pr c p hc _ (by simp) hpc
    split at h <;> rename_i hon <;> cases h <;> refine ⟨coupled_pi_pc pr c _ p _ hc hp rfl rfl, ?_⟩ <;>
      (simp only [Tr, ConfigLockAll.relationalTransitionSystem, ConfigLockAll.Next, ConfigLockAll.NextAct, ConfigLockAll.ProbeWrite.ext.derived_eq, ConfigLockAll.ProbeWrite.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id]) <;>
      simp [abs, pc_Probe, pc_ProbeStat, pc_Idle, hpc, hon, upd]
  · cases h

theorem sim_tick (pr : Params P) (hall : ∀ p, p ∈ pr.procs) (c c' : CState P) (hc : Coupled pr c)
    (h : step pr c .tick = some c') :
    Coupled pr c' ∧ Tr pr (abs c) .Tick (abs c') := by
  simp only [step] at h
  split at h
  · cases h
    rename_i hg
    refine ⟨hc, ?_⟩
    (simp only [Tr, ConfigLockAll.relationalTransitionSystem, ConfigLockAll.Next, ConfigLockAll.NextAct, ConfigLockAll.Tick.ext.derived_eq, ConfigLockAll.Tick.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    simp only [abs, thOf, ConfigLockAll.holding, readFrom, getFrom, id, dsimpFieldRepresentationGet,
      pc_Record, pc_Read, pc_Write, pc_RelStat, pc_RelRm, pc_Probe, pc_ProbeStat, pc_Release, pc_Clock1]
    refine ⟨fun q hq => hg.1 q (hall q) (by simpa [holding] using hq), fun q hq hs => hg.2 q (hall q) ⟨hq, hs⟩, ?_⟩
    simp only [holding]
    congr 1
  · cases h

theorem sim_stat1 (pr : Params P) (c c' : CState P) (p : P)
    (hc : Coupled pr c) (h : step pr c (.stat1 p) = some c') :
    Coupled pr c' ∧ Tr pr (abs c) (.Stat1 p) (abs c') := by
  simp only [step] at h
  split at h
  · rename_i hpc
    cases h
    refine ⟨?_, ?_⟩
    · apply coupled_upd pr c _ p _ (c.lk p) hc rfl (by funext q; by_cases hq : p = q <;> simp [upd, hq])
      intro hl
      refine ⟨by decide, fun ph hph => ?_⟩
      have := (hc p hl).2 .stat (by simp [hpc, phaseOf])
      simp only [phaseOf, Option.some.injEq] at hph
      rw [← hph]; exact this
    · (simp only [Tr, ConfigLockAll.relationalTransitionSystem, ConfigLockAll.Next, ConfigLockAll.NextAct, ConfigLockAll.Stat1.ext.derived_eq, ConfigLockAll.Stat1.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
      simp only [abs, pc_Stat1, pc_Clock1, hpc, true_and]
      by_cases hon : c.lockOn = true <;> simp [hon, upd]
  · cases h

theorem sim_clock1 (pr : Params P) (c c' : CState P) (p : P)
    (hc : Coupled pr c) (h : step pr c (.clock1 p) = some c') :
    Coupled pr c' ∧ ∃ quit, Tr pr (abs c) (.Clock1 p quit) (abs c') := by
  simp only [step] at h
  split at h
  · rename_i hpc
    by_cases hl : pr.lean p = true
    · have hk : (c.lk p).phase = .stat := (hc p hl).2 .stat (by simp [hpc, phaseOf])
      simp only [hl, ite_true] at h
      have K := k_stat pr (c.lk p) hk (c.seenOn p) (c.seenAge p)
      simp only at K
      generalize afterWait pr (kstep pr (c.lk p) (.statResult (c.seenOn p) (c.seenAge p * 1000))) = r2 at K h
      cases h
      refine ⟨?_, decide (r2.2 = .gaveUp), ?_⟩
      · apply coupled_upd pr c _ p _ r2.1 hc rfl rfl
        intro _
        rcases K with ⟨-, -, he, hph⟩ | ⟨-, ⟨he, hph⟩ | ⟨he, hph⟩⟩ <;> simp [he, hph, phaseOf]
      · (simp only [Tr, ConfigLockAll.relationalTransitionSystem, ConfigLockAll.Next, ConfigLockAll.NextAct, ConfigLockAll.Clock1.ext.derived_eq, ConfigLockAll.Clock1.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
        simp only [abs, thOf, pc_Clock1, pc_Stat2, pc_Idle, pc_Want, pc_RmStale, pc_Mkdir0, hpc, hl,
          true_and, ite_true]
        rcases K with ⟨hon, hage, he, -⟩ | ⟨hs, ⟨he, -⟩ | ⟨he, -⟩⟩
        · simp [hon, hage, he, upd]
        · by_cases hon : c.seenOn p = true
          · have hage : ¬ c.seenAge p > 10 := fun h => hs ⟨hon, h⟩
            simp [hon, hage, he, upd]
          · simp [hon, he, upd]
        · by_cases hon : c.seenOn p = true
          · have hage : ¬ c.seenAge p > 10 := fun h => hs ⟨hon, h⟩
            simp [hon, hage, he, upd]
          · simp [hon, he, upd]
    · have hp : pr.lean p = false := by simpa using hl
      simp only [hp, Bool.false_eq_true, ite_false] at h
      refine ⟨?_, decide (c.piTries p + 1 ≥ pr.attempts), ?_⟩
      · by_cases hon : c.seenOn p = true <;> by_cases hage : c.seenAge p > 10 <;>
          simp only [hon, hage, ite_true, ite_false, Bool.false_eq_true] at h <;> cases h <;>
          exact coupled_pi_pc pr c _ p _ hc hp rfl rfl
      · (simp only [Tr, ConfigLockAll.relationalTransitionSystem, ConfigLockAll.Next, ConfigLockAll.NextAct, ConfigLockAll.Clock1.ext.derived_eq, ConfigLockAll.Clock1.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
        by_cases hon : c.seenOn p = true <;> by_cases hage : c.seenAge p > 10 <;>
          simp only [hon, hage, ite_true, ite_false, Bool.false_eq_true] at h <;> cases h <;>
          simp [abs, thOf, pc_Clock1, pc_RmStale, pc_Idle, pc_Want, pc_Mkdir0, hpc, hp, hon, hage, upd,
            piRetry]
  · cases h

theorem sim_probeStat (pr : Params P) (c c' : CState P) (p : P) (hc : Coupled pr c)
    (h : step pr c (.probeStat p) = some c') :
    Coupled pr c' ∧ Tr pr (abs c) (.ProbeStat p) (abs c') := by
  simp only [step] at h
  split at h
  · rename_i hpc
    have hp := pi_of_pc pr c p hc _ (by simp) hpc
    cases h
    refine ⟨coupled_pi_pc pr c _ p _ hc hp rfl rfl, ?_⟩
    (simp only [Tr, ConfigLockAll.relationalTransitionSystem, ConfigLockAll.Next, ConfigLockAll.NextAct, ConfigLockAll.ProbeStat.ext.derived_eq, ConfigLockAll.ProbeStat.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    by_cases hon : c.lockOn = true <;> by_cases hr : c.read p = true <;>
      simp [abs, pc_ProbeStat, pc_Idle, pc_Read, pc_Write, hpc, hon, hr, upd]
  · cases h

theorem sim_release (pr : Params P) (c c' : CState P) (p : P) (hc : Coupled pr c)
    (h : step pr c (.release p) = some c') :
    Coupled pr c' ∧ Tr pr (abs c) (.Release p) (abs c') := by
  simp only [step] at h
  split at h
  · rename_i hpc
    have hp := pi_of_pc pr c p hc _ (by simp) hpc
    by_cases hon : c.lockOn = true <;> simp only [hon, ite_true, ite_false, Bool.false_eq_true] at h <;>
      cases h <;> refine ⟨coupled_pi_pc pr c _ p _ hc hp rfl rfl, ?_⟩ <;>
      (simp only [Tr, ConfigLockAll.relationalTransitionSystem, ConfigLockAll.Next, ConfigLockAll.NextAct, ConfigLockAll.Release.ext.derived_eq, ConfigLockAll.Release.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id]) <;>
      simp [abs, pc_Release, pc_Idle, hpc, hon, upd, removeLock]
  · cases h

theorem sim_start (pr : Params P) (c c' : CState P) (p : P)
    (hc : Coupled pr c) (h : step pr c (.start p) = some c') :
    Coupled pr c' ∧ Tr pr (abs c) (.Start p) (abs c') := by
  simp only [step] at h
  split at h
  · rename_i hpc
    obtain ⟨he, hph⟩ := k_start pr
    by_cases hl : pr.lean p = true
    · simp only [hl, ite_true, he] at h
      cases h
      refine ⟨coupled_upd pr c _ p _ _ hc rfl rfl (fun _ => ⟨by decide, by simp [phaseOf, hph]⟩), ?_⟩
      (simp only [Tr, ConfigLockAll.relationalTransitionSystem, ConfigLockAll.Next, ConfigLockAll.NextAct, ConfigLockAll.Start.ext.derived_eq, ConfigLockAll.Start.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
      simp [abs, thOf, pc_Idle, pc_Want, hpc, hl, upd]
    · have hp : pr.lean p = false := by simpa using hl
      simp only [hp, Bool.false_eq_true, ite_false] at h
      cases h
      refine ⟨coupled_pi_pc pr c _ p _ hc hp rfl rfl, ?_⟩
      (simp only [Tr, ConfigLockAll.relationalTransitionSystem, ConfigLockAll.Next, ConfigLockAll.NextAct, ConfigLockAll.Start.ext.derived_eq, ConfigLockAll.Start.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
      simp [abs, thOf, pc_Idle, pc_Check, hpc, hp, upd]
  · cases h

theorem sim_mkdir (pr : Params P) (hv : pr.variant.ignoreHeldLock = false) (c c' : CState P) (p : P)
    (hc : Coupled pr c) (h : step pr c (.mkdir p) = some c') :
    Coupled pr c' ∧ ∃ quit, Tr pr (abs c) (.Mkdir p quit) (abs c') := by
  simp only [step] at h
  split at h
  · rename_i hpc
    by_cases hl : pr.lean p = true
    · have hw : c.pc p = .Want := by
        rcases hpc with hpc | hpc
        · exact hpc
        · exact absurd hpc (hc p hl).1.2.2.1
      have hk : (c.lk p).phase = .mkdir := (hc p hl).2 .mkdir (by simp [hw, phaseOf])
      obtain ⟨he, hph⟩ := k_mkdir pr hv (c.lk p) hk (!c.lockOn)
      simp only [hl, ite_true] at h
      refine ⟨?_, false, ?_⟩ <;>
      by_cases hon : c.lockOn = true <;>
        simp only [hon, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at he hph h <;>
        simp only [he, reduceCtorEq, ite_true, ite_false] at h <;> cases h
      · exact coupled_upd pr c _ p _ _ hc rfl rfl (fun _ => ⟨by decide, by simp [phaseOf, hph]⟩)
      · exact coupled_upd pr c _ p _ _ hc rfl rfl (fun _ => ⟨by decide, by simp [phaseOf, hph]⟩)
      · (simp only [Tr, ConfigLockAll.relationalTransitionSystem, ConfigLockAll.Next, ConfigLockAll.NextAct, ConfigLockAll.Mkdir.ext.derived_eq, ConfigLockAll.Mkdir.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
        simp [abs, thOf, pc_Want, pc_Mkdir0, pc_Stat1, hw, hl, hon, upd]
      · (simp only [Tr, ConfigLockAll.relationalTransitionSystem, ConfigLockAll.Next, ConfigLockAll.NextAct, ConfigLockAll.Mkdir.ext.derived_eq, ConfigLockAll.Mkdir.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
        simp [abs, thOf, pc_Want, pc_Mkdir0, pc_Record, hw, hl, hon, upd, createLock]
    · have hp : pr.lean p = false := by simpa using hl
      simp only [hp, Bool.false_eq_true, ite_false] at h
      refine ⟨?_, decide (c.piTries p + 1 ≥ pr.attempts), ?_⟩
      · by_cases hon : c.lockOn = true <;> by_cases hm : c.pc p = .Mkdir0 <;>
          simp only [hon, hm, ite_true, ite_false, Bool.false_eq_true] at h <;> cases h <;>
          exact coupled_pi_pc pr c _ p _ hc hp rfl rfl
      · (simp only [Tr, ConfigLockAll.relationalTransitionSystem, ConfigLockAll.Next, ConfigLockAll.NextAct, ConfigLockAll.Mkdir.ext.derived_eq, ConfigLockAll.Mkdir.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
        by_cases hon : c.lockOn = true <;> by_cases hm : c.pc p = .Mkdir0 <;>
          simp only [hon, hm, ite_true, ite_false, Bool.false_eq_true] at h <;> cases h <;>
          rcases hpc with hpc | hpc <;> simp_all [abs, thOf, pc_Want, pc_Mkdir0, pc_Stat1, pc_Idle, pc_Probe, upd,
            piRetry, createLock]
  · cases h

theorem sim_stat2 (pr : Params P) (c c' : CState P) (p : P)
    (hc : Coupled pr c) (h : step pr c (.stat2 p) = some c') :
    Coupled pr c' ∧ ∃ quit, Tr pr (abs c) (.Stat2 p quit) (abs c') := by
  simp only [step] at h
  split at h
  · rename_i hg
    obtain ⟨hpc, hl⟩ := hg
    have hk : (c.lk p).phase = .stat2 := (hc p hl).2 .stat2 (by simp [hpc, phaseOf])
    have K := k_stat2 pr (c.lk p) hk (c.lockOn && c.obs p)
    simp only at K
    generalize afterWait pr (kstep pr (c.lk p) (.stat2Result (c.lockOn && c.obs p))) = r2 at K h
    cases h
    refine ⟨?_, decide (r2.2 = .gaveUp), ?_⟩
    · apply coupled_upd pr c _ p _ r2.1 hc rfl rfl
      intro _
      rcases K with ⟨-, he, hph⟩ | ⟨-, ⟨he, hph⟩ | ⟨he, hph⟩⟩ <;> simp [he, hph, phaseOf]
    · (simp only [Tr, ConfigLockAll.relationalTransitionSystem, ConfigLockAll.Next, ConfigLockAll.NextAct, ConfigLockAll.Stat2.ext.derived_eq, ConfigLockAll.Stat2.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
      rcases K with ⟨hs, he, -⟩ | ⟨hs, ⟨he, -⟩ | ⟨he, -⟩⟩ <;>
        simp only [Bool.and_eq_true, Bool.and_eq_false_iff] at hs <;>
        (try rcases hs with hs | hs) <;>
        simp_all [abs, pc_Stat2, pc_RmStale, pc_Idle, pc_Want, upd]
  · cases h

theorem sim_rmStale (pr : Params P) (c c' : CState P) (p : P)
    (hc : Coupled pr c) (h : step pr c (.rmStale p) = some c') :
    Coupled pr c' ∧ ∃ quit, Tr pr (abs c) (.RmStale p quit) (abs c') := by
  simp only [step] at h
  split at h
  · rename_i hpc
    by_cases hl : pr.lean p = true
    · have hk : (c.lk p).phase = .removeStale := (hc p hl).2 .removeStale (by simp [hpc, phaseOf])
      have K := k_removed pr (c.lk p) hk
      simp only [hl, ite_true] at h
      generalize kstep pr (c.lk p) .removed = r at K h
      refine ⟨?_, decide (r.2 = .gaveUp), ?_⟩
      · by_cases hon : c.lockOn = true <;> simp only [hon, ite_true, ite_false, Bool.false_eq_true] at h <;>
          cases h <;>
          exact coupled_upd pr c _ p _ r.1 hc rfl rfl
            (fun _ => by rcases K with ⟨he, hph⟩ | ⟨he, hph⟩ <;> simp [he, hph, phaseOf])
      · (simp only [Tr, ConfigLockAll.relationalTransitionSystem, ConfigLockAll.Next, ConfigLockAll.NextAct, ConfigLockAll.RmStale.ext.derived_eq, ConfigLockAll.RmStale.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
        by_cases hon : c.lockOn = true <;> simp only [hon, ite_true, ite_false, Bool.false_eq_true] at h <;>
          cases h <;> rcases K with ⟨he, -⟩ | ⟨he, -⟩ <;>
          simp [abs, thOf, pc_RmStale, pc_Idle, pc_Want, hpc, hl, hon, he, upd, removeLock]
    · have hp : pr.lean p = false := by simpa using hl
      simp only [hp, Bool.false_eq_true, ite_false] at h
      refine ⟨?_, false, ?_⟩
      · by_cases hon : c.lockOn = true <;> simp only [hon, ite_true, ite_false, Bool.false_eq_true] at h <;>
          cases h <;> exact coupled_pi_pc pr c _ p _ hc hp rfl rfl
      · (simp only [Tr, ConfigLockAll.relationalTransitionSystem, ConfigLockAll.Next, ConfigLockAll.NextAct, ConfigLockAll.RmStale.ext.derived_eq, ConfigLockAll.RmStale.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
        by_cases hon : c.lockOn = true <;> simp only [hon, ite_true, ite_false, Bool.false_eq_true] at h <;>
          cases h <;> simp [abs, thOf, pc_RmStale, pc_Mkdir0, hpc, hp, hon, upd, removeLock]
  · cases h

theorem sim_record (pr : Params P) (c c' : CState P) (p : P)
    (hc : Coupled pr c) (h : step pr c (.record p) = some c') :
    Coupled pr c' ∧ Tr pr (abs c) (.Record p) (abs c') := by
  simp only [step] at h
  split at h
  · rename_i hg
    obtain ⟨hpc, hl⟩ := hg
    have hk : (c.lk p).phase = .record := (hc p hl).2 .record (by simp [hpc, phaseOf])
    obtain ⟨he, hph⟩ := k_recorded pr (c.lk p) hk
    simp only [he, ite_true] at h
    cases h
    refine ⟨coupled_upd pr c _ p _ _ hc rfl rfl (fun _ => ⟨by decide, by simp [phaseOf, hph]⟩), ?_⟩
    (simp only [Tr, ConfigLockAll.relationalTransitionSystem, ConfigLockAll.Next, ConfigLockAll.NextAct, ConfigLockAll.Record.ext.derived_eq, ConfigLockAll.Record.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
    simp [abs, pc_Record, pc_Read, hpc, upd]
  · cases h

theorem sim_write (pr : Params P) (hall : ∀ p, p ∈ pr.procs)
    (c c' : CState P) (p : P) (hc : Coupled pr c) (h : step pr c (.write p) = some c') :
    Coupled pr c' ∧ Tr pr (abs c) (.Write p) (abs c') := by
  simp only [step] at h
  split at h
  · rename_i hpc
    by_cases hl : pr.lean p = true
    · have hk : (c.lk p).phase = .action := (hc p hl).2 .action (by simp [hpc, phaseOf])
      obtain ⟨hg, he, hph⟩ := k_write pr (c.lk p) hk
      simp only [hl, ite_true, hg, he] at h
      cases h
      refine ⟨coupled_upd pr c _ p _ _ hc rfl rfl
        (fun _ => ⟨by decide, by simp [phaseOf, hph]⟩), ?_⟩
      (simp only [Tr, ConfigLockAll.relationalTransitionSystem, ConfigLockAll.Next, ConfigLockAll.NextAct, ConfigLockAll.Write.ext.derived_eq, ConfigLockAll.Write.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
      simp only [abs, thOf, pc_Write, pc_RelStat, hpc, hl, true_and, ite_true]
      clear hc hk hg he hph
      simp only [commit, hall, true_and, hl]
      apply ite_intro <;> intro h1 <;> apply ite_intro <;> intro h2 <;> simp_all [upd] <;>
        (repeat' (first | apply And.intro | intro)) <;> (first | (exfalso; grind) | congr)
    · have hp : pr.lean p = false := by simpa using hl
      simp only [hp, Bool.false_eq_true, ite_false] at h
      cases h
      refine ⟨coupled_pi_pc pr c _ p _ hc hp rfl rfl, ?_⟩
      (simp only [Tr, ConfigLockAll.relationalTransitionSystem, ConfigLockAll.Next, ConfigLockAll.NextAct, ConfigLockAll.Write.ext.derived_eq, ConfigLockAll.Write.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
      simp only [abs, thOf, pc_Write, pc_Release, hpc, hp, true_and]
      clear hc
      simp only [commit, hall, true_and, hp]
      apply ite_intro <;> intro h1 <;> simp_all [upd] <;>
        (repeat' (first | apply And.intro | intro)) <;> (first | (exfalso; grind) | congr)
  · cases h

theorem sim_relStat (pr : Params P) (c c' : CState P) (p : P)
    (hc : Coupled pr c) (h : step pr c (.relStat p) = some c') :
    Coupled pr c' ∧ Tr pr (abs c) (.RelStat p) (abs c') := by
  simp only [step] at h
  split at h
  · rename_i hg
    obtain ⟨hpc, hl⟩ := hg
    have hk : (c.lk p).phase = .releaseStat := (hc p hl).2 .releaseStat (by simp [hpc, phaseOf])
    obtain ⟨he, hph⟩ := k_release pr (c.lk p) hk (c.lockOn && c.recMatch p)
    generalize kstep pr (c.lk p) (.releaseResult (c.lockOn && c.recMatch p)) = r at he hph h
    cases h
    by_cases hb : c.lockOn = true ∧ c.recMatch p = true
    · have hb' : (c.lockOn && c.recMatch p) = true := by simp [hb]
      simp only [hb', ite_true] at he hph
      refine ⟨coupled_upd pr c _ p _ _ hc rfl rfl (fun _ => ⟨by simp [he], by simp [he, hph, phaseOf]⟩), ?_⟩
      (simp only [Tr, ConfigLockAll.relationalTransitionSystem, ConfigLockAll.Next, ConfigLockAll.NextAct, ConfigLockAll.RelStat.ext.derived_eq, ConfigLockAll.RelStat.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
      simp [abs, pc_RelStat, pc_RelRm, hpc, hb, he, upd]
    · have hb' : (c.lockOn && c.recMatch p) = false := by
        cases h1 : c.lockOn <;> cases h2 : c.recMatch p <;> simp_all
      simp only [hb', Bool.false_eq_true, ite_false] at he hph
      refine ⟨coupled_upd pr c _ p _ _ hc rfl rfl (fun _ => ⟨by simp [he], by simp [he, phaseOf]⟩), ?_⟩
      (simp only [Tr, ConfigLockAll.relationalTransitionSystem, ConfigLockAll.Next, ConfigLockAll.NextAct, ConfigLockAll.RelStat.ext.derived_eq, ConfigLockAll.RelStat.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id])
      simp only [abs, pc_RelStat, pc_Idle, hpc, true_and]
      apply ite_intro <;> intro h1
      · exact absurd h1 hb
      · simp [he, upd]
  · cases h

theorem sim_relRm (pr : Params P) (c c' : CState P) (p : P)
    (hc : Coupled pr c) (h : step pr c (.relRm p) = some c') :
    Coupled pr c' ∧ Tr pr (abs c) (.RelRm p) (abs c') := by
  simp only [step] at h
  split at h
  · rename_i hg
    obtain ⟨hpc, hl⟩ := hg
    have hk : (c.lk p).phase = .releaseRemove := (hc p hl).2 .releaseRemove (by simp [hpc, phaseOf])
    obtain ⟨he, hph⟩ := k_releaseRemoved pr (c.lk p) hk
    simp only [he, ite_true] at h
    by_cases hon : c.lockOn = true <;> simp only [hon, ite_true, ite_false, Bool.false_eq_true] at h <;>
      cases h <;> refine ⟨coupled_upd pr c _ p _ _ hc rfl rfl
        (fun _ => ⟨by decide, by simp [phaseOf]⟩), ?_⟩ <;>
      (simp only [Tr, ConfigLockAll.relationalTransitionSystem, ConfigLockAll.Next, ConfigLockAll.NextAct, ConfigLockAll.RelRm.ext.derived_eq, ConfigLockAll.RelRm.ext.tr, substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet, fieldRepresentationSetSimpPost, getFrom, setIn, id]) <;>
      by_cases ho : c.owns p = true <;>
      simp [abs, pc_RelRm, pc_Idle, hpc, hon, ho, upd, removeLock]
  · cases h

/-! ## Refinement -/

/-- Every step of the system is a step of the model. -/
theorem sim_step (pr : Params P) (hv : pr.variant.ignoreHeldLock = false) (hall : ∀ p, p ∈ pr.procs)
    (c c' : CState P) (l : Label P) (hc : Coupled pr c) (h : step pr c l = some c') :
    Coupled pr c' ∧ ∃ al, Tr pr (abs c) al (abs c') := by
  cases l with
  | tick => exact (sim_tick pr hall c c' hc h).imp_right fun h => ⟨_, h⟩
  | start p => exact (sim_start pr c c' p hc h).imp_right fun h => ⟨_, h⟩
  | checkFile p => exact (sim_checkFile pr c c' p hc h).imp_right fun h => ⟨_, h⟩
  | computeAbsent p => exact (sim_computeAbsent pr c c' p hc h).imp_right fun h => ⟨_, h⟩
  | mkdir p => exact (sim_mkdir pr hv c c' p hc h).imp_right fun ⟨_, h⟩ => ⟨_, h⟩
  | stat1 p => exact (sim_stat1 pr c c' p hc h).imp_right fun h => ⟨_, h⟩
  | clock1 p => exact (sim_clock1 pr c c' p hc h).imp_right fun ⟨_, h⟩ => ⟨_, h⟩
  | stat2 p => exact (sim_stat2 pr c c' p hc h).imp_right fun ⟨_, h⟩ => ⟨_, h⟩
  | rmStale p => exact (sim_rmStale pr c c' p hc h).imp_right fun ⟨_, h⟩ => ⟨_, h⟩
  | probeWrite p => exact (sim_probeWrite pr c c' p hc h).imp_right fun h => ⟨_, h⟩
  | probeStat p => exact (sim_probeStat pr c c' p hc h).imp_right fun h => ⟨_, h⟩
  | record p => exact (sim_record pr c c' p hc h).imp_right fun h => ⟨_, h⟩
  | read p => exact (sim_read pr c c' p hc h).imp_right fun h => ⟨_, h⟩
  | write p => exact (sim_write pr hall c c' p hc h).imp_right fun h => ⟨_, h⟩
  | release p => exact (sim_release pr c c' p hc h).imp_right fun h => ⟨_, h⟩
  | relStat p => exact (sim_relStat pr c c' p hc h).imp_right fun h => ⟨_, h⟩
  | relRm p => exact (sim_relRm pr c c' p hc h).imp_right fun h => ⟨_, h⟩

omit [DecidableEq P] in
theorem coupled_init (pr : Params P) : Coupled pr (init pr) := by
  intro p _
  simp [init, phaseOf]

omit [DecidableEq P] in
/-- The model's initial state is the system's, abstracted. -/
theorem init_abs (pr : Params P) :
    (ConfigLockAll.relationalTransitionSystem P PCT).init (thOf pr) (abs (init pr)) := by
  simp only [ConfigLockAll.relationalTransitionSystem, ConfigLockAll.Init]
  rw [ConfigLockAll.initializer.ext.tr]
  simp only [substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet,
    fieldRepresentationSetSimpPost, readFrom]
  simp only [setIn]
  simp [abs, init, thOf, pc_Idle]

/-- The system refines the model: with a LeanPi lock client that stats a held lock (production
does; only the `ignoreHeldLock` switch matters here), every reachable state of the system is
coupled, and abstracts to a reachable state of `ConfigLockAll`. -/
theorem refines (pr : Params P) (hv : pr.variant.ignoreHeldLock = false) (hall : ∀ p, p ∈ pr.procs)
    (hmax : pr.MaxPause + pr.MaxGap ≤ 10) {c : CState P} (hr : Reachable pr c) :
    Coupled pr c ∧ (ConfigLockAll.relationalTransitionSystem P PCT).reachable (thOf pr) (abs c) := by
  induction hr with
  | init =>
    refine ⟨coupled_init pr, .init _ ?_ (init_abs pr)⟩
    simpa [ConfigLockAll.relationalTransitionSystem, ConfigLockAll.Assumptions,
      ConfigLockAll.stall_bound, thOf, readFrom] using hmax
  | step l _ hs ih =>
    obtain ⟨hc, hreach⟩ := ih
    obtain ⟨hc', al, htr⟩ := sim_step pr hv hall _ _ l hc hs
    exact ⟨hc', .step _ _ hreach ⟨al, htr⟩⟩

/-! ## The result -/

/-- Row K9. With a LeanPi lock client that stats a held lock, any attempt limit and any number of
processes, each hold late by at most `MaxPause` ticks and each process by at most `MaxGap` ticks
between a stat that finds a lock and its clock read, `MaxPause + MaxGap ≤ 10`: no clock read judges a lock stale,
LeanPi commits and removes only its own lock, no commit drops another writer's latest entry when
the file is present at the start, the file is a trust file or Pi locks first, and a trust file
keeps its starting entries and every LeanPi decision. -/
theorem safe (pr : Params P) (hv : pr.variant.ignoreHeldLock = false) (hall : ∀ p, p ∈ pr.procs)
    (hmax : pr.MaxPause + pr.MaxGap ≤ 10) {c : CState P} (hr : Reachable pr c) :
    c.staleSeen = false ∧ c.leanNotOwned = false ∧ c.leanReleasedOther = false ∧
      ((pr.startExists = true ∨ pr.trustFile = true ∨ pr.piLockFirst = true) → c.dataLost = false) ∧
      (pr.trustFile = true →
        c.initKept = true ∧ ∀ p, pr.lean p = true → c.committed p = true → c.fileHas p = true) := by
  have hreach := (refines pr hv hall hmax hr).2
  have hinv := ConfigLockAll.reachable_invariants P PCT (thOf pr) (abs c) hreach
  simp only [ConfigLockAll.Clauses, ConfigLockAll.Invariants, ConfigLockAll.held_not_stale,
    ConfigLockAll.lean_commit_owned, ConfigLockAll.lean_release_own, ConfigLockAll.data_kept,
    ConfigLockAll.distrust_kept, ConfigLockAll.lockedReads, readFrom, getFrom, id,
    dsimpFieldRepresentationGet] at hinv
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hinv
  simp only [abs, thOf] at h1 h2 h3 h4 h5
  refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, fun hl => by simpa using h4 hl,
    fun ht => ⟨(h5 default ht).1, fun p hl hcm => (h5 p ht).2 ⟨hl, hcm⟩⟩⟩

omit [DecidableEq P] [Inhabited P] in
/-- With `pr.attempts = 10`, LeanPi's client steps are `lockStep .real .config`, production's. -/
theorem kstep_production (pr : Params P) (hv : pr.variant = .real) (ha : pr.attempts = 10) :
    kstep pr = lockStep .real .config := by
  funext k e
  simp [kstep, LockModel.configStep, hv, ha, LockConfig.config]

/-- `safe` for production's client: `lockStep .real .config`, ten attempts. -/
theorem safe_production (pr : Params P) (hv : pr.variant = .real) (ha : pr.attempts = 10)
    (hall : ∀ p, p ∈ pr.procs) (hmax : pr.MaxPause + pr.MaxGap ≤ 10) {c : CState P} (hr : Reachable pr c) :
    kstep pr = lockStep .real .config ∧
    c.staleSeen = false ∧ c.leanNotOwned = false ∧ c.leanReleasedOther = false ∧
      ((pr.startExists = true ∨ pr.trustFile = true ∨ pr.piLockFirst = true) → c.dataLost = false) ∧
      (pr.trustFile = true →
        c.initKept = true ∧ ∀ p, pr.lean p = true → c.committed p = true → c.fileHas p = true) :=
  ⟨kstep_production pr hv ha, safe pr (by simp [hv, LockVariant.real]) hall hmax hr⟩

-- ledger: K9 verdict
/-- info: 'ConfigLockKernel.safe_production' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ConfigLockKernel.safe_production

/-! ## Replays

Fixed schedules run through `step`, the system the theorems are about. -/

/-- Run `labels` in order from `c`; `none` if a step is not enabled. -/
def run (pr : Params P) (c : CState P) : List (Label P) → Option (CState P)
  | [] => some c
  | l :: ls => (step pr c l).bind fun c' => run pr c' ls

/-- Settings, file present at the start: processes 0 and 1 run LeanPi, 2 runs Pi. -/
def three (maxPause : Nat) (v : LockVariant := .real) : Params (Fin 3) :=
  { procs := [0, 1, 2], lean := fun p => p != 2, trustFile := false, startExists := true,
    piLockFirst := false, MaxPause := maxPause, MaxGap := 0, attempts := 10, variant := v }

/-- A LeanPi write from start to release. -/
def leanWrite (p : Fin 3) : List (Label (Fin 3)) :=
  [.mkdir p, .record p, .read p, .write p, .relStat p, .relRm p]

/-- A Pi settings write from its `mkdir` to its release. -/
def piWrite (p : Fin 3) : List (Label (Fin 3)) :=
  [.mkdir p, .probeWrite p, .probeStat p, .read p, .write p, .release p]

/-- All three write in turn; LeanPi 1 finds the lock held by LeanPi 0 first and retries, and a
tick passes while LeanPi 0 holds it. -/
def allCommit : List (Label (Fin 3)) :=
  [.start 0, .start 1, .start 2, .checkFile 2, .mkdir 0, .mkdir 1, .stat1 1, .clock1 1, .record 0, .tick] ++
    [.read 0, .write 0, .relStat 0, .relRm 0] ++ leanWrite 1 ++ piWrite 2

/-- No breach flag is set. -/
def clean (c : CState (Fin 3)) : Bool :=
  !c.staleSeen && !c.leanNotOwned && !c.leanReleasedOther && !c.dataLost && !c.tookOver

-- Canary: two LeanPi processes and a Pi process all commit, with no breach, in the run with one
-- tick of stall allowed.
-- ledger: K9 canary
#guard (run (three 1) (init (three 1)) allCommit).any fun c =>
  c.committed 0 && c.committed 1 && c.committed 2 && clean c && c.late 0 == 1

/-- LeanPi 0 takes the lock and reads; 11 ticks pass; Pi 2 finds the lock stale, removes it,
writes and releases; LeanPi 0 writes. -/
def takeover : List (Label (Fin 3)) :=
  [.start 0, .mkdir 0, .record 0, .read 0] ++ List.replicate 11 .tick ++
    [.start 2, .checkFile 2, .mkdir 2, .stat1 2, .clock1 2, .rmStale 2] ++ piWrite 2 ++ [.write 0]

-- The 11-tick boundary: with each hold late by at most 10 ticks the eleventh tick is not
-- enabled; at 11 a stat sees the held lock stale, the lock is taken over, and LeanPi commits
-- without its lock and drops Pi's entry.
-- ledger: K9 canary
#guard (run (three 10) (init (three 10))
      ([.start 0, .mkdir 0, .record 0, .read 0] ++ List.replicate 10 .tick)).isSome &&
  (run (three 10) (init (three 10))
      ([.start 0, .mkdir 0, .record 0, .read 0] ++ List.replicate 11 .tick)).isNone &&
  (run (three 11) (init (three 11)) takeover).any fun c =>
    c.staleSeen && c.tookOver && c.leanNotOwned && c.dataLost

/-- Pi 2 stats LeanPi 0's lock and is late before it reads the clock. LeanPi 0 writes and releases;
11 ticks pass; LeanPi 1 takes a new lock and reads. Pi judges the age it saw, plus the ticks since,
stale and removes LeanPi 1's lock, without a second stat; it writes and releases, and LeanPi 1
commits without its lock. -/
def gapTakeover : List (Label (Fin 3)) :=
  [.start 0, .mkdir 0, .start 2, .checkFile 2, .mkdir 2, .stat1 2] ++ List.drop 1 (leanWrite 0) ++
    List.replicate 11 .tick ++ [.start 1, .mkdir 1, .record 1, .read 1, .clock1 2, .rmStale 2] ++
    piWrite 2 ++ [.write 1]

/-- The run's settings with `MaxGap` ticks allowed between a stat and its clock read. -/
def threeGap (maxGap : Nat) : Params (Fin 3) := { three 0 with MaxGap := maxGap }

-- The window between a stat and its clock read: with `MaxPause + MaxGap = 10` the eleventh tick
-- in it is not enabled; at 11 Pi removes a lock taken after its stat, and LeanPi commits without
-- its lock and drops Pi's entry, though no hold is ever late.
-- ledger: K9 canary
#guard (run (threeGap 10) (init (threeGap 10)) (gapTakeover.take 11 ++ List.replicate 10 .tick)).isSome &&
  (run (threeGap 10) (init (threeGap 10)) (gapTakeover.take 11 ++ List.replicate 11 .tick)).isNone &&
  (run (threeGap 11) (init (threeGap 11)) gapTakeover).any fun c =>
    c.staleSeen && c.tookOver && c.leanNotOwned && c.dataLost && c.late 1 == 0

/-- Pi 2 holds the lock and has read the file; LeanPi 0 tries `mkdir`, writes, and releases; Pi
writes. -/
def pastHeld : List (Label (Fin 3)) :=
  [.start 2, .checkFile 2, .mkdir 2, .probeWrite 2, .probeStat 2, .read 2, .start 0, .mkdir 0,
    .record 0, .read 0, .write 0, .write 2]

-- Mutant: a LeanPi client that goes ahead when `mkdir` finds the lock held commits without its
-- lock, and Pi's write then drops LeanPi's entry. Production stats the lock instead.
-- ledger: K9 mutant
#guard (run (three 0 { ignoreHeldLock := true }) (init (three 0 { ignoreHeldLock := true }))
      pastHeld).any (fun c => c.leanNotOwned && c.dataLost) &&
  (run (three 0) (init (three 0)) pastHeld).isNone

/-- Trust file, absent at the start: processes 0 and 1 run LeanPi, 2 runs Pi. -/
def trust3 : Params (Fin 3) :=
  { three 0 with trustFile := true, startExists := false }

-- Canary for `distrust_kept`: with a trust file absent at the start, two LeanPi decisions and a
-- Pi decision are all committed and kept, with no breach.
-- ledger: K9 canary
#guard (run trust3 (init trust3)
      ([.start 0, .start 1, .start 2, .checkFile 2] ++ leanWrite 0 ++ piWrite 2 ++ leanWrite 1)).any
    fun c => c.committed 0 && c.committed 1 && c.committed 2 && clean c && c.initKept &&
      c.fileHas 0 && c.fileHas 1 && c.fileHas 2

/-- Settings, absent at the start: processes 0 and 1 run LeanPi, 2 runs Pi. -/
def absent3 : Params (Fin 3) :=
  { three 0 with startExists := false }

-- Outside `safe`'s hypothesis (no file at the start, Pi's settings writer not locking first),
-- Pi computes its write from no file before it locks, and LeanPi's entry is lost (rows K3, K6).
#guard (run absent3 (init absent3)
      ([.start 2, .checkFile 2, .computeAbsent 2, .start 0] ++ leanWrite 0 ++
        [.mkdir 2, .probeWrite 2, .probeStat 2, .write 2, .release 2])).any
    fun c => c.dataLost && !c.fileHas 0 && !c.leanNotOwned

end ConfigLockKernel
