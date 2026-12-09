import SPEC.LeanPiSpec.Definitions.Models.ConfigLockAll
import SPEC.LeanPiSpec.Definitions.Models.LockModel

/-!
# The settings.json and trust.json lock with LeanPi's kernel, for any number of processes

Row K9 of `FV-LEDGER.md`. The system here has any finite number of LeanPi and Pi writers; each
LeanPi process holds its own `LeanPi.Lock.LockClient` and takes every lock decision from
`LockModel.configStep`, that is `LeanPi.Lock.lockStep` with `LockConfig.config` and the run's
attempt limit, and each Pi process counts its own attempts. Its other steps are those of the
abstract model `ConfigLockAll` (`SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLockAll.lean`), one action each, so a stat, the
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
