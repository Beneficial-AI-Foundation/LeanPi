import Specs.Models.AuthLockAll
import Specs.Models.LockModel
import Proofs.Code.LockTheorems

/-!
# The auth.json lock with LeanPi's kernel, for any mix of processes

Rows K10 and K11 of `FV-LEDGER.md`. The system here has any finite number of processes in each of
the four roles of `src/lean/Specs/Models/AuthLock.lean`: LeanPi refreshers, Pi startup readers, Pi writers and
Pi refreshers. Each LeanPi process holds its own `LeanPi.Lock.LockClient` and takes every lock
decision from `LockModel.authStep`, that is `LeanPi.Lock.lockStep` with `LockConfig.auth`. Its
other steps are those of the abstract model `AuthLockAll` (`src/lean/Specs/Models/AuthLockAll.lean`), one
action each: a verify and the `rename` it guards, a stat, the clock read that judges it and the
`rmdir`, Pi's timer stat and its `utimes` stay separate steps. A Pi async adapter probes the mtime
precision on its first acquisition and only stats the lock on later ones.

The system also keeps ghost lock generations, which the model does not need, to state when
LeanPi's freshness holds next to Pi's refresher (K11):

- `contBroken p`: the lock LeanPi recorded after `mkdir` was not the one it created, or the lock
  it recorded after a touch was not the one its last successful verify found;
- `crossMatch p`: a verify found the recorded mtime on a lock of another generation;
- `lateRename p`: a `rename` came in a later tick than the verify before it.

- `step`: the system as a function, run by the `#guard` replays below.
- `fresh_of_conditions` (K11): with LeanPi's production client, a LeanPi process none of whose
  three flags is set never commits after its lock was removed in an earlier tick, whatever the
  mix of processes and stalls.
- `refines` and `safe` (K10, in `src/lean/Proofs/Models/AuthLockRefines.lean`): without Pi's refresher, the
  system refines `AuthLockAll`.
-/

namespace AuthLockKernel

open LeanPi.Lock
open AuthLockAll (Role_IndT PC_IndT TPC_IndT Breach_IndT)
open scoped AuthLockAll

abbrev RoleT := Role_IndT
abbrev PCT := PC_IndT
abbrev TPCT := TPC_IndT
abbrev BreachT := Breach_IndT

/-- A run's settings. -/
structure Params (P : Type) where
  /-- Every process. -/
  procs : List P
  role : P → RoleT
  MaxPause : Nat
  /-- How many ticks a process may be late between a stat and its clock read. -/
  MaxGap : Nat
  /-- LeanPi's lock client: `LockVariant.real` in production. -/
  variant : LockVariant

/-- The system's state: the model's fields, each LeanPi process's lock client, and ghost lock
generations with the K11 condition flags. -/
structure CState (P : Type) where
  now : Nat
  pc : P → PCT
  tpc : P → TPCT
  lk : P → LockClient
  lockOn : Bool
  mtimeAt : Nat
  lockProbe : Bool
  owns : P → Bool
  holder : P
  recMatch : P → Bool
  recTickAt : P → Nat
  obs : P → Bool
  obsSame : P → Bool
  obsStale : P → Bool
  seenOn : P → Bool
  seenAt : P → Nat
  gap : P → Nat
  cached : P → Bool
  comp : P → Bool
  lost : P → Bool
  lostAt : P → Nat
  late : P → Nat
  sampleAt : P → Nat
  httpAt : P → Nat
  updAt : P → Nat
  pollAt : P → Nat
  stA : Nat
  stB : Nat
  snapA : P → Nat
  snapB : P → Nat
  spent : Nat → Bool
  bad : P → BreachT → Bool
  committed : P → Bool
  gen : Nat
  lockGen : Nat
  myGen : P → Nat
  recGen : P → Nat
  verGen : P → Nat
  preVerAt : P → Nat
  contBroken : P → Bool
  crossMatch : P → Bool
  lateRename : P → Bool

/-- A step of one process, or of the clock. -/
inductive Label (P : Type) where
  | tick
  | start (p : P)
  | mkdir (p : P)
  | stat1 (p : P)
  | clock1 (p : P)
  | stat2 (p : P)
  | rmStale (p : P)
  | probe (p : P)
  | probeFail (p : P)
  | record (p : P)
  | startClock (p : P)
  | verify0 (p : P)
  | check1 (p : P)
  | read (p : P)
  | send (p : P)
  | respond (p : P)
  | abort (p : P)
  | poll (p : P)
  | sample (p : P)
  | touch (p : P)
  | recordTouch (p : P)
  | stage (p : P)
  | preVerify (p : P)
  | rename (p : P)
  | check2 (p : P)
  | write (p : P)
  | release (p : P)
  | relStat (p : P)
  | relRm (p : P)
  | timerStat (p : P)
  | timerUtimes (p : P)

-- The per-step proofs below run one tactic over every step and every branch of `step`; not every
-- step needs each simp lemma, alternative or focus of it.
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

variable {P : Type} [DecidableEq P]

/-- `f` with `p`'s value replaced. -/
def upd {α : Type} (f : P → α) (p : P) (x : α) : P → α := fun q => if p = q then x else f q

/-- LeanPi's lock client step, with the run's variant. -/
def ak (pr : Params P) (k : LockClient) (e : LockEvent) : LockClient × LockEffect :=
  LockModel.authStep pr.variant k e

/-- LeanPi's shell answers a wait at once. -/
def afterWait (pr : Params P) (r : LockClient × LockEffect) : LockClient × LockEffect :=
  if r.2 = .wait then ak pr r.1 (.waited false) else r

/-- A verify (first renew, poll, or renew before `rename`): the kernel's answer. -/
def verifyStep (pr : Params P) (k : LockClient) (owned : Bool) : LockClient × LockEffect :=
  ak pr k (.verifyResult owned)

/-- A poll: the renew, then its verify. -/
def pollStep (pr : Params P) (k : LockClient) (owned : Bool) : LockClient × LockEffect :=
  if (ak pr k .renew).2 = .verify then verifyStep pr (ak pr k .renew).1 owned else ak pr k .renew

/-- `p` is a refresher: LeanPi or Pi's refresher. -/
def refresher (pr : Params P) (p : P) : Prop := pr.role p = .RLean ∨ pr.role p = .RRefresher

instance (pr : Params P) (p : P) : Decidable (refresher pr p) := by
  unfold refresher; infer_instance

/-- `p` must take its next step before the clock moves. -/
def instant (c : CState P) (p : P) : Prop := c.pc p ≠ .Idle ∧ c.pc p ≠ .Want ∧ c.pc p ≠ .Http

def overdue (pr : Params P) (c : CState P) (p : P) : Prop :=
  instant c p ∨ c.tpc p = .TUtimes ∨ (c.tpc p = .TWait ∧ c.updAt p + 15 ≤ c.now) ∨
  (c.pc p = .Http ∧ (c.httpAt p + 15 ≤ c.now ∨ (pr.role p = .RLean ∧ c.pollAt p ≠ c.now + 1)))

/-- `p` is in a hold: from its successful `mkdir` through the end of its release. -/
def holding (c : CState P) (p : P) : Prop :=
  c.pc p ≠ .Idle ∧ c.pc p ≠ .Want ∧ c.pc p ≠ .Stat1 ∧ c.pc p ≠ .Clock1 ∧ c.pc p ≠ .Stat2 ∧
    c.pc p ≠ .RmStale ∧ c.pc p ≠ .Mkdir0

instance (pr : Params P) (c : CState P) (p : P) : Decidable (overdue pr c p) := by
  unfold overdue instant; infer_instance

instance (c : CState P) (p : P) : Decidable (holding c p) := by
  unfold holding; infer_instance

/-- The initial state. -/
def init [Inhabited P] : CState P where
  now := 0
  pc _ := .Idle
  tpc _ := .TOff
  lk _ := LockClient.init
  lockOn := false
  mtimeAt := 0
  lockProbe := false
  owns _ := false
  holder := default
  recMatch _ := false
  recTickAt _ := 0
  obs _ := false
  obsSame _ := false
  obsStale _ := false
  seenOn _ := false
  seenAt _ := 0
  gap _ := 0
  cached _ := false
  comp _ := false
  lost _ := false
  lostAt _ := 0
  late _ := 0
  sampleAt _ := 0
  httpAt _ := 0
  updAt _ := 0
  pollAt _ := 0
  stA := 0
  stB := 0
  snapA _ := 0
  snapB _ := 0
  spent _ := false
  bad _ _ := false
  committed _ := false
  gen := 0
  lockGen := 0
  myGen _ := 0
  recGen _ := 0
  verGen _ := 0
  preVerAt _ := 0
  contBroken _ := false
  crossMatch _ := false
  lateRename _ := false

/-- A fresh mtime: `mkdir`, LeanPi's `touch`, or Pi's update `utimes`. -/
def newMtime (c : CState P) : CState P :=
  { c with mtimeAt := c.now, lockProbe := false, recMatch := fun _ => false, obs := fun _ => false }

/-- `p` creates the lock directory, a new generation. -/
def createLock (c : CState P) (p : P) : CState P :=
  newMtime { c with lockOn := true, owns := fun q => decide (q = p), holder := p,
                    obsSame := fun _ => false, late := upd c.late p 0, gen := c.gen + 1,
                    lockGen := c.gen + 1, myGen := upd c.myGen p (c.gen + 1) }

/-- The lock directory is removed. -/
def removeLock (c : CState P) : CState P :=
  { c with lostAt := fun q => if c.owns q = true ∧ ¬ c.lost q = true then c.now else c.lostAt q,
           lost := fun q => c.lost q || c.owns q, lockOn := false, owns := fun _ => false,
           obsSame := fun _ => false, lockProbe := false, recMatch := fun _ => false,
           obs := fun _ => false }

/-- Record breach `b` for `p`. -/
def setBad (c : CState P) (p : P) (b : BreachT) : P → BreachT → Bool :=
  fun q x => if p = q ∧ b = x then true else c.bad q x

/-- The version of provider A that `p` writes. -/
def newA (pr : Params P) (c : CState P) (p : P) : Nat :=
  if refresher pr p then c.snapA p + 1 else c.snapA p

/-- The version of provider B that `p` writes. -/
def newB (pr : Params P) (c : CState P) (p : P) : Nat :=
  if pr.role p = .RWriter then c.snapB p + 1 else c.snapB p

/-- The breaches a commit by `p` records. -/
def commitBreach (pr : Params P) (c : CState P) (p : P) (x : BreachT) : Prop :=
  (x = .CommitOwned ∧ ¬ c.owns p = true) ∨ (x = .StaleCommit ∧ c.lost p = true ∧ c.lostAt p < c.now) ∨
  (x = .Monotone ∧ (newA pr c p < c.stA ∨ newB pr c p < c.stB)) ∨
  (x = .Sibling ∧ ((refresher pr p ∧ newB pr c p ≠ c.stB) ∨
    (pr.role p = .RWriter ∧ newA pr c p ≠ c.stA)))

instance (pr : Params P) (c : CState P) (p : P) (x : BreachT) : Decidable (commitBreach pr c p x) := by
  unfold commitBreach; infer_instance

/-- `p` commits its snapshot plus its own entry. -/
def commit (pr : Params P) (c : CState P) (p : P) : CState P :=
  { c with bad := fun q x => if p = q ∧ commitBreach pr c p x then true else c.bad q x,
           stA := newA pr c p, stB := newB pr c p, committed := upd c.committed p true }

/-- The K11 ghosts after a verify that the kernel passed. -/
def verified (c : CState P) (p : P) : CState P :=
  { c with verGen := upd c.verGen p c.lockGen,
           crossMatch := upd c.crossMatch p
             (c.crossMatch p || (c.lockOn && c.recMatch p && decide (c.lockGen ≠ c.recGen p))) }

/-- The next state after a step, or `none` when the step is not enabled. -/
def step (pr : Params P) (c : CState P) : Label P → Option (CState P)
  | .tick =>
    if (∀ p ∈ pr.procs, holding c p ∧ overdue pr c p → c.late p < pr.MaxPause) ∧
        (∀ p ∈ pr.procs, c.pc p = .Clock1 ∧ c.seenOn p = true → c.gap p < pr.MaxGap) then
      some { c with late := fun q => if holding c q ∧ overdue pr c q then c.late q + 1 else c.late q,
                    gap := fun q => if c.pc q = .Clock1 ∧ c.seenOn q = true then c.gap q + 1 else c.gap q,
                    now := c.now + 1, lockProbe := false }
    else none
  | .start p =>
    if c.pc p = .Idle ∧ c.tpc p = .TOff then
      let c1 := { c with owns := upd c.owns p false, lost := upd c.lost p false,
                         comp := upd c.comp p false }
      if pr.role p = .RLean then
        let r := ak pr LockClient.init .begin
        some { c1 with lk := upd c.lk p r.1, pc := upd c.pc p (if r.2 = .mkdir then .Want else .Idle) }
      else some { c1 with pc := upd c.pc p .Want }
    else none
  | .mkdir p =>
    if c.pc p = .Want ∨ c.pc p = .Mkdir0 then
      if pr.role p = .RLean then
        let r := ak pr (c.lk p) (.mkdirResult (!c.lockOn))
        let c1 := if c.lockOn then c else createLock c p
        some { c1 with lk := upd c.lk p r.1,
                       pc := upd c.pc p (if r.2 = .record then .Record else .Stat1) }
      else if c.lockOn then
        some { c with pc := upd c.pc p (if c.pc p = .Mkdir0 then .Want else .Stat1) }
      else some { createLock c p with pc := upd c.pc p .Probe }
    else none
  | .stat1 p =>
    if c.pc p = .Stat1 then
      let c1 := if c.lockOn then { c with obs := upd c.obs p true, obsSame := upd c.obsSame p true }
        else c
      some { c1 with seenOn := upd c.seenOn p c.lockOn, seenAt := upd c.seenAt p c.mtimeAt,
                     gap := upd c.gap p 0, pc := upd c.pc p .Clock1 }
    else none
  | .clock1 p =>
    if c.pc p = .Clock1 then
      let stale : Bool := decide (c.now > c.seenAt p + (if pr.role p = .RSync then 10 else 30))
      let c1 := if c.seenOn p then { c with obsStale := upd c.obsStale p stale } else c
      if pr.role p = .RLean then
        let r := afterWait pr (ak pr (c.lk p) (.statResult (c.seenOn p) ((c.now - c.seenAt p) * 1000)))
        some { c1 with lk := upd c.lk p r.1,
                       pc := upd c.pc p (if r.2 = .stat2 then .Stat2 else .Want) }
      else if c.seenOn p then
        some { c1 with pc := upd c.pc p (if stale then .RmStale else .Want) }
      else some { c1 with pc := upd c.pc p .Mkdir0 }
    else none
  | .stat2 p =>
    if c.pc p = .Stat2 ∧ pr.role p = .RLean then
      let r := afterWait pr (ak pr (c.lk p) (.stat2Result (c.lockOn && c.obs p)))
      some { c with lk := upd c.lk p r.1,
                    pc := upd c.pc p (if r.2 = .removeStale then .RmStale else .Want) }
    else none
  | .rmStale p =>
    if c.pc p = .RmStale then
      let c1 := if c.lockOn then
          removeLock (if ¬ c.obsSame p = true then { c with bad := setBad c p .TakeoverObserved } else c)
        else c
      if pr.role p = .RLean then
        let r := ak pr (c.lk p) .removed
        some { c1 with lk := upd c.lk p r.1, pc := upd c.pc p (if r.2 = .mkdir then .Want else .RmStale) }
      else some { c1 with pc := upd c.pc p .Mkdir0 }
    else none
  | .probe p =>
    if c.pc p = .Probe then
      if c.lockOn then
        let async := pr.role p = .RWriter ∨ pr.role p = .RRefresher
        let c1 := if c.cached p then
            { c with recMatch := upd c.recMatch p true,
                     recTickAt := upd c.recTickAt p (if c.lockProbe then c.now + 1 else 0) }
          else
            { c with mtimeAt := c.now, lockProbe := true,
                     recMatch := upd (fun q => decide (c.recTickAt q = c.now + 1)) p true,
                     obs := fun _ => false, recTickAt := upd c.recTickAt p (c.now + 1),
                     cached := upd c.cached p (decide async) }
        if async then
          some { c1 with tpc := upd c.tpc p .TWait, updAt := upd c.updAt p c.now,
                         pc := upd c.pc p .Check1 }
        else some { c1 with pc := upd c.pc p .Read }
      else some { c with pc := upd c.pc p .ProbeFail }
    else none
  | .probeFail p =>
    if c.pc p = .ProbeFail then
      let c1 := if c.lockOn then
          removeLock (if ¬ c.owns p = true then { c with bad := setBad c p .ReleaseOwn } else c)
        else c
      some { c1 with pc := upd c.pc p .Idle }
    else none
  | .record p =>
    if c.pc p = .Record ∧ pr.role p = .RLean then
      let r := ak pr (c.lk p) .recorded
      some { c with recMatch := upd c.recMatch p c.lockOn,
                    recTickAt := upd c.recTickAt p (if c.lockOn ∧ c.lockProbe then c.now + 1 else 0),
                    lk := upd c.lk p r.1,
                    pc := upd c.pc p (if r.2 = .startClock then .StartClock else .Record),
                    recGen := upd c.recGen p c.lockGen,
                    contBroken := upd c.contBroken p
                      (c.contBroken p || !(c.lockOn && decide (c.lockGen = c.myGen p))) }
    else none
  | .startClock p =>
    if c.pc p = .StartClock ∧ pr.role p = .RLean then
      let r := ak pr (c.lk p) .clockStarted
      some { c with sampleAt := upd c.sampleAt p c.now, lk := upd c.lk p r.1,
                    pc := upd c.pc p (if r.2 = .verify then .Verify0 else .StartClock) }
    else none
  | .verify0 p =>
    if c.pc p = .Verify0 ∧ pr.role p = .RLean then
      let r := verifyStep pr (c.lk p) (c.lockOn && c.recMatch p)
      if r.2 = .sample then some { verified c p with lk := upd c.lk p r.1, pc := upd c.pc p .Sample0 }
      else some { c with lk := upd c.lk p r.1, pc := upd c.pc p .RelStat }
    else none
  | .check1 p =>
    if c.pc p = .Check1 then
      some { c with pc := upd c.pc p (if c.comp p then .Release else .Read) }
    else none
  | .read p =>
    if c.pc p = .Read then
      let pc' : PCT := if pr.role p = .RSync then .Release
        else if pr.role p = .RWriter then .Check2 else .Send
      some { c with snapA := upd c.snapA p c.stA, snapB := upd c.snapB p c.stB, pc := upd c.pc p pc' }
    else none
  | .send p =>
    if c.pc p = .Send then
      some { c with httpAt := upd c.httpAt p c.now, pollAt := upd c.pollAt p 0, pc := upd c.pc p .Http }
    else none
  | .respond p =>
    if c.pc p = .Http ∧ c.now < c.httpAt p + 15 then
      let c1 := if c.spent (c.snapA p) then { c with bad := setBad c p .RefreshReuse } else c
      some { c1 with spent := fun v => if c.snapA p = v then true else c.spent v,
                     pc := upd c.pc p (if pr.role p = .RLean then .Stage else .Check2) }
    else none
  | .abort p =>
    if c.pc p = .Http then
      if pr.role p = .RLean then
        let r := ak pr (c.lk p) .finish
        some { c with lk := upd c.lk p r.1,
                      pc := upd c.pc p (if r.2 = .releaseStat then .RelStat else .Http) }
      else some { c with pc := upd c.pc p .Release }
    else none
  | .poll p =>
    if c.pc p = .Http ∧ pr.role p = .RLean then
      let r2 := pollStep pr (c.lk p) (c.lockOn && c.recMatch p)
      if r2.2 = .sample then some { verified c p with lk := upd c.lk p r2.1, pc := upd c.pc p .HSample }
      else some { c with lk := upd c.lk p r2.1, pc := upd c.pc p .RelStat }
    else none
  | .sample p =>
    if (c.pc p = .Sample0 ∨ c.pc p = .HSample ∨ c.pc p = .PSample) ∧ pr.role p = .RLean then
      let r := ak pr (c.lk p) (.sampleResult ((c.now - c.sampleAt p) * 1000))
      if r.2 = .touch then
        let pc' : PCT := if c.pc p = .Sample0 then .Touch0
          else if c.pc p = .HSample then .HTouch else .PTouch
        some { c with sampleAt := upd c.sampleAt p c.now, lk := upd c.lk p r.1, pc := upd c.pc p pc' }
      else if c.pc p = .PSample ∧ r.2 = .commit then
        some { c with lk := upd c.lk p r.1, pc := upd c.pc p .Rename }
      else if c.pc p = .HSample ∧ r.2 = .runAction then
        some { c with lk := upd c.lk p r.1, pollAt := upd c.pollAt p (c.now + 1),
                      pc := upd c.pc p .Http }
      else if c.pc p = .Sample0 ∧ r.2 = .runAction then
        some { c with lk := upd c.lk p r.1, pc := upd c.pc p .Read }
      else some { c with lk := upd c.lk p r.1, pc := upd c.pc p .RelStat }
    else none
  | .touch p =>
    if (c.pc p = .Touch0 ∨ c.pc p = .HTouch ∨ c.pc p = .PTouch) ∧ pr.role p = .RLean then
      let c1 := if c.lockOn then newMtime c else c
      let r := ak pr (c.lk p) .touched
      let pc' : PCT := if r.2 = .recordTouch then
          (if c.pc p = .Touch0 then .Rec0 else if c.pc p = .HTouch then .HRec else .PRec)
        else .RelStat
      some { c1 with lk := upd c.lk p r.1, pc := upd c.pc p pc' }
    else none
  | .recordTouch p =>
    if (c.pc p = .Rec0 ∨ c.pc p = .HRec ∨ c.pc p = .PRec) ∧ pr.role p = .RLean then
      let r := ak pr (c.lk p) .touchRecorded
      let c1 := { c with recMatch := upd c.recMatch p c.lockOn,
                         recTickAt := upd c.recTickAt p (if c.lockOn ∧ c.lockProbe then c.now + 1 else 0),
                         lk := upd c.lk p r.1, recGen := upd c.recGen p c.lockGen,
                         contBroken := upd c.contBroken p
                           (c.contBroken p || !(c.lockOn && decide (c.lockGen = c.verGen p))) }
      if c.pc p = .PRec ∧ r.2 = .commit then some { c1 with pc := upd c.pc p .Rename }
      else if c.pc p = .HRec ∧ r.2 = .runAction then
        some { c1 with pollAt := upd c.pollAt p (c.now + 1), pc := upd c.pc p .Http }
      else if c.pc p = .Rec0 ∧ r.2 = .runAction then some { c1 with pc := upd c.pc p .Read }
      else some { c1 with pc := upd c.pc p .RelStat }
    else none
  | .stage p =>
    if c.pc p = .Stage ∧ pr.role p = .RLean then
      let r := ak pr (c.lk p) .commitRequested
      let pc' : PCT := if r.2 = .verify then .PreVerify else if r.2 = .commit then .Rename else .RelStat
      some { c with lk := upd c.lk p r.1, pc := upd c.pc p pc' }
    else none
  | .preVerify p =>
    if c.pc p = .PreVerify ∧ pr.role p = .RLean then
      let r := verifyStep pr (c.lk p) (c.lockOn && c.recMatch p)
      if r.2 = .sample then
        some { verified c p with lk := upd c.lk p r.1, pc := upd c.pc p .PSample,
                                 preVerAt := upd c.preVerAt p c.now }
      else some { c with lk := upd c.lk p r.1, pc := upd c.pc p .RelStat }
    else none
  | .rename p =>
    if c.pc p = .Rename ∧ pr.role p = .RLean then
      let late' : Bool := c.lateRename p || decide (c.now ≠ c.preVerAt p)
      let c1 := commit pr { c with lateRename := upd c.lateRename p late' } p
      let r := ak pr (c.lk p) .finish
      some { c1 with lk := upd c.lk p r.1,
                     pc := upd c.pc p (if r.2 = .releaseStat then .RelStat else .Rename) }
    else none
  | .check2 p =>
    if c.pc p = .Check2 then
      some { c with pc := upd c.pc p (if c.comp p then .Release else .Write) }
    else none
  | .write p =>
    if c.pc p = .Write then some { commit pr c p with pc := upd c.pc p .Release }
    else none
  | .release p =>
    if c.pc p = .Release then
      let c1 := if ¬ c.comp p = true ∧ c.lockOn then
          removeLock (if ¬ c.owns p = true then { c with bad := setBad c p .ReleaseOwn } else c)
        else c
      some { c1 with tpc := upd c.tpc p (if c.tpc p = .TWait then .TOff else c.tpc p),
                     pc := upd c.pc p .Idle }
    else none
  | .relStat p =>
    if c.pc p = .RelStat ∧ pr.role p = .RLean then
      let r := ak pr (c.lk p) (.releaseResult (c.lockOn && c.recMatch p))
      some { c with lk := upd c.lk p r.1,
                    pc := upd c.pc p (if r.2 = .releaseRemove then .RelRm else .Idle) }
    else none
  | .relRm p =>
    if c.pc p = .RelRm ∧ pr.role p = .RLean then
      let c1 := if c.lockOn then
          removeLock (if ¬ c.owns p = true then { c with bad := setBad c p .ReleaseOwn } else c)
        else c
      let r := ak pr (c.lk p) .releaseRemoved
      some { c1 with lk := upd c.lk p r.1, pc := upd c.pc p (if r.2 = .done then .Idle else .RelRm) }
    else none
  | .timerStat p =>
    if c.tpc p = .TWait ∧ c.updAt p + 15 ≤ c.now then
      if c.lockOn ∧ c.recMatch p then some { c with tpc := upd c.tpc p .TUtimes }
      else some { c with comp := upd c.comp p true, tpc := upd c.tpc p .TOff }
    else none
  | .timerUtimes p =>
    if c.tpc p = .TUtimes then
      if c.lockOn then
        let c1 := newMtime c
        if c.pc p ≠ .Idle then
          some { c1 with recMatch := upd c1.recMatch p true, updAt := upd c.updAt p c.now,
                         tpc := upd c.tpc p .TWait }
        else some { c1 with tpc := upd c.tpc p .TOff }
      else
        some { c with comp := upd c.comp p (c.comp p || decide (c.pc p ≠ .Idle)),
                      tpc := upd c.tpc p .TOff }
    else none

/-- The states some steps reach from the initial state. -/
inductive Reachable [Inhabited P] (pr : Params P) : CState P → Prop
  | init : Reachable pr init
  | step {c c' : CState P} (l : Label P) : Reachable pr c → step pr c l = some c' → Reachable pr c'

/-- Run `labels` in order from `c`; `none` if a step is not enabled. -/
def run (pr : Params P) (c : CState P) : List (Label P) → Option (CState P)
  | [] => some c
  | l :: ls => (step pr c l).bind fun c' => run pr c' ls

/-! ## LeanPi's lock client and its program counter

Every LeanPi step takes its next program counter from the kernel's effect, so each LeanPi
process's client is in the phase (and, where it matters, has the commit flag) that its program
counter needs, for every variant of the kernel. -/

/-- The client phase and commit flag that a LeanPi program counter needs. -/
def Match (x : PCT) (k : LockClient) : Prop :=
  match x with
  | .Idle => True
  | .Want => k.phase = .mkdir
  | .Stat1 => k.phase = .stat
  | .Clock1 => k.phase = .stat
  | .Stat2 => k.phase = .stat2
  | .RmStale => k.phase = .removeStale
  | .Record => k.phase = .record
  | .StartClock => k.phase = .startClock
  | .Verify0 => k.phase = .verify ∧ k.toCommit = false
  | .Sample0 => k.phase = .sample ∧ k.toCommit = false
  | .Touch0 => k.phase = .touch ∧ k.toCommit = false
  | .Rec0 => k.phase = .recordTouch ∧ k.toCommit = false
  | .Read => k.phase = .action
  | .Send => k.phase = .action
  | .Http => k.phase = .action
  | .HSample => k.phase = .sample ∧ k.toCommit = false
  | .HTouch => k.phase = .touch ∧ k.toCommit = false
  | .HRec => k.phase = .recordTouch ∧ k.toCommit = false
  | .Stage => k.phase = .action
  | .PreVerify => k.phase = .verify ∧ k.toCommit = true
  | .PSample => k.phase = .sample ∧ k.toCommit = true
  | .PTouch => k.phase = .touch ∧ k.toCommit = true
  | .PRec => k.phase = .recordTouch ∧ k.toCommit = true
  | .Rename => k.phase = .commit
  | .RelStat => k.phase = .releaseStat
  | .RelRm => k.phase = .releaseRemove
  | _ => False

/-- Each LeanPi process's client matches its program counter. -/
def Coupled (pr : Params P) (c : CState P) : Prop :=
  ∀ p, pr.role p = .RLean → Match (c.pc p) (c.lk p)

omit [DecidableEq P] in
/-- One kernel step through the client's fields. -/
theorem ak_fields (pr : Params P) (k : LockClient) (e : LockEvent) :
    (ak pr k e).1.phase = (stepView pr.variant .auth k.view e).1.1 ∧
      (ak pr k e).1.toCommit = (stepView pr.variant .auth k.view e).1.2.1 ∧
      (ak pr k e).2 = (stepView pr.variant .auth k.view e).2 :=
  ⟨step_phase _ _ k e, step_toCommit _ _ k e, step_effect _ _ k e⟩

section Local

omit [DecidableEq P]

variable (pr : Params P) (k : LockClient)

/-- One kernel step through the client's fields, as one equation. -/
theorem ak_view (e : LockEvent) : viewOf (ak pr k e) = stepView pr.variant .auth k.view e :=
  lockStep_view _ _ k e

/-- Read the new phase, commit flag and effect off an `ak_view` equation. -/
theorem view_parts {r : LockClient × LockEffect} {ph : LockPhase} {tc : Bool} {n : Nat} {e : LockEffect}
    (h : viewOf r = ((ph, tc, n), e)) : r.1.phase = ph ∧ r.1.toCommit = tc ∧ r.2 = e := by
  simp only [viewOf, LockClient.view, Prod.mk.injEq] at h
  exact ⟨h.1.1, h.1.2.1, h.2⟩

theorem m_start : Match (if (ak pr LockClient.init .begin).2 = .mkdir then .Want else .Idle)
    (ak pr LockClient.init .begin).1 := by
  have hv := ak_view pr LockClient.init .begin
  simp only [init_view, stepView] at hv
  obtain ⟨h1, -, h3⟩ := view_parts hv
  simp [h1, h3, Match]

theorem m_mkdir (hk : k.phase = .mkdir) (b : Bool) :
    Match (if (ak pr k (.mkdirResult b)).2 = .record then .Record else .Stat1)
      (ak pr k (.mkdirResult b)).1 := by
  have hv := ak_view pr k (.mkdirResult b)
  simp only [LockClient.view, hk, stepView] at hv
  split at hv <;> obtain ⟨h1, -, h3⟩ := view_parts hv <;> simp [h1, h3, Match]

theorem m_wait (hk : k.phase = .wait) :
    (ak pr k (.waited false)).1.phase = .mkdir ∧ (ak pr k (.waited false)).2 = .mkdir := by
  have hv := ak_view pr k (.waited false)
  simp only [LockClient.view, hk, stepView, Bool.false_eq_true, ite_false] at hv
  obtain ⟨h1, -, h3⟩ := view_parts hv
  exact ⟨h1, h3⟩

theorem m_stat (hk : k.phase = .stat) (b : Bool) (a : Nat) :
    Match (if (afterWait pr (ak pr k (.statResult b a))).2 = .stat2 then .Stat2 else .Want)
      (afterWait pr (ak pr k (.statResult b a))).1 := by
  have hv := ak_view pr k (.statResult b a)
  simp only [LockClient.view, hk, stepView, retryView, LockConfig.auth] at hv
  split at hv
  · obtain ⟨h1, -, h3⟩ := view_parts hv
    simp [afterWait, h1, h3, Match]
  · simp only [Bool.false_eq_true, ite_false] at hv
    obtain ⟨h1, -, h3⟩ := view_parts hv
    have hw := m_wait pr _ h1
    simp [afterWait, h3, hw.1, hw.2, Match]

theorem m_stat2 (hk : k.phase = .stat2) (b : Bool) :
    Match (if (afterWait pr (ak pr k (.stat2Result b))).2 = .removeStale then .RmStale else .Want)
      (afterWait pr (ak pr k (.stat2Result b))).1 := by
  have hv := ak_view pr k (.stat2Result b)
  simp only [LockClient.view, hk, stepView, retryView, LockConfig.auth] at hv
  split at hv
  · obtain ⟨h1, -, h3⟩ := view_parts hv
    simp [afterWait, h1, h3, Match]
  · simp only [Bool.false_eq_true, ite_false] at hv
    obtain ⟨h1, -, h3⟩ := view_parts hv
    have hw := m_wait pr _ h1
    simp [afterWait, h3, hw.1, hw.2, Match]

theorem m_removed (hk : k.phase = .removeStale) :
    Match (if (ak pr k .removed).2 = .mkdir then .Want else .RmStale) (ak pr k .removed).1 := by
  have hv := ak_view pr k .removed
  simp only [LockClient.view, hk, stepView, retryView, LockConfig.auth, ite_true] at hv
  obtain ⟨h1, -, h3⟩ := view_parts hv
  simp [h1, h3, Match]

theorem m_recorded (hk : k.phase = .record) :
    Match (if (ak pr k .recorded).2 = .startClock then .StartClock else .Record) (ak pr k .recorded).1 := by
  have hv := ak_view pr k .recorded
  simp only [LockClient.view, hk, stepView, LockConfig.auth, ite_true] at hv
  obtain ⟨h1, -, h3⟩ := view_parts hv
  simp [h1, h3, Match]

theorem m_clock (hk : k.phase = .startClock) :
    Match (if (ak pr k .clockStarted).2 = .verify then .Verify0 else .StartClock)
      (ak pr k .clockStarted).1 := by
  have hv := ak_view pr k .clockStarted
  simp only [LockClient.view, hk, stepView] at hv
  obtain ⟨h1, h2, h3⟩ := view_parts hv
  simp [h1, h2, h3, Match]

/-- A verify: to the sample on a pass, to the release otherwise. -/
theorem m_verify (tc : Bool) (hk : k.phase = .verify) (ht : k.toCommit = tc) (b : Bool) :
    ((verifyStep pr k b).2 = .sample → (verifyStep pr k b).1.phase = .sample ∧
        (verifyStep pr k b).1.toCommit = tc) ∧
      ((verifyStep pr k b).2 ≠ .sample → (verifyStep pr k b).1.phase = .releaseStat) := by
  have hv := ak_view pr k (.verifyResult b)
  simp only [LockClient.view, hk, ht, stepView] at hv
  simp only [verifyStep]
  split at hv <;> obtain ⟨h1, h2, h3⟩ := view_parts hv <;> simp [h1, h2, h3]

/-- A poll from the action: the renew's verify. -/
theorem m_poll (hk : k.phase = .action) (b : Bool) :
    Match (if (pollStep pr k b).2 = .sample then .HSample else .RelStat) (pollStep pr k b).1 := by
  have hv := ak_view pr k .renew
  simp only [LockClient.view, hk, stepView, LockConfig.auth, ite_true] at hv
  obtain ⟨h1, h2, h3⟩ := view_parts hv
  have hm := m_verify pr (ak pr k .renew).1 false h1 h2 b
  simp only [pollStep, h3, ite_true]
  by_cases hs : (verifyStep pr (ak pr k .renew).1 b).2 = .sample
  · simp [hs, Match, hm.1 hs]
  · simp [hs, Match, hm.2 hs]

theorem m_finish (hk : k.phase.held = true) :
    (ak pr k .finish).2 = .releaseStat ∧ (ak pr k .finish).1.phase = .releaseStat := by
  have hv := ak_view pr k .finish
  have he : stepView pr.variant .auth k.view .finish =
      ((.releaseStat, false, k.attempts), .releaseStat) := by
    simp only [LockClient.view]
    revert hk
    cases k.phase <;> simp [stepView, LockPhase.held]
  rw [he] at hv
  obtain ⟨h1, -, h3⟩ := view_parts hv
  exact ⟨h3, h1⟩

theorem m_sample (x : PCT) (tc : Bool)
    (hx : (x = .Sample0 ∧ tc = false) ∨ (x = .HSample ∧ tc = false) ∨ (x = .PSample ∧ tc = true))
    (hk : k.phase = .sample) (ht : k.toCommit = tc) (e : Nat) :
    ((ak pr k (.sampleResult e)).2 = .touch → (ak pr k (.sampleResult e)).1.phase = .touch ∧
        (ak pr k (.sampleResult e)).1.toCommit = tc) ∧
      ((ak pr k (.sampleResult e)).2 ≠ .touch →
        (x = .PSample ∧ (ak pr k (.sampleResult e)).2 = .commit ∧
            (ak pr k (.sampleResult e)).1.phase = .commit) ∨
          (x ≠ .PSample ∧ (ak pr k (.sampleResult e)).2 = .runAction ∧
            (ak pr k (.sampleResult e)).1.phase = .action)) := by
  have hv := ak_view pr k (.sampleResult e)
  simp only [LockClient.view, hk, ht, stepView, resumeView] at hv
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split at hv <;>
    (try simp only [Bool.false_eq_true, ite_true, ite_false] at hv) <;>
    obtain ⟨h1, h2, h3⟩ := view_parts hv <;> simp [h1, h2, h3]

theorem m_touched (hk : k.phase = .touch) :
    (ak pr k .touched).2 = .recordTouch ∧ (ak pr k .touched).1.phase = .recordTouch ∧
      (ak pr k .touched).1.toCommit = k.toCommit := by
  have hv := ak_view pr k .touched
  simp only [LockClient.view, hk, stepView] at hv
  obtain ⟨h1, h2, h3⟩ := view_parts hv
  exact ⟨h3, h1, h2⟩

theorem m_touchRecorded (hk : k.phase = .recordTouch) :
    (k.toCommit = true → (ak pr k .touchRecorded).2 = .commit ∧
        (ak pr k .touchRecorded).1.phase = .commit) ∧
      (k.toCommit = false → (ak pr k .touchRecorded).2 = .runAction ∧
        (ak pr k .touchRecorded).1.phase = .action) := by
  have hv := ak_view pr k .touchRecorded
  simp only [LockClient.view, hk, stepView, resumeView] at hv
  constructor <;> intro ht <;> simp only [ht, ite_true, ite_false, Bool.false_eq_true] at hv <;>
    obtain ⟨h1, -, h3⟩ := view_parts hv <;> exact ⟨h3, h1⟩

theorem m_stage (hk : k.phase = .action) :
    ((ak pr k .commitRequested).2 = .verify ∧ (ak pr k .commitRequested).1.phase = .verify ∧
        (ak pr k .commitRequested).1.toCommit = true) ∨
      ((ak pr k .commitRequested).2 = .commit ∧ (ak pr k .commitRequested).1.phase = .commit) := by
  have hv := ak_view pr k .commitRequested
  simp only [LockClient.view, hk, stepView, LockConfig.auth] at hv
  split at hv <;> obtain ⟨h1, h2, h3⟩ := view_parts hv <;> simp [h1, h2, h3]

theorem m_release (hk : k.phase = .releaseStat) (b : Bool) :
    Match (if (ak pr k (.releaseResult b)).2 = .releaseRemove then .RelRm else .Idle)
      (ak pr k (.releaseResult b)).1 := by
  have hv := ak_view pr k (.releaseResult b)
  simp only [LockClient.view, hk, stepView] at hv
  split at hv <;> obtain ⟨h1, -, h3⟩ := view_parts hv <;> simp [h1, h3, Match]

theorem m_releaseRemoved (hk : k.phase = .releaseRemove) :
    (ak pr k .releaseRemoved).2 = .done ∧ (ak pr k .releaseRemoved).1.phase = .done := by
  have hv := ak_view pr k .releaseRemoved
  simp only [LockClient.view, hk, stepView] at hv
  obtain ⟨h1, -, h3⟩ := view_parts hv
  exact ⟨h3, h1⟩

end Local

@[simp] theorem createLock_pc (c : CState P) (p : P) : (createLock c p).pc = c.pc := rfl
@[simp] theorem createLock_lk (c : CState P) (p : P) : (createLock c p).lk = c.lk := rfl
omit [DecidableEq P] in
@[simp] theorem removeLock_pc (c : CState P) : (removeLock c).pc = c.pc := rfl
omit [DecidableEq P] in
@[simp] theorem removeLock_lk (c : CState P) : (removeLock c).lk = c.lk := rfl
omit [DecidableEq P] in
@[simp] theorem newMtime_pc (c : CState P) : (newMtime c).pc = c.pc := rfl
omit [DecidableEq P] in
@[simp] theorem newMtime_lk (c : CState P) : (newMtime c).lk = c.lk := rfl
@[simp] theorem verified_pc (c : CState P) (p : P) : (verified c p).pc = c.pc := rfl
@[simp] theorem verified_lk (c : CState P) (p : P) : (verified c p).lk = c.lk := rfl
@[simp] theorem commit_pc (pr : Params P) (c : CState P) (p : P) : (commit pr c p).pc = c.pc := rfl
@[simp] theorem commit_lk (pr : Params P) (c : CState P) (p : P) : (commit pr c p).lk = c.lk := rfl

/-- Every step keeps each LeanPi client matched to its program counter, for every variant. -/
theorem coupled_step (pr : Params P) (c c' : CState P) (l : Label P) (hc : Coupled pr c)
    (h : step pr c l = some c') : Coupled pr c' := by
  intro q hq
  cases l with
  | tick => simp only [step] at h; (try dsimp only at h); split at h <;> cases h; exact hc q hq
  | probe p =>
    simp only [step] at h
    try dsimp only at h
    by_cases hpq : p = q
    · subst hpq
      split at h
      · rename_i hg
        have := hc p hq
        simp only [hg, Match] at this
      · cases h
    · split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> cases h <;> simpa [upd, hpq] using hc q hq
  | probeFail p =>
    simp only [step] at h
    try dsimp only at h
    by_cases hpq : p = q
    · subst hpq
      split at h
      · rename_i hg
        have := hc p hq
        simp only [hg, Match] at this
      · cases h
    · split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> cases h <;> simpa [upd, hpq] using hc q hq
  | check1 p =>
    simp only [step] at h
    try dsimp only at h
    by_cases hpq : p = q
    · subst hpq
      split at h
      · rename_i hg
        have := hc p hq
        simp only [hg, Match] at this
      · cases h
    · split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> cases h <;> simpa [upd, hpq] using hc q hq
  | check2 p =>
    simp only [step] at h
    try dsimp only at h
    by_cases hpq : p = q
    · subst hpq
      split at h
      · rename_i hg
        have := hc p hq
        simp only [hg, Match] at this
      · cases h
    · split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> cases h <;> simpa [upd, hpq] using hc q hq
  | write p =>
    simp only [step] at h
    try dsimp only at h
    by_cases hpq : p = q
    · subst hpq
      split at h
      · rename_i hg
        have := hc p hq
        simp only [hg, Match] at this
      · cases h
    · split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> cases h <;> simpa [upd, hpq] using hc q hq
  | release p =>
    simp only [step] at h
    try dsimp only at h
    by_cases hpq : p = q
    · subst hpq
      split at h
      · rename_i hg
        have := hc p hq
        simp only [hg, Match] at this
      · cases h
    · split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> cases h <;> simpa [upd, hpq] using hc q hq
  | start p =>
    simp only [step] at h
    try dsimp only at h
    by_cases hpq : p = q
    · subst hpq
      split at h
      · (try simp only [hq, ite_true] at h); cases h; simpa [upd] using m_start pr
      · cases h
    · split at h <;> (try split at h) <;> cases h <;> simpa [upd, hpq] using hc q hq
  | mkdir p =>
    simp only [step] at h
    try dsimp only at h
    by_cases hpq : p = q
    · subst hpq
      split at h
      · rename_i hg
        have hm := hc p hq
        have hw : c.pc p = .Want := by
          rcases hg with hg | hg
          · exact hg
          · simp [hg, Match] at hm
        simp only [hw, Match] at hm
        (try simp only [hq, ite_true] at h)
        cases h
        split <;> simpa [upd] using m_mkdir pr (c.lk p) hm _
      · cases h
    · split at h <;> (try split at h) <;> (try split at h) <;> cases h <;>
        (try split) <;> simpa [upd, hpq] using hc q hq
  | stat1 p =>
    simp only [step] at h
    try dsimp only at h
    by_cases hpq : p = q
    · subst hpq
      split at h
      · rename_i hg
        have hm := hc p hq
        simp only [hg, Match] at hm
        (try split at h) <;> cases h <;> simpa [upd, Match] using hm
      · cases h
    · split at h <;> (try split at h) <;> cases h <;> simpa [upd, hpq] using hc q hq
  | clock1 p =>
    simp only [step] at h
    try dsimp only at h
    by_cases hpq : p = q
    · subst hpq
      split at h
      · rename_i hg
        have hm := hc p hq
        simp only [hg, Match] at hm
        (try simp only [hq, ite_true] at h)
        cases h
        split <;> simpa [upd] using m_stat pr (c.lk p) hm _ _
      · cases h
    · split at h <;> (try split at h) <;> (try split at h) <;> cases h <;>
        (try split) <;> simpa [upd, hpq] using hc q hq
  | stat2 p =>
    simp only [step] at h
    try dsimp only at h
    by_cases hpq : p = q
    · subst hpq
      split at h
      · rename_i hg
        have hm := hc p hq
        simp only [hg.1, Match] at hm
        cases h
        simpa [upd] using m_stat2 pr (c.lk p) hm _
      · cases h
    · split at h <;> cases h <;> simpa [upd, hpq] using hc q hq
  | rmStale p =>
    simp only [step] at h
    try dsimp only at h
    by_cases hpq : p = q
    · subst hpq
      split at h
      · rename_i hg
        have hm := hc p hq
        simp only [hg, Match] at hm
        (try simp only [hq, ite_true] at h)
        cases h
        have hr := m_removed pr (c.lk p) hm
        split <;> (try split) <;> simp_all [upd]
      · cases h
    · split at h <;> (try split at h) <;> cases h <;> (try split) <;> (try split) <;>
        simpa [upd, hpq] using hc q hq
  | record p =>
    simp only [step] at h
    try dsimp only at h
    by_cases hpq : p = q
    · subst hpq
      split at h
      · rename_i hg
        have hm := hc p hq
        simp only [hg.1, Match] at hm
        cases h
        simpa [upd] using m_recorded pr (c.lk p) hm
      · cases h
    · split at h <;> cases h <;> simpa [upd, hpq] using hc q hq
  | startClock p =>
    simp only [step] at h
    try dsimp only at h
    by_cases hpq : p = q
    · subst hpq
      split at h
      · rename_i hg
        have hm := hc p hq
        simp only [hg.1, Match] at hm
        cases h
        simpa [upd] using m_clock pr (c.lk p) hm
      · cases h
    · split at h <;> cases h <;> simpa [upd, hpq] using hc q hq
  | verify0 p =>
    simp only [step] at h
    try dsimp only at h
    by_cases hpq : p = q
    · subst hpq
      split at h
      · rename_i hg
        have hm := hc p hq
        simp only [hg.1, Match] at hm
        have hv := m_verify pr (c.lk p) false hm.1 hm.2 (c.lockOn && c.recMatch p)
        split at h <;> rename_i hs <;> cases h
        · simpa [upd, Match] using hv.1 hs
        · simpa [upd, Match] using hv.2 hs
      · cases h
    · split at h <;> (try split at h) <;> cases h <;> simpa [upd, hpq] using hc q hq
  | read p =>
    simp only [step] at h
    try dsimp only at h
    by_cases hpq : p = q
    · subst hpq
      split at h
      · rename_i hg
        have hm := hc p hq
        simp only [hg, Match] at hm
        cases h
        simp [upd, hq, Match, hm]
      · cases h
    · split at h <;> cases h <;> simpa [upd, hpq] using hc q hq
  | send p =>
    simp only [step] at h
    try dsimp only at h
    by_cases hpq : p = q
    · subst hpq
      split at h
      · rename_i hg
        have hm := hc p hq
        simp only [hg, Match] at hm
        cases h
        simp [upd, Match, hm]
      · cases h
    · split at h <;> cases h <;> simpa [upd, hpq] using hc q hq
  | respond p =>
    simp only [step] at h
    try dsimp only at h
    by_cases hpq : p = q
    · subst hpq
      split at h
      · rename_i hg
        have hm := hc p hq
        simp only [hg.1, Match] at hm
        split at h <;> cases h <;> simp [upd, hq, Match, hm]
      · cases h
    · split at h <;> (try split at h) <;> cases h <;> simpa [upd, hpq] using hc q hq
  | abort p =>
    simp only [step] at h
    try dsimp only at h
    by_cases hpq : p = q
    · subst hpq
      split at h
      · rename_i hg
        have hm := hc p hq
        simp only [hg, Match] at hm
        (try simp only [hq, ite_true] at h)
        cases h
        have := m_finish pr (c.lk p) (by simp [hm, LockPhase.held])
        simp [upd, Match, this.1, this.2]
      · cases h
    · split at h <;> (try split at h) <;> cases h <;> simpa [upd, hpq] using hc q hq
  | poll p =>
    simp only [step] at h
    try dsimp only at h
    by_cases hpq : p = q
    · subst hpq
      split at h
      · rename_i hg
        have hm := hc p hq
        simp only [hg.1, Match] at hm
        have := m_poll pr (c.lk p) hm (c.lockOn && c.recMatch p)
        split at h <;> rename_i hs <;> cases h <;> simp only [hs, ite_true, ite_false] at this <;>
          simpa [upd] using this
      · cases h
    · split at h <;> (try split at h) <;> cases h <;> simpa [upd, hpq] using hc q hq
  | sample p =>
    simp only [step] at h
    try dsimp only at h
    by_cases hpq : p = q
    · subst hpq
      split at h
      · rename_i hg
        have hm := hc p hq
        obtain ⟨hx, -⟩ := hg
        have hx' : (c.pc p = .Sample0 ∧ (c.lk p).toCommit = false) ∨
            (c.pc p = .HSample ∧ (c.lk p).toCommit = false) ∨
            (c.pc p = .PSample ∧ (c.lk p).toCommit = true) := by
          rcases hx with hx | hx | hx <;> simp only [hx, Match] at hm <;> simp [hx, hm]
        have hph : (c.lk p).phase = .sample := by
          rcases hx with hx | hx | hx <;> simp only [hx, Match] at hm <;> exact hm.1
        have hs := m_sample pr (c.lk p) (c.pc p) _ hx' hph rfl ((c.now - c.sampleAt p) * 1000)
        split at h
        · rename_i ht
          cases h
          obtain ⟨h1, h2⟩ := hs.1 ht
          rcases hx' with ⟨hx, hc'⟩ | ⟨hx, hc'⟩ | ⟨hx, hc'⟩ <;> simp [upd, hx, Match, h1, h2, hc']
        · rename_i ht
          rcases hs.2 ht with ⟨hx, he, h1⟩ | ⟨hx, he, h1⟩
          · simp only [hx, he, true_and, ite_true] at h; cases h; simp [upd, Match, h1]
          · rcases hx' with ⟨hx', -⟩ | ⟨hx', -⟩ | ⟨hx', -⟩
            · simp [hx', he] at h; cases h; simp [upd, Match, h1]
            · simp [hx', he] at h; cases h; simp [upd, Match, h1]
            · exact absurd hx' hx
      · cases h
    · split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
        cases h <;> simpa [upd, hpq] using hc q hq
  | touch p =>
    simp only [step] at h
    try dsimp only at h
    by_cases hpq : p = q
    · subst hpq
      split at h
      · rename_i hg
        have hm := hc p hq
        obtain ⟨hx, -⟩ := hg
        have hph : (c.lk p).phase = .touch := by
          rcases hx with hx | hx | hx <;> simp only [hx, Match] at hm <;> exact hm.1
        obtain ⟨h1, h2, h3⟩ := m_touched pr (c.lk p) hph
        cases h
        rcases hx with hx | hx | hx <;> simp only [hx, Match] at hm <;>
          simp [upd, hx, Match, h1, h2, h3, hm]
      · cases h
    · split at h <;> (try split at h) <;> cases h <;> simpa [upd, hpq] using hc q hq
  | recordTouch p =>
    simp only [step] at h
    try dsimp only at h
    by_cases hpq : p = q
    · subst hpq
      split at h
      · rename_i hg
        have hm := hc p hq
        obtain ⟨hx, -⟩ := hg
        have hph : (c.lk p).phase = .recordTouch := by
          rcases hx with hx | hx | hx <;> simp only [hx, Match] at hm <;> exact hm.1
        have ht := m_touchRecorded pr (c.lk p) hph
        rcases hx with hx | hx | hx <;> simp only [hx, Match] at hm
        · obtain ⟨he, h1⟩ := ht.2 hm.2
          simp [hx, he] at h; cases h; simp [upd, Match, h1]
        · obtain ⟨he, h1⟩ := ht.2 hm.2
          simp [hx, he] at h; cases h; simp [upd, Match, h1]
        · obtain ⟨he, h1⟩ := ht.1 hm.2
          simp [hx, he] at h; cases h; simp [upd, Match, h1]
      · cases h
    · split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> cases h <;>
        simpa [upd, hpq] using hc q hq
  | stage p =>
    simp only [step] at h
    try dsimp only at h
    by_cases hpq : p = q
    · subst hpq
      split at h
      · rename_i hg
        have hm := hc p hq
        simp only [hg.1, Match] at hm
        cases h
        rcases m_stage pr (c.lk p) hm with ⟨he, h1, h2⟩ | ⟨he, h1⟩
        · simp [upd, Match, he, h1, h2]
        · simp [upd, Match, he, h1]
      · cases h
    · split at h <;> cases h <;> simpa [upd, hpq] using hc q hq
  | preVerify p =>
    simp only [step] at h
    try dsimp only at h
    by_cases hpq : p = q
    · subst hpq
      split at h
      · rename_i hg
        have hm := hc p hq
        simp only [hg.1, Match] at hm
        have hv := m_verify pr (c.lk p) true hm.1 hm.2 (c.lockOn && c.recMatch p)
        split at h <;> rename_i hs <;> cases h
        · simpa [upd, Match] using hv.1 hs
        · simpa [upd, Match] using hv.2 hs
      · cases h
    · split at h <;> (try split at h) <;> cases h <;> simpa [upd, hpq] using hc q hq
  | rename p =>
    simp only [step] at h
    try dsimp only at h
    by_cases hpq : p = q
    · subst hpq
      split at h
      · rename_i hg
        have hm := hc p hq
        simp only [hg.1, Match] at hm
        have := m_finish pr (c.lk p) (by simp [hm, LockPhase.held])
        cases h
        simp [upd, Match, this.1, this.2]
      · cases h
    · split at h <;> cases h <;> simpa [upd, hpq] using hc q hq
  | relStat p =>
    simp only [step] at h
    try dsimp only at h
    by_cases hpq : p = q
    · subst hpq
      split at h
      · rename_i hg
        have hm := hc p hq
        simp only [hg.1, Match] at hm
        cases h
        simpa [upd] using m_release pr (c.lk p) hm _
      · cases h
    · split at h <;> cases h <;> simpa [upd, hpq] using hc q hq
  | relRm p =>
    simp only [step] at h
    try dsimp only at h
    by_cases hpq : p = q
    · subst hpq
      split at h
      · rename_i hg
        have hm := hc p hq
        simp only [hg.1, Match] at hm
        obtain ⟨h3, h1⟩ := m_releaseRemoved pr (c.lk p) hm
        split at h <;> cases h <;> simp [upd, Match, h1, h3]
      · cases h
    · split at h <;> (try split at h) <;> cases h <;> simpa [upd, hpq] using hc q hq
  | timerStat p =>
    simp only [step] at h
    try dsimp only at h
    split at h <;> (try split at h) <;> cases h <;> simpa [upd] using hc q hq
  | timerUtimes p =>
    simp only [step] at h
    try dsimp only at h
    split at h <;> (try split at h) <;> (try split at h) <;> cases h <;> simpa [upd] using hc q hq

/-! ## K11: when LeanPi's freshness holds

`fresh_of_conditions` holds for every mix of processes and every stall, with LeanPi's production
client (only its two renew switches matter). The invariant `FreshInv` tracks one LeanPi process
`p`: lock generations are fresh; before its `mkdir`, `p` owns nothing and has lost nothing; a lock
`p` lost is never back; and while no flag is set, `p`'s recorded and verified generations are its
own, and after its renew before `rename` a removal of its lock is never earlier than that renew. -/

/-- None of the three K11 flags is set for `p`. -/
def Clean (c : CState P) (p : P) : Prop :=
  c.contBroken p = false ∧ c.crossMatch p = false ∧ c.lateRename p = false

/-- Before LeanPi's `mkdir` succeeds. -/
def preMkdir (x : PCT) : Prop := x = .Want ∨ x = .Stat1 ∨ x = .Clock1 ∨ x = .Stat2 ∨ x = .RmStale

/-- Steps of Pi's program only. -/
def piOnly (x : PCT) : Prop :=
  x = .Probe ∨ x = .ProbeFail ∨ x = .Check1 ∨ x = .Check2 ∨ x = .Write ∨ x = .Release ∨ x = .Mkdir0

/-- After LeanPi recorded its lock's mtime. -/
def afterRecord (x : PCT) : Prop :=
  x = .StartClock ∨ x = .Verify0 ∨ x = .Sample0 ∨ x = .Touch0 ∨ x = .Rec0 ∨ x = .Read ∨
    x = .Send ∨ x = .Http ∨ x = .HSample ∨ x = .HTouch ∨ x = .HRec ∨ x = .Stage ∨
    x = .PreVerify ∨ x = .PSample ∨ x = .PTouch ∨ x = .PRec ∨ x = .Rename

/-- After a verify the kernel passed, until the record that follows a touch. -/
def afterVerify (x : PCT) : Prop :=
  x = .Sample0 ∨ x = .Touch0 ∨ x = .Rec0 ∨ x = .HSample ∨ x = .HTouch ∨ x = .HRec ∨
    x = .PSample ∨ x = .PTouch ∨ x = .PRec

/-- From the renew before `rename` through `rename`. -/
def renamePhase (x : PCT) : Prop := x = .PSample ∨ x = .PTouch ∨ x = .PRec ∨ x = .Rename

/-- The invariant behind `fresh_of_conditions`, for one LeanPi process `p`. -/
structure FreshInv (c : CState P) (p : P) : Prop where
  gen_lock : c.lockGen ≤ c.gen
  gen_my : ∀ q, c.myGen q ≤ c.gen
  pre_free : preMkdir (c.pc p) → c.lost p = false ∧ c.owns p = false
  lost_gen : c.lost p = true → c.lockOn = true → c.lockGen ≠ c.myGen p
  pre_now : c.preVerAt p ≤ c.now
  not_pi : ¬ piOnly (c.pc p)
  recOwn : Clean c p → afterRecord (c.pc p) → c.recGen p = c.myGen p
  ver : Clean c p → afterVerify (c.pc p) → c.verGen p = c.myGen p
  ren : Clean c p → renamePhase (c.pc p) → c.lost p = true → c.preVerAt p ≤ c.lostAt p
  fresh : Clean c p → c.bad p .StaleCommit = false

/-! ### What the kernel guarantees at a verify and at staging -/

omit [DecidableEq P] in
theorem stepView_verify (v : LockVariant) (cfg : LockConfig) (x : View) (b : Bool)
    (h : (stepView v cfg x (.verifyResult b)).2 = .sample) : b = true ∨ v.skipOwnershipCheck = true := by
  obtain ⟨ph, tc, n⟩ := x
  revert h
  cases ph <;> simp only [stepView] <;> (try split) <;> simp_all

omit [DecidableEq P] in
/-- A verify passes only on a match, unless the client skips the ownership check. -/
theorem verify_owned (pr : Params P) (hs : pr.variant.skipOwnershipCheck = false) (k : LockClient)
    (b : Bool) (h : (verifyStep pr k b).2 = .sample) : b = true := by
  have he : (verifyStep pr k b).2 = (stepView pr.variant .auth k.view (.verifyResult b)).2 :=
    step_effect _ _ k _
  rw [he] at h
  simpa [hs] using stepView_verify _ _ _ _ h

omit [DecidableEq P] in
/-- A renew request alone never passes a verify. -/
theorem renew_not_sample (pr : Params P) (k : LockClient) : (ak pr k .renew).2 ≠ .sample := by
  simp only [ak, LockModel.authStep, step_effect, LockClient.view]
  cases k.phase <;> simp [stepView, LockConfig.auth]

omit [DecidableEq P] in
/-- With a renew before each commit, asking to commit never commits at once. -/
theorem stage_not_commit (pr : Params P) (hn : pr.variant.noRenewBeforeCommit = false)
    (k : LockClient) : (ak pr k .commitRequested).2 ≠ .commit := by
  simp only [ak, LockModel.authStep, step_effect, LockClient.view]
  cases k.phase <;> simp [stepView, LockConfig.auth, hn]

omit [DecidableEq P] in
/-- A poll passes only on a match. -/
theorem poll_owned (pr : Params P) (hs : pr.variant.skipOwnershipCheck = false) (k : LockClient)
    (b : Bool) (h : (pollStep pr k b).2 = .sample) : b = true := by
  unfold pollStep at h
  split at h
  · exact verify_owned pr hs _ b h
  · exact absurd h (renew_not_sample pr k)

omit [DecidableEq P] in
@[simp] theorem removeLock_lost (c : CState P) (q : P) :
    (removeLock c).lost q = (c.lost q || c.owns q) := rfl

/-- A commit sets `p`'s `StaleCommit` only for `p`'s own lock lost in an earlier tick. -/
theorem commit_stale (pr : Params P) (c : CState P) (q p : P) :
    (commit pr c q).bad p .StaleCommit = true ↔
      (c.bad p .StaleCommit = true ∨ (q = p ∧ c.lost q = true ∧ c.lostAt q < c.now)) := by
  simp only [commit, commitBreach]
  by_cases hqp : q = p <;> simp [hqp, or_comm]

/-- The fields of a state that `FreshInv` reads for `p`. -/
def pview (c : CState P) (p : P) :=
  (c.lockGen, c.gen, c.myGen, c.pc p, c.lost p, c.owns p, c.lockOn, c.preVerAt p, c.recGen p,
    c.verGen p, c.lostAt p, c.bad p .StaleCommit, c.contBroken p, c.crossMatch p, c.lateRename p)

omit [DecidableEq P] in
theorem FreshInv.of_view {c c' : CState P} {p : P} (hi : FreshInv c p) (hv : pview c' p = pview c p)
    (hn : c.now ≤ c'.now) : FreshInv c' p := by
  simp only [pview, Prod.mk.injEq] at hv
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hv
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Clean, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15] <;>
    first | assumption | omega

omit [DecidableEq P] in
/-- Removing the lock keeps the invariant: a lock `p` loses is lost now. -/
theorem freshInv_removeLock {c : CState P} {p : P} (hi : FreshInv c p) :
    FreshInv (removeLock c) p := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hi
  refine ⟨g1, g2, ?_, ?_, g5, g6, g7, g8, ?_, g10⟩
  · intro hpre
    obtain ⟨hl, ho⟩ := g3 hpre
    simp only [AuthLockKernel.removeLock, hl, ho, Bool.or_false, and_self]
  · simp [AuthLockKernel.removeLock]
  · intro hcl hren hl
    simp only [AuthLockKernel.removeLock] at hl ⊢
    by_cases hlp : c.lost p = true
    · simp [hlp, g9 hcl hren hlp]
    · simp only [hlp, Bool.false_or] at hl
      simp [hl, hlp, g5]

/-- Another process creating the lock keeps the invariant: a new generation is fresh. -/
theorem freshInv_createLock_other {c : CState P} {p q : P} (hi : FreshInv c p) (hqp : q ≠ p) :
    FreshInv (createLock c q) p := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hi
  have hq : ¬ q = p := hqp
  have hmy : (createLock c q).myGen p = c.myGen p := by simp [createLock, newMtime, upd, hq]
  refine ⟨?_, ?_, ?_, ?_, g5, g6, ?_, ?_, g9, g10⟩
  · simp [createLock, newMtime]
  · intro r; simp only [createLock, newMtime, upd]; split <;> have := g2 r <;> omega
  · intro hpre; simp [createLock, newMtime, Ne.symm hq, g3 hpre]
  · intro _ _
    simp only [createLock, newMtime, upd, hq, ite_false]
    have := g2 p; omega
  · intro hcl hr; rw [hmy]; exact g7 hcl hr
  · intro hcl hr; rw [hmy]; exact g8 hcl hr

/-- The fields `FreshInv` reads for `p`, but `p`'s program counter. -/
def pview' (c : CState P) (p : P) :=
  (c.lockGen, c.gen, c.myGen, c.lost p, c.owns p, c.lockOn, c.preVerAt p, c.recGen p,
    c.verGen p, c.lostAt p, c.bad p .StaleCommit, c.contBroken p, c.crossMatch p, c.lateRename p)

omit [DecidableEq P] in
/-- A step that moves `p` to a new program counter and changes nothing else `FreshInv` reads. -/
theorem freshInv_pc {c c' : CState P} {p : P} (hi : FreshInv c p) (hv : pview' c' p = pview' c p)
    (hn : c.now ≤ c'.now)
    (h1 : preMkdir (c'.pc p) → c.lost p = false ∧ c.owns p = false)
    (h2 : ¬ piOnly (c'.pc p))
    (h3 : Clean c p → afterRecord (c'.pc p) → c.recGen p = c.myGen p)
    (h4 : Clean c p → afterVerify (c'.pc p) → c.verGen p = c.myGen p)
    (h5 : Clean c p → renamePhase (c'.pc p) → c.lost p = true → c.preVerAt p ≤ c.lostAt p) :
    FreshInv c' p := by
  simp only [pview', Prod.mk.injEq] at hv
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := hv
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hi
  have hcl : Clean c' p ↔ Clean c p := by simp [Clean, e12, e13, e14]
  refine ⟨by rw [e1, e2]; exact g1, by rw [e2, e3]; exact g2, ?_, ?_, by rw [e7]; omega, h2, ?_, ?_,
    ?_, ?_⟩
  · intro hp; rw [e4, e5]; exact h1 hp
  · rw [e4, e6, e1, e3]; exact g4
  · intro hc hr; rw [e8, e3]; exact h3 (hcl.mp hc) hr
  · intro hc hr; rw [e9, e3]; exact h4 (hcl.mp hc) hr
  · intro hc hr hl; rw [e7, e10]; rw [e4] at hl; exact h5 (hcl.mp hc) hr hl
  · intro hc; rw [e11]; exact g10 (hcl.mp hc)

theorem fresh_tick (pr : Params P) (p : P) (c c' : CState P) (hi : FreshInv c p)
    (h : step pr c .tick = some c') : FreshInv c' p := by
    simp only [step] at h; (try dsimp only at h); split at h <;> cases h
    exact hi.of_view (by simp [pview]) (by simp)

theorem fresh_start (pr : Params P) (_hs : pr.variant.skipOwnershipCheck = false)
    (_hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.start q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hi
        have hm := hc p hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [upd, ite_true, Clean, preMkdir, piOnly, afterRecord, afterVerify, renamePhase,
            verified, newMtime, setBad, createLock, AuthLockKernel.removeLock, commit] at * <;>
          (try simp_all) <;> (try omega)
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

theorem fresh_mkdir (pr : Params P) (_hs : pr.variant.skipOwnershipCheck = false)
    (_hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.mkdir q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      have hm0 := hc p hp
      have hrec : c.pc p = .Want → (ak pr (c.lk p) (.mkdirResult true)).2 = .record := by
        intro hw; simp only [hw, Match] at hm0
        have hv := ak_view pr (c.lk p) (.mkdirResult true)
        simp only [LockClient.view, hm0, stepView, Bool.true_or, ite_true] at hv
        exact (view_parts hv).2.2
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hi
        have hm := hc p hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [upd, ite_true, Clean, preMkdir, piOnly, afterRecord, afterVerify, renamePhase,
            verified, newMtime, setBad, createLock, AuthLockKernel.removeLock, commit] at * <;>
          (try simp_all [commitBreach, newA, newB, refresher]) <;> (try omega) <;>
          (try (intro r; split <;> have := g2 r <;> omega))
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

theorem fresh_stat1 (pr : Params P) (_hs : pr.variant.skipOwnershipCheck = false)
    (_hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.stat1 q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hi
        have hm := hc p hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [upd, ite_true, Clean, preMkdir, piOnly, afterRecord, afterVerify, renamePhase,
            verified, newMtime, setBad, createLock, AuthLockKernel.removeLock, commit] at * <;>
          (try simp_all) <;> (try omega)
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

theorem fresh_clock1 (pr : Params P) (_hs : pr.variant.skipOwnershipCheck = false)
    (_hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.clock1 q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hi
        have hm := hc p hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [upd, ite_true, Clean, preMkdir, piOnly, afterRecord, afterVerify, renamePhase,
            verified, newMtime, setBad, createLock, AuthLockKernel.removeLock, commit] at * <;>
          (try simp_all) <;> (try omega)
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

theorem fresh_stat2 (pr : Params P) (_hs : pr.variant.skipOwnershipCheck = false)
    (_hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.stat2 q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hi
        have hm := hc p hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [upd, ite_true, Clean, preMkdir, piOnly, afterRecord, afterVerify, renamePhase,
            verified, newMtime, setBad, createLock, AuthLockKernel.removeLock, commit] at * <;>
          (try simp_all) <;> (try omega)
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

theorem fresh_rmStale (pr : Params P) (_hs : pr.variant.skipOwnershipCheck = false)
    (_hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.rmStale q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hi
        have hm := hc p hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [upd, ite_true, Clean, preMkdir, piOnly, afterRecord, afterVerify, renamePhase,
            verified, newMtime, setBad, createLock, AuthLockKernel.removeLock, commit] at * <;>
          (try simp_all) <;> (try omega)
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

theorem fresh_probe (pr : Params P) (_hs : pr.variant.skipOwnershipCheck = false)
    (_hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.probe q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      revert h
      simp only [step]
      split
      · rename_i hg
        have := hc p hp
        first | simp only [hg, Match] at this | simp only [hg.1, Match] at this
      · intro h; cases h
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

theorem fresh_probeFail (pr : Params P) (_hs : pr.variant.skipOwnershipCheck = false)
    (_hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.probeFail q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      revert h
      simp only [step]
      split
      · rename_i hg
        have := hc p hp
        first | simp only [hg, Match] at this | simp only [hg.1, Match] at this
      · intro h; cases h
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

theorem fresh_record (pr : Params P) (_hs : pr.variant.skipOwnershipCheck = false)
    (_hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.record q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hi
        have hm := hc p hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [upd, ite_true, Clean, preMkdir, piOnly, afterRecord, afterVerify, renamePhase,
            verified, newMtime, setBad, createLock, AuthLockKernel.removeLock, commit] at * <;>
          (try simp_all) <;> (try omega)
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

theorem fresh_startClock (pr : Params P) (_hs : pr.variant.skipOwnershipCheck = false)
    (_hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.startClock q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hi
        have hm := hc p hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [upd, ite_true, Clean, preMkdir, piOnly, afterRecord, afterVerify, renamePhase,
            verified, newMtime, setBad, createLock, AuthLockKernel.removeLock, commit] at * <;>
          (try simp_all) <;> (try omega)
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

theorem fresh_verify0 (pr : Params P) (hs : pr.variant.skipOwnershipCheck = false)
    (_hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.verify0 q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      have hown := verify_owned pr hs (c.lk p) (c.lockOn && c.recMatch p)
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hi
        have hm := hc p hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [upd, ite_true, Clean, preMkdir, piOnly, afterRecord, afterVerify, renamePhase,
            verified, newMtime, setBad, createLock, AuthLockKernel.removeLock, commit] at * <;>
          (try simp_all [commitBreach, newA, newB, refresher]) <;> (try omega) <;>
          (try (intro r; split <;> have := g2 r <;> omega))
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

theorem fresh_check1 (pr : Params P) (_hs : pr.variant.skipOwnershipCheck = false)
    (_hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.check1 q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      revert h
      simp only [step]
      split
      · rename_i hg
        have := hc p hp
        first | simp only [hg, Match] at this | simp only [hg.1, Match] at this
      · intro h; cases h
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

theorem fresh_read (pr : Params P) (_hs : pr.variant.skipOwnershipCheck = false)
    (_hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.read q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hi
        have hm := hc p hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [upd, ite_true, Clean, preMkdir, piOnly, afterRecord, afterVerify, renamePhase,
            verified, newMtime, setBad, createLock, AuthLockKernel.removeLock, commit] at * <;>
          (try simp_all) <;> (try omega)
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

theorem fresh_send (pr : Params P) (_hs : pr.variant.skipOwnershipCheck = false)
    (_hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.send q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hi
        have hm := hc p hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [upd, ite_true, Clean, preMkdir, piOnly, afterRecord, afterVerify, renamePhase,
            verified, newMtime, setBad, createLock, AuthLockKernel.removeLock, commit] at * <;>
          (try simp_all) <;> (try omega)
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

theorem fresh_respond (pr : Params P) (_hs : pr.variant.skipOwnershipCheck = false)
    (_hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.respond q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hi
        have hm := hc p hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [upd, ite_true, Clean, preMkdir, piOnly, afterRecord, afterVerify, renamePhase,
            verified, newMtime, setBad, createLock, AuthLockKernel.removeLock, commit] at * <;>
          (try simp_all) <;> (try omega)
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

theorem fresh_abort (pr : Params P) (_hs : pr.variant.skipOwnershipCheck = false)
    (_hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.abort q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hi
        have hm := hc p hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [upd, ite_true, Clean, preMkdir, piOnly, afterRecord, afterVerify, renamePhase,
            verified, newMtime, setBad, createLock, AuthLockKernel.removeLock, commit] at * <;>
          (try simp_all) <;> (try omega)
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

theorem fresh_poll (pr : Params P) (hs : pr.variant.skipOwnershipCheck = false)
    (_hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.poll q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      have hown := poll_owned pr hs (c.lk p) (c.lockOn && c.recMatch p)
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hi
        have hm := hc p hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [upd, ite_true, Clean, preMkdir, piOnly, afterRecord, afterVerify, renamePhase,
            verified, newMtime, setBad, createLock, AuthLockKernel.removeLock, commit] at * <;>
          (try simp_all [commitBreach, newA, newB, refresher]) <;> (try omega) <;>
          (try (intro r; split <;> have := g2 r <;> omega))
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

theorem fresh_sample (pr : Params P) (_hs : pr.variant.skipOwnershipCheck = false)
    (_hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.sample q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hi
        have hm := hc p hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [upd, ite_true, Clean, preMkdir, piOnly, afterRecord, afterVerify, renamePhase,
            verified, newMtime, setBad, createLock, AuthLockKernel.removeLock, commit] at * <;>
          (try simp_all) <;> (try omega)
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

theorem fresh_touch (pr : Params P) (_hs : pr.variant.skipOwnershipCheck = false)
    (_hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.touch q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hi
        have hm := hc p hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [upd, ite_true, Clean, preMkdir, piOnly, afterRecord, afterVerify, renamePhase,
            verified, newMtime, setBad, createLock, AuthLockKernel.removeLock, commit] at * <;>
          (try simp_all) <;> (try omega)
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

theorem fresh_recordTouch (pr : Params P) (_hs : pr.variant.skipOwnershipCheck = false)
    (_hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.recordTouch q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hi
        have hm := hc p hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [upd, ite_true, Clean, preMkdir, piOnly, afterRecord, afterVerify, renamePhase,
            verified, newMtime, setBad, createLock, AuthLockKernel.removeLock, commit] at * <;>
          (try simp_all) <;> (try omega)
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

theorem fresh_stage (pr : Params P) (_hs : pr.variant.skipOwnershipCheck = false)
    (hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.stage q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      have hsc := stage_not_commit pr hn (c.lk p)
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hi
        have hm := hc p hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [upd, ite_true, Clean, preMkdir, piOnly, afterRecord, afterVerify, renamePhase,
            verified, newMtime, setBad, createLock, AuthLockKernel.removeLock, commit] at * <;>
          (try simp_all [commitBreach, newA, newB, refresher]) <;> (try omega) <;>
          (try (intro r; split <;> have := g2 r <;> omega))
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

theorem fresh_preVerify (pr : Params P) (hs : pr.variant.skipOwnershipCheck = false)
    (_hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.preVerify q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      have hown := verify_owned pr hs (c.lk p) (c.lockOn && c.recMatch p)
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hi
        have hm := hc p hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [upd, ite_true, Clean, preMkdir, piOnly, afterRecord, afterVerify, renamePhase,
            verified, newMtime, setBad, createLock, AuthLockKernel.removeLock, commit] at * <;>
          (try simp_all [commitBreach, newA, newB, refresher]) <;> (try omega) <;>
          (try (intro r; split <;> have := g2 r <;> omega)) <;>
          (try (intro h1 h2 h3 h4 h5; exact absurd (h3.trans (g7 h1 h2 h4)) (g4 h5)))
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

theorem fresh_rename (pr : Params P) (_hs : pr.variant.skipOwnershipCheck = false)
    (_hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.rename q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hi
        have hm := hc p hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [upd, ite_true, Clean, preMkdir, piOnly, afterRecord, afterVerify, renamePhase,
            verified, newMtime, setBad, createLock, AuthLockKernel.removeLock, commit] at * <;>
          (try simp_all [commitBreach, newA, newB, refresher]) <;> (try omega) <;>
          (try (intro r; split <;> have := g2 r <;> omega))
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

theorem fresh_check2 (pr : Params P) (_hs : pr.variant.skipOwnershipCheck = false)
    (_hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.check2 q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      revert h
      simp only [step]
      split
      · rename_i hg
        have := hc p hp
        first | simp only [hg, Match] at this | simp only [hg.1, Match] at this
      · intro h; cases h
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

theorem fresh_write (pr : Params P) (_hs : pr.variant.skipOwnershipCheck = false)
    (_hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.write q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      revert h
      simp only [step]
      split
      · rename_i hg
        have := hc p hp
        first | simp only [hg, Match] at this | simp only [hg.1, Match] at this
      · intro h; cases h
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

theorem fresh_release (pr : Params P) (_hs : pr.variant.skipOwnershipCheck = false)
    (_hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.release q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      revert h
      simp only [step]
      split
      · rename_i hg
        have := hc p hp
        first | simp only [hg, Match] at this | simp only [hg.1, Match] at this
      · intro h; cases h
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

theorem fresh_relStat (pr : Params P) (_hs : pr.variant.skipOwnershipCheck = false)
    (_hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.relStat q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hi
        have hm := hc p hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [upd, ite_true, Clean, preMkdir, piOnly, afterRecord, afterVerify, renamePhase,
            verified, newMtime, setBad, createLock, AuthLockKernel.removeLock, commit] at * <;>
          (try simp_all) <;> (try omega)
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

theorem fresh_relRm (pr : Params P) (_hs : pr.variant.skipOwnershipCheck = false)
    (_hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.relRm q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hi
        have hm := hc p hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [upd, ite_true, Clean, preMkdir, piOnly, afterRecord, afterVerify, renamePhase,
            verified, newMtime, setBad, createLock, AuthLockKernel.removeLock, commit] at * <;>
          (try simp_all) <;> (try omega)
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

theorem fresh_timerStat (pr : Params P) (_hs : pr.variant.skipOwnershipCheck = false)
    (_hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.timerStat q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hi
        have hm := hc p hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [upd, ite_true, Clean, preMkdir, piOnly, afterRecord, afterVerify, renamePhase,
            verified, newMtime, setBad, createLock, AuthLockKernel.removeLock, commit] at * <;>
          (try simp_all) <;> (try omega)
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

theorem fresh_timerUtimes (pr : Params P) (_hs : pr.variant.skipOwnershipCheck = false)
    (_hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (q : P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c (.timerUtimes q) = some c') : FreshInv c' p := by
    by_cases hqp : p = q
    · subst hqp
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hi
        have hm := hc p hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [upd, ite_true, Clean, preMkdir, piOnly, afterRecord, afterVerify, renamePhase,
            verified, newMtime, setBad, createLock, AuthLockKernel.removeLock, commit] at * <;>
          (try simp_all) <;> (try omega)
    · have hqp' : ¬ q = p := fun e => hqp e.symm
      revert h
      simp only [step]
      (try dsimp only)
      repeat' split
      all_goals intro h
      all_goals (try (cases h; done))
      all_goals cases h
      all_goals
      first
        | (refine hi.of_view ?_ ?_ <;> simp [pview, upd, hqp', commit, verified, setBad, newMtime] <;> done)
        | (refine (freshInv_createLock_other hi hqp').of_view ?_ ?_ <;>
            simp [pview, upd, hqp', createLock, newMtime] <;> done)
        | (refine (freshInv_removeLock hi).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .TakeoverObserved })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)
        | (refine (freshInv_removeLock (c := { c with bad := setBad c q .ReleaseOwn })
            (hi.of_view ?_ ?_)).of_view ?_ ?_ <;>
            simp [pview, upd, hqp', setBad, AuthLockKernel.removeLock] <;> done)

/-- Each step keeps `FreshInv` for a LeanPi process `p`, with LeanPi's production renews. -/
theorem fresh_step (pr : Params P) (hs : pr.variant.skipOwnershipCheck = false)
    (hn : pr.variant.noRenewBeforeCommit = false) (p : P) (hp : pr.role p = .RLean)
    (c c' : CState P) (l : Label P) (hc : Coupled pr c) (hi : FreshInv c p)
    (h : step pr c l = some c') : FreshInv c' p := by
  cases l with
  | tick => exact fresh_tick pr p c c' hi h
  | start q => exact fresh_start pr hs hn p hp c c' q hc hi h
  | mkdir q => exact fresh_mkdir pr hs hn p hp c c' q hc hi h
  | stat1 q => exact fresh_stat1 pr hs hn p hp c c' q hc hi h
  | clock1 q => exact fresh_clock1 pr hs hn p hp c c' q hc hi h
  | stat2 q => exact fresh_stat2 pr hs hn p hp c c' q hc hi h
  | rmStale q => exact fresh_rmStale pr hs hn p hp c c' q hc hi h
  | probe q => exact fresh_probe pr hs hn p hp c c' q hc hi h
  | probeFail q => exact fresh_probeFail pr hs hn p hp c c' q hc hi h
  | record q => exact fresh_record pr hs hn p hp c c' q hc hi h
  | startClock q => exact fresh_startClock pr hs hn p hp c c' q hc hi h
  | verify0 q => exact fresh_verify0 pr hs hn p hp c c' q hc hi h
  | check1 q => exact fresh_check1 pr hs hn p hp c c' q hc hi h
  | read q => exact fresh_read pr hs hn p hp c c' q hc hi h
  | send q => exact fresh_send pr hs hn p hp c c' q hc hi h
  | respond q => exact fresh_respond pr hs hn p hp c c' q hc hi h
  | abort q => exact fresh_abort pr hs hn p hp c c' q hc hi h
  | poll q => exact fresh_poll pr hs hn p hp c c' q hc hi h
  | sample q => exact fresh_sample pr hs hn p hp c c' q hc hi h
  | touch q => exact fresh_touch pr hs hn p hp c c' q hc hi h
  | recordTouch q => exact fresh_recordTouch pr hs hn p hp c c' q hc hi h
  | stage q => exact fresh_stage pr hs hn p hp c c' q hc hi h
  | preVerify q => exact fresh_preVerify pr hs hn p hp c c' q hc hi h
  | rename q => exact fresh_rename pr hs hn p hp c c' q hc hi h
  | check2 q => exact fresh_check2 pr hs hn p hp c c' q hc hi h
  | write q => exact fresh_write pr hs hn p hp c c' q hc hi h
  | release q => exact fresh_release pr hs hn p hp c c' q hc hi h
  | relStat q => exact fresh_relStat pr hs hn p hp c c' q hc hi h
  | relRm q => exact fresh_relRm pr hs hn p hp c c' q hc hi h
  | timerStat q => exact fresh_timerStat pr hs hn p hp c c' q hc hi h
  | timerUtimes q => exact fresh_timerUtimes pr hs hn p hp c c' q hc hi h

omit [DecidableEq P] in
theorem coupled_init [Inhabited P] (pr : Params P) : Coupled pr (init : CState P) := by
  intro p _; simp [init, Match]

omit [DecidableEq P] in
theorem freshInv_init [Inhabited P] (p : P) : FreshInv (init : CState P) p := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [init, preMkdir, piOnly, afterRecord, afterVerify, renamePhase]

/-- Row K11, the passing theorem. With LeanPi's production renews, for any mix of LeanPi
processes, Pi refreshers, starting Pis and Pi writers, and any stalls: a LeanPi process that never
recorded a lock it did not create or verify (`contBroken`), never passed a verify on another
generation's matching mtime (`crossMatch`), and renamed in the tick of its last verify
(`lateRename`) never commits after its lock was removed in an earlier tick. -/
theorem fresh_of_conditions [Inhabited P] (pr : Params P) (hs : pr.variant.skipOwnershipCheck = false)
    (hn : pr.variant.noRenewBeforeCommit = false) {c : CState P} (hr : Reachable pr c) (p : P)
    (hp : pr.role p = .RLean) (h1 : c.contBroken p = false) (h2 : c.crossMatch p = false)
    (h3 : c.lateRename p = false) : c.bad p .StaleCommit = false := by
  have key : ∀ c, Reachable pr c → Coupled pr c ∧ FreshInv c p := by
    intro c hr
    induction hr with
    | init => exact ⟨coupled_init pr, freshInv_init p⟩
    | step l _ hst ih =>
      exact ⟨coupled_step pr _ _ l ih.1 hst, fresh_step pr hs hn p hp _ _ l ih.1 ih.2 hst⟩
  exact (key c hr).2.fresh ⟨h1, h2, h3⟩

/-- `fresh_of_conditions` for LeanPi's production client, `lockStep .real .auth`. -/
theorem fresh_of_conditions_production [Inhabited P] (pr : Params P) (hv : pr.variant = .real)
    {c : CState P} (hr : Reachable pr c) (p : P) (hp : pr.role p = .RLean)
    (h1 : c.contBroken p = false) (h2 : c.crossMatch p = false) (h3 : c.lateRename p = false) :
    c.bad p .StaleCommit = false :=
  fresh_of_conditions pr (by simp [hv, LockVariant.real]) (by simp [hv, LockVariant.real]) hr p hp
    h1 h2 h3

-- ledger: K11 passing
/-- info: 'AuthLockKernel.fresh_of_conditions_production' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms AuthLockKernel.fresh_of_conditions_production

/-! ## K11: LeanPi next to Pi's refresher, replayed

Four processes: 0 runs LeanPi; 1 runs LeanPi or Pi's refresher; 2 runs Pi's refresher (or Pi's
writer, unused); 3 is a starting Pi (`RSync`). Each schedule ends with LeanPi's `rename`. -/

/-- A run with these roles for processes 0 to 3. -/
def mix (r1 r2 : RoleT) (maxPause : Nat) (v : LockVariant := .real) : Params (Fin 4) :=
  { procs := [0, 1, 2, 3], role := fun p => if p = 0 then .RLean else if p = 1 then r1
      else if p = 2 then r2 else .RSync,
    MaxPause := maxPause, MaxGap := 0, variant := v }

/-- Pi's refresher 2 takes the lock and sends its request. -/
def piSends (p : Fin 4) : List (Label (Fin 4)) := [.start p, .mkdir p, .probe p, .check1 p, .read p, .send p]

/-- The starting Pi finds the lock stale, removes it, takes, reads and releases its own. -/
def syncTakesOver : List (Label (Fin 4)) :=
  [.start 3, .mkdir 3, .stat1 3, .clock1 3, .rmStale 3, .mkdir 3, .probe 3, .read 3, .release 3]

/-- LeanPi takes the lock, renews, sends its request and polls, touching at the third poll. -/
def leanPrepares : List (Label (Fin 4)) :=
  [.start 0, .mkdir 0, .record 0, .startClock 0, .verify0 0, .sample 0, .read 0, .send 0, .poll 0,
    .sample 0, .tick, .poll 0, .sample 0, .tick, .poll 0, .sample 0]

/-- LeanPi's response, staging, renew before `rename`, and `rename`. -/
def leanCommits : List (Label (Fin 4)) :=
  [.respond 0, .stage 0, .preVerify 0, .sample 0, .rename 0]

/-- Two LeanPi processes, Pi's refresher and a starting Pi, no stall. Pi's refresher loses its
lock to the starting Pi after 11 s, and its unchecked release removes LeanPi's lock; LeanPi's touch
hits LeanPi 1's new lock, LeanPi records it, and commits on it a tick later. -/
def twoLean : List (Label (Fin 4)) :=
  piSends 2 ++ List.replicate 11 .tick ++ syncTakesOver ++ leanPrepares ++
    [.abort 2, .release 2, .start 1, .mkdir 1, .record 1, .startClock 1, .touch 0, .recordTouch 0,
      .verify0 1, .relStat 1, .tick] ++ leanCommits

/-- LeanPi, two Pi refreshers and a starting Pi, no stall. Refresher 2's release removes LeanPi's
lock before LeanPi records it; refresher 1 takes a new lock, which LeanPi records and commits on. -/
def twoRefreshers : List (Label (Fin 4)) :=
  piSends 2 ++ List.replicate 11 .tick ++ syncTakesOver ++
    [.start 0, .mkdir 0, .abort 2, .release 2] ++ piSends 1 ++
    [.record 0, .startClock 0, .verify0 0, .sample 0, .read 0, .send 0, .poll 0, .sample 0, .tick] ++
    leanCommits

/-- Two LeanPi processes and a starting Pi, no Pi refresher. LeanPi stalls 9 s just before a touch;
the starting Pi finds its lock 11 s old and takes it over; LeanPi's touch hits LeanPi 1's lock. -/
def nineTicks : List (Label (Fin 4)) :=
  leanPrepares ++ List.replicate 9 .tick ++ syncTakesOver ++
    [.start 1, .mkdir 1, .record 1, .startClock 1, .touch 0, .recordTouch 0, .verify0 1, .relStat 1,
      .tick, .respond 0, .stage 0, .preVerify 0, .sample 0, .touch 0, .recordTouch 0, .rename 0]

/-- Both of LeanPi's breaches, and which of the conditions of `fresh_of_conditions` broke. -/
def breached (c : CState (Fin 4)) : Bool :=
  c.bad 0 .CommitOwned && c.bad 0 .StaleCommit

-- K11: in each mix, LeanPi commits without its lock and after the lock was removed in an earlier
-- tick. In each, LeanPi recorded a lock it did not create or verify: `contBroken`.
-- ledger: K11 failing
#guard (run (mix .RLean .RRefresher 0) init twoLean).any fun c => breached c && c.contBroken 0
-- ledger: K11 failing
#guard (run (mix .RRefresher .RRefresher 0) init twoRefreshers).any fun c => breached c && c.contBroken 0
-- ledger: K11 failing
#guard (run (mix .RLean .RWriter 9) init nineTicks).any fun c => breached c && c.contBroken 0 &&
  c.late 0 == 9

/-- LeanPi takes the lock, renews, refreshes and commits; Pi's refresher then does the same. -/
def bothCommit : List (Label (Fin 4)) :=
  [.start 0, .mkdir 0, .record 0, .startClock 0, .verify0 0, .sample 0, .read 0, .send 0, .poll 0,
    .sample 0] ++ leanCommits ++ [.relStat 0, .relRm 0] ++ piSends 2 ++
    [.respond 2, .check2 2, .write 2, .release 2]

-- Canary: next to Pi's refresher, LeanPi commits with every condition holding and no breach,
-- and both spend different token versions.
-- ledger: K11 canary
#guard (run (mix .RLean .RRefresher 0) init bothCommit).any fun c =>
  c.committed 0 && c.committed 2 && !c.bad 0 .StaleCommit && !c.bad 0 .CommitOwned &&
  !c.contBroken 0 && !c.crossMatch 0 && !c.lateRename 0 && !c.bad 2 .RefreshReuse && c.stA == 2

/-- LeanPi polls; Pi's refresher, having lost its lock to the starting Pi, releases LeanPi's lock;
a tick later LeanPi renews before `rename` and commits in that tick. -/
def lostBeforeVerify : List (Label (Fin 4)) :=
  piSends 2 ++ List.replicate 11 .tick ++ syncTakesOver ++
    [.start 0, .mkdir 0, .record 0, .startClock 0, .verify0 0, .sample 0, .read 0, .send 0, .poll 0,
      .sample 0, .abort 2, .release 2, .tick] ++ leanCommits

-- Mutant: without the ownership check, the renew before `rename` passes on a removed lock, and
-- LeanPi commits stale with every condition of `fresh_of_conditions` holding. Production gives up.
-- ledger: K11 mutant
#guard (run (mix .RWriter .RRefresher 0 { skipOwnershipCheck := true }) init lostBeforeVerify).any
    (fun c => c.bad 0 .StaleCommit && !c.contBroken 0 && !c.crossMatch 0 && !c.lateRename 0) &&
  (run (mix .RWriter .RRefresher 0) init lostBeforeVerify).isNone

end AuthLockKernel
