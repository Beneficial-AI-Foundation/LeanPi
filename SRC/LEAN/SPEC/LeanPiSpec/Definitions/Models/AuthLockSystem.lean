import SPEC.LeanPiSpec.Definitions.Models.AuthLockAll
import SPEC.LeanPiSpec.Definitions.Models.LockModel

/-!
# The auth.json lock with LeanPi's kernel, for any mix of processes

Rows K10 and K11 of `FV-LEDGER.md`. The system here has any finite number of processes in each of
the four roles of `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/AuthLock.lean`: LeanPi refreshers, Pi startup readers, Pi writers and
Pi refreshers. Each LeanPi process holds its own `LeanPi.Lock.LockClient` and takes every lock
decision from `LockModel.authStep`, that is `LeanPi.Lock.lockStep` with `LockConfig.auth`. Its
other steps are those of the abstract model `AuthLockAll` (`SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/AuthLockAll.lean`), one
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
- `refines` and `safe` (K10, in `SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockRefines.lean`): without Pi's refresher, the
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

end AuthLockKernel
