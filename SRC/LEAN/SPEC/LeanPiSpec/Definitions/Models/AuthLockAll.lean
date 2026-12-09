module

public import Veil

/-!
# The auth.json lock, for any number of processes and operations

The abstract model behind row K10 of `FV-LEDGER.md`: any number of LeanPi refreshers, Pi
startup readers and Pi writers (`type proc`, each with an immutable `role`), each running any
number of locked operations. Pi's refresher is a role of the model, but the assumption
`no_pi_refresher` leaves it out: next to it, LeanPi's lock and freshness can fail (row K11).
`#check_invariants` proves the clauses below with `veil.smt.trust false`, and
`reachable_invariants` turns them into one theorem about every reachable state.
`SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/AuthLockSystem.lean` defines the system in which each LeanPi process runs its own
`LockClient` through `LeanPi.Lock.lockStep .real .auth` and replays the failing mixes;
`SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockRefines.lean` proves the refinement.

## Code modelled

The same as `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/AuthLock.lean`: Pi 1.5.2's `dist/core/auth-storage.js` (`withLock` from
line 63, `acquireLockAsync` from 82, `withLockAsync` from 124) and `proper-lockfile` 4.1.2 as
bundled with Pi (`dist/bundle/chunks/chunk-4KSTFUIK.js`: `acquireLock`, `updateLock`, `unlock`,
`mtime-precision`); LeanPi's `Auth.withLock`, `writeEntries` and `OAuth.requestTokens`, with the
kernel's decisions abstracted to the branches it can take.

## Model

- **Time.** One clock, `now`, in whole seconds. The lock's mtime is `mtimeAt`, so its age is
  `now - mtimeAt`; LeanPi's last clock sample, a request's start and Pi's last mtime update are
  timestamps too. Pi's sync lock is stale after 10 s, the async lock and LeanPi's after 30 s.
- **Holds and stalls.** A hold runs from a successful `mkdir` through the end of its release.
  The clock moves only while each process in a hold that is overdue (it must step before the
  clock moves) has been late for fewer than `MaxPause` ticks in that hold, and charges it one
  tick; a holder that is not overdue, such as LeanPi polling its request on time, is not
  charged. A process with no hold may be late without limit, except between a stat that finds a
  lock (`Stat1`) and the clock read that judges its age (`Clock1`): at most `MaxGap` ticks.
  `MaxPause + MaxGap ≤ 8` is an assumption: with LeanPi's 2 s renew, a lock a process saw is at
  most 10 s old when it reads the clock, and no starting Pi removes it.
- **Start.** No lock, and an `auth.json` that holds both providers. Pi writers write only
  provider B; each refresh stores a new token version. Pi's async file-system adapter probes the
  mtime precision on its first acquisition and only stats the lock on later ones (`cached`); each
  Pi process starts with a cold adapter. A stat that finds no lock reads no clock and is not
  charged to `MaxGap`.
- **Ownership.** `owns p`: the lock at the path was created by `p`'s current operation; the ghost
  `holder` names that process.
- **auth.json.** The version of providers A and B. A refresher (LeanPi or Pi) refreshes A from the
  version it read; the server spends that version's refresh token when the response arrives
  (`spent`). A successful spend is published before unlock: lost responses and a failed byte
  check of LeanPi's staged file are not modelled (as in `AuthLock`).

## Properties

- `lean_commit_owned`, `lean_release_own`: LeanPi commits only while the lock is its own and
  removes only its own lock.
- `dead_paths`, `not_stale`: from a lock path with no lock, no process judges a lock stale or
  reaches a stale removal, so no stale takeover happens and `lean_takeover_observed` holds
  because LeanPi never removes a lock as stale.
- `lean_fresh_commit`: LeanPi never commits after its lock was removed in an earlier tick.
- `no_refresh_reuse`, `monotone`, `sibling`: no refresh token is spent twice, a stored version
  never goes back, and a commit keeps the other provider's entry.
-/

set_option veil.smt.trust false

veil module AuthLockAll

-- The initializer assigns every field; elaborating it takes more than the default depth.
set_option maxRecDepth 4000

type proc

enum Role = {RSync, RWriter, RRefresher, RLean}

enum PC = {Idle, Want, Stat1, Clock1, Stat2, RmStale, Mkdir0, Probe, ProbeFail, Record, StartClock,
  Verify0, Sample0, Touch0, Rec0, Check1, Read, Send, Http, HSample, HTouch, HRec, Stage,
  PreVerify, PSample, PTouch, PRec, Rename, Check2, Write, Release, RelStat, RelRm}

/- Pi's update timer: off, waiting for its next tick, or between its stat and its `utimes`. -/
enum TPC = {TOff, TWait, TUtimes}

enum Breach = {CommitOwned, StaleCommit, ReleaseOwn, TakeoverObserved, RefreshReuse, Monotone,
  Sibling}

immutable function role : proc → Role
immutable individual MaxPause : Nat
immutable individual MaxGap : Nat

individual now : Nat
function pc : proc → PC
function tpc : proc → TPC

-- The lock directory.
individual lockOn : Bool
individual mtimeAt : Nat
-- The current mtime was written by Pi's probe in the current tick (`mtimeAt = now`).
individual lockProbe : Bool
relation owns : proc → Bool
individual holder : proc

-- Each process's view of the lock.
relation recMatch : proc → Bool
-- `now + 1` if the process recorded a probe mtime in the current tick, else 0.
function recTickAt : proc → Nat
relation obs : proc → Bool
relation obsSame : proc → Bool
relation obsStale : proc → Bool
-- A process's last stat: whether it found a lock and that lock's mtime; `gap p` counts the ticks
-- until the process reads the clock to judge it (`Clock1`).
relation seenOn : proc → Bool
function seenAt : proc → Nat
function gap : proc → Nat
-- Pi's async file-system adapter has cached the mtime precision: its later acquisitions only
-- stat the new lock (`mtime-precision`'s `probe`, `chunk-4KSTFUIK.js:3`).
relation cached : proc → Bool
relation comp : proc → Bool
relation lost : proc → Bool
function lostAt : proc → Nat

-- Timers.
function late : proc → Nat
function sampleAt : proc → Nat
function httpAt : proc → Nat
function updAt : proc → Nat
-- `now + 1` if LeanPi polled in the current tick, else 0.
function pollAt : proc → Nat

-- auth.json and each process's snapshot.
individual stA : Nat
individual stB : Nat
function snapA : proc → Nat
function snapB : proc → Nat
relation spent : Nat → Bool

-- Ghost observations.
relation bad : proc → Breach → Bool
relation committed : proc → Bool

#gen_state

assumption [stall_bound] MaxPause + MaxGap ≤ 8
assumption [no_pi_refresher] role P ≠ Role_EnumClass.RRefresher

ghost relation isLean (p : proc) := role p = Role_EnumClass.RLean
ghost relation isSync (p : proc) := role p = Role_EnumClass.RSync
ghost relation isWriter (p : proc) := role p = Role_EnumClass.RWriter
ghost relation isRefresher (p : proc) :=
  role p = Role_EnumClass.RLean ∨ role p = Role_EnumClass.RRefresher
ghost relation piAsync (p : proc) :=
  role p = Role_EnumClass.RWriter ∨ role p = Role_EnumClass.RRefresher

/- `p` must take its next step before the clock moves, except while it waits for the lock or for
an HTTP response. -/
ghost relation instant (p : proc) :=
  pc p ≠ PC_EnumClass.Idle ∧ pc p ≠ PC_EnumClass.Want ∧ pc p ≠ PC_EnumClass.Http

ghost relation overdue (p : proc) :=
  instant p ∨ tpc p = TPC_EnumClass.TUtimes ∨
  (tpc p = TPC_EnumClass.TWait ∧ now ≥ updAt p + 15) ∨
  (pc p = PC_EnumClass.Http ∧ (now ≥ httpAt p + 15 ∨ (isLean p ∧ pollAt p ≠ now + 1)))

/- From a successful `mkdir` through the end of the release. -/
ghost relation holding (p : proc) :=
  pc p ≠ PC_EnumClass.Idle ∧ pc p ≠ PC_EnumClass.Want ∧ pc p ≠ PC_EnumClass.Stat1 ∧
  pc p ≠ PC_EnumClass.Clock1 ∧ pc p ≠ PC_EnumClass.Stat2 ∧ pc p ≠ PC_EnumClass.RmStale ∧
  pc p ≠ PC_EnumClass.Mkdir0

after_init {
  now := 0
  pc P := Idle
  tpc P := TOff
  lockOn := false
  mtimeAt := 0
  lockProbe := false
  owns P := false
  holder := default
  recMatch P := false
  recTickAt P := 0
  obs P := false
  obsSame P := false
  obsStale P := false
  seenOn P := false
  seenAt P := 0
  gap P := 0
  cached P := false
  comp P := false
  lost P := false
  lostAt P := 0
  late P := 0
  sampleAt P := 0
  httpAt P := 0
  updAt P := 0
  pollAt P := 0
  stA := 0
  stB := 0
  snapA P := 0
  snapB P := 0
  spent V := false
  bad P B := false
  committed P := false
}

/- A fresh mtime: `mkdir`, LeanPi's `touch`, or Pi's update `utimes`. -/
procedure NewMtime {
  mtimeAt := now
  lockProbe := false
  recMatch Q := false
  obs Q := false
}

procedure CreateLock (p : proc) {
  lockOn := true
  owns Q := decide (Q = p)
  holder := p
  obsSame Q := false
  late p := 0
  NewMtime
}

procedure RemoveLock {
  lostAt Q := if owns Q ∧ ¬ lost Q then now else lostAt Q
  lost Q := lost Q || owns Q
  lockOn := false
  owns Q := false
  obsSame Q := false
  lockProbe := false
  recMatch Q := false
  obs Q := false
}

procedure Commit (p : proc) {
  if ¬ owns p then
    bad p CommitOwned := true
  if lost p ∧ lostAt p < now then
    bad p StaleCommit := true
  let newA := if isRefresher p then snapA p + 1 else snapA p
  let newB := if isWriter p then snapB p + 1 else snapB p
  if newA < stA ∨ newB < stB then
    bad p Monotone := true
  if (isRefresher p ∧ newB ≠ stB) ∨ (isWriter p ∧ newA ≠ stA) then
    bad p Sibling := true
  stA := newA
  stB := newB
  committed p := true
}

-- The clock moves; each process in a hold that is overdue is charged one tick.
action Tick {
  require ∀ p, holding p ∧ overdue p → late p < MaxPause
  require ∀ p, pc p = Clock1 ∧ seenOn p → gap p < MaxGap
  late P := if holding P ∧ overdue P then late P + 1 else late P
  gap P := if pc P = Clock1 ∧ seenOn P then gap P + 1 else gap P
  now := now + 1
  lockProbe := false
}

action Start (p : proc) {
  require pc p = Idle
  require tpc p = TOff
  owns p := false
  lost p := false
  comp p := false
  pc p := Want
}

/- `mkdir` (`acquireLock`; LeanPi: kernel phase `mkdir`). `Mkdir0` is Pi's retry with `stale: 0`
after it removed a stale lock or found it gone. -/
action Mkdir (p : proc) {
  require pc p = Want ∨ pc p = Mkdir0
  if isLean p then
    if lockOn then
      pc p := Stat1
    else
      CreateLock p
      pc p := Record
  else
    if lockOn then
      if pc p = Mkdir0 then
        pc p := Want
      else
        pc p := Stat1
    else
      CreateLock p
      pc p := Probe
}

/- The stat after `EEXIST` (Pi: `fs.stat` in `acquireLock`; LeanPi: kernel phase `stat`). The
process keeps what it saw. -/
action Stat1 (p : proc) {
  require pc p = Stat1
  if lockOn then
    obs p := true
    obsSame p := true
  seenOn p := lockOn
  seenAt p := mtimeAt
  gap p := 0
  pc p := Clock1
}

/- The clock read that judges the seen lock (Pi: `isLockStale`'s `Date.now()`; LeanPi: the age
its shell passes to the kernel). A lock seen older than the threshold is stale; LeanPi then stats
it again, Pi removes whatever lock is at the path. -/
action Clock1 (p : proc) {
  require pc p = Clock1
  if seenOn p then
    obsStale p := decide (now > seenAt p + (if isSync p then 10 else 30))
  if isLean p then
    if seenOn p ∧ now > seenAt p + 30 then
      pc p := Stat2
    else
      pc p := Want
  else
    if seenOn p then
      if obsStale p then
        pc p := RmStale
      else
        pc p := Want
    else
      pc p := Mkdir0
}

/- LeanPi's second stat of a stale lock (kernel phase `stat2`). -/
action Stat2 (p : proc) {
  require pc p = Stat2
  if lockOn ∧ obs p then
    pc p := RmStale
  else
    pc p := Want
}

/- Remove a lock judged stale (`removeLock`; LeanPi: kernel phase `removeStale`). -/
action RmStale (p : proc) {
  require pc p = RmStale
  if lockOn then
    if ¬ obsSame p then
      bad p TakeoverObserved := true
    RemoveLock
  if isLean p then
    pc p := Want
  else
    pc p := Mkdir0
}

/- Pi's mtime probe after `mkdir`: `utimes` to the next whole second, then stat. Two probes in the
same second give the same mtime. An async adapter whose precision is cached only stats the lock
and records its mtime; a sync adapter is new for each lock (`createSyncFs`), so it always probes. -/
action Probe (p : proc) {
  require pc p = Probe
  if lockOn then
    if cached p then
      recMatch p := true
      recTickAt p := if lockProbe then now + 1 else 0
    else
      mtimeAt := now
      lockProbe := true
      recMatch Q := decide (recTickAt Q = now + 1)
      obs Q := false
      recMatch p := true
      recTickAt p := now + 1
      cached p := piAsync p
    if piAsync p then
      tpc p := TWait
      updAt p := now
      pc p := Check1
    else
      pc p := Read
  else
    pc p := ProbeFail
}

/- A failed probe removes the lock path without a check. -/
action ProbeFail (p : proc) {
  require pc p = ProbeFail
  if lockOn then
    if ¬ owns p then
      bad p ReleaseOwn := true
    RemoveLock
  pc p := Idle
}

/- LeanPi records the lock's mtime (kernel phase `record`). -/
action Record (p : proc) {
  require pc p = Record
  recMatch p := lockOn
  recTickAt p := if lockOn ∧ lockProbe then now + 1 else 0
  pc p := StartClock
}

action StartClock (p : proc) {
  require pc p = StartClock
  sampleAt p := now
  pc p := Verify0
}

/- LeanPi's first renew, before the action (kernel phase `verify`). -/
action Verify0 (p : proc) {
  require pc p = Verify0
  if lockOn ∧ recMatch p then
    pc p := Sample0
  else
    pc p := RelStat
}

/- Pi's compromised check before the read. -/
action Check1 (p : proc) {
  require pc p = Check1
  if comp p then
    pc p := Release
  else
    pc p := Read
}

action Read (p : proc) {
  require pc p = Read
  snapA p := stA
  snapB p := stB
  if isSync p then
    pc p := Release
  else
    if isWriter p then
      pc p := Check2
    else
      pc p := Send
}

/- The refresh request starts. -/
action Send (p : proc) {
  require pc p = Send
  httpAt p := now
  pollAt p := 0
  pc p := Http
}

/- The refresh succeeds within 15 s: the server spends the refresh token of the version read. -/
action Respond (p : proc) {
  require pc p = Http
  require now < httpAt p + 15
  if spent (snapA p) then
    bad p RefreshReuse := true
  spent (snapA p) := true
  if isLean p then
    pc p := Stage
  else
    pc p := Check2
}

/- The request fails or times out; nothing is written. -/
action Abort (p : proc) {
  require pc p = Http
  if isLean p then
    pc p := RelStat
  else
    pc p := Release
}

/- LeanPi's renew on an HTTP poll: verify (kernel phase `verify`). -/
action Poll (p : proc) {
  require pc p = Http
  require isLean p
  if lockOn ∧ recMatch p then
    pc p := HSample
  else
    pc p := RelStat
}

/- LeanPi samples the clock after a verify, and touches if 2 s have passed (kernel phase
`sample`). -/
action Sample (p : proc) {
  require pc p = Sample0 ∨ pc p = HSample ∨ pc p = PSample
  if now ≥ sampleAt p + 2 then
    sampleAt p := now
    pc p := if pc p = Sample0 then Touch0 else if pc p = HSample then HTouch else PTouch
  else
    if pc p = PSample then
      pc p := Rename
    else
      if pc p = HSample then
        pollAt p := now + 1
        pc p := Http
      else
        pc p := PC_EnumClass.Read
}

/- `touch -cm` changes whatever directory is at the lock path (kernel phase `touch`). -/
action Touch (p : proc) {
  require pc p = Touch0 ∨ pc p = HTouch ∨ pc p = PTouch
  if lockOn then
    NewMtime
  pc p := if pc p = Touch0 then Rec0 else if pc p = HTouch then HRec else PRec
}

/- LeanPi records the mtime after `touch`, with no compare (kernel phase `recordTouch`). -/
action RecordTouch (p : proc) {
  require pc p = Rec0 ∨ pc p = HRec ∨ pc p = PRec
  recMatch p := lockOn
  recTickAt p := if lockOn ∧ lockProbe then now + 1 else 0
  if pc p = PRec then
    pc p := Rename
  else
    if pc p = HRec then
      pollAt p := now + 1
      pc p := Http
    else
      pc p := PC_EnumClass.Read
}

/- LeanPi stages the new file and asks to commit; the commit needs a renew first. -/
action Stage (p : proc) {
  require pc p = Stage
  pc p := PreVerify
}

/- LeanPi's renew before `rename` (kernel phase `verify` before `commit`). -/
action PreVerify (p : proc) {
  require pc p = PreVerify
  if lockOn ∧ recMatch p then
    pc p := PSample
  else
    pc p := RelStat
}

action Rename (p : proc) {
  require pc p = Rename
  Commit p
  pc p := RelStat
}

/- Pi's compromised check after the refresh. -/
action Check2 (p : proc) {
  require pc p = Check2
  if comp p then
    pc p := Release
  else
    pc p := Write
}

/- Pi writes auth.json in place. -/
action Write (p : proc) {
  require pc p = Write
  Commit p
  pc p := Release
}

/- Pi's release: `rmdir` with no ownership check, unless the lock was flagged compromised. -/
action Release (p : proc) {
  require pc p = Release
  if ¬ comp p then
    if lockOn then
      if ¬ owns p then
        bad p ReleaseOwn := true
      RemoveLock
  if tpc p = TWait then
    tpc p := TOff
  pc p := Idle
}

/- LeanPi's release compares the mtime first (kernel phase `releaseStat`). -/
action RelStat (p : proc) {
  require pc p = RelStat
  if lockOn ∧ recMatch p then
    pc p := RelRm
  else
    pc p := Idle
}

action RelRm (p : proc) {
  require pc p = RelRm
  if lockOn then
    if ¬ owns p then
      bad p ReleaseOwn := true
    RemoveLock
  pc p := Idle
}

/- Pi's update timer: stat, then compare with the recorded mtime. -/
action TimerStat (p : proc) {
  require tpc p = TWait
  require now ≥ updAt p + 15
  if lockOn ∧ recMatch p then
    tpc p := TUtimes
  else
    comp p := true
    tpc p := TOff
}

/- Pi's update `utimes`, then `lock.mtime := mtime` with no re-stat. -/
action TimerUtimes (p : proc) {
  require tpc p = TUtimes
  if lockOn then
    NewMtime
    if pc p ≠ Idle then
      recMatch p := true
      updAt p := now
      tpc p := TWait
    else
      tpc p := TOff
  else
    if pc p ≠ Idle then
      comp p := true
    tpc p := TOff
}

-- The properties, for LeanPi and for every refresher.
safety [lean_commit_owned] isLean P → ¬ bad P Breach_EnumClass.CommitOwned
safety [lean_release_own] isLean P → ¬ bad P Breach_EnumClass.ReleaseOwn
safety [lean_takeover_observed] isLean P → ¬ bad P Breach_EnumClass.TakeoverObserved
safety [lean_fresh_commit] isLean P → ¬ bad P Breach_EnumClass.StaleCommit
safety [no_refresh_reuse] ¬ bad P Breach_EnumClass.RefreshReuse
safety [monotone] ¬ bad P Breach_EnumClass.Monotone
safety [sibling] ¬ bad P Breach_EnumClass.Sibling

-- The inductive invariant behind them.
invariant [owns_holder] owns P → lockOn ∧ P = holder
invariant [lock_held] lockOn → owns holder ∧ holding holder
invariant [holding_owns] holding P → owns P
invariant [late_bound] holding P → late P ≤ MaxPause
invariant [dead_paths] pc P ≠ PC_EnumClass.Stat2 ∧ pc P ≠ PC_EnumClass.RmStale ∧
  pc P ≠ PC_EnumClass.ProbeFail
invariant [gap_bound] pc P = PC_EnumClass.Clock1 → gap P ≤ MaxGap
invariant [seen_age] pc P = PC_EnumClass.Clock1 ∧ seenOn P → now ≤ seenAt P + 2 + MaxPause + gap P
invariant [not_stale] ¬ obsStale P
invariant [lean_pcs] isLean P → pc P ≠ PC_EnumClass.Probe ∧ pc P ≠ PC_EnumClass.Check1 ∧
  pc P ≠ PC_EnumClass.Check2 ∧ pc P ≠ PC_EnumClass.Write ∧ pc P ≠ PC_EnumClass.Release ∧
  pc P ≠ PC_EnumClass.Mkdir0
invariant [pi_pcs] ¬ isLean P → pc P ≠ PC_EnumClass.Record ∧ pc P ≠ PC_EnumClass.StartClock ∧
  pc P ≠ PC_EnumClass.Verify0 ∧ pc P ≠ PC_EnumClass.Sample0 ∧ pc P ≠ PC_EnumClass.Touch0 ∧
  pc P ≠ PC_EnumClass.Rec0 ∧ pc P ≠ PC_EnumClass.Send ∧ pc P ≠ PC_EnumClass.Http ∧
  pc P ≠ PC_EnumClass.HSample ∧ pc P ≠ PC_EnumClass.HTouch ∧ pc P ≠ PC_EnumClass.HRec ∧
  pc P ≠ PC_EnumClass.Stage ∧ pc P ≠ PC_EnumClass.PreVerify ∧ pc P ≠ PC_EnumClass.PSample ∧
  pc P ≠ PC_EnumClass.PTouch ∧ pc P ≠ PC_EnumClass.PRec ∧ pc P ≠ PC_EnumClass.Rename ∧
  pc P ≠ PC_EnumClass.RelStat ∧ pc P ≠ PC_EnumClass.RelRm
invariant [sync_pcs] isSync P → pc P ≠ PC_EnumClass.Check1 ∧ pc P ≠ PC_EnumClass.Check2 ∧
  pc P ≠ PC_EnumClass.Write
-- Ages: a Pi hold is charged every tick; LeanPi's lock is touched at least every 2 s.
invariant [age_pi] holding P ∧ ¬ isLean P → now ≤ mtimeAt + late P
invariant [age_lean] holding P ∧ isLean P → now ≤ mtimeAt + 2 + late P
invariant [sample_past] sampleAt P ≤ now
invariant [sample_lag] isLean P ∧ (pc P = PC_EnumClass.Verify0 ∨ pc P = PC_EnumClass.Sample0 ∨
  pc P = PC_EnumClass.Rec0 ∨ pc P = PC_EnumClass.Read ∨ pc P = PC_EnumClass.Send ∨
  pc P = PC_EnumClass.Http ∨ pc P = PC_EnumClass.HSample ∨ pc P = PC_EnumClass.HRec ∨
  pc P = PC_EnumClass.Stage ∨ pc P = PC_EnumClass.PreVerify ∨ pc P = PC_EnumClass.PSample ∨
  pc P = PC_EnumClass.PRec ∨ pc P = PC_EnumClass.Rename) → sampleAt P ≤ mtimeAt + late P
invariant [touched_lag] isLean P ∧ (pc P = PC_EnumClass.Record ∨ pc P = PC_EnumClass.StartClock ∨
  pc P = PC_EnumClass.Rec0 ∨ pc P = PC_EnumClass.HRec ∨ pc P = PC_EnumClass.PRec) →
  now ≤ mtimeAt + late P
invariant [poll_past] pollAt P ≤ now + 1
invariant [poll_fresh] isLean P ∧ pc P = PC_EnumClass.Http ∧ pollAt P = now + 1 →
  now ≤ mtimeAt + 1 + late P
-- Pi's update timer never fires within a hold.
invariant [timer_hold] tpc P = TPC_EnumClass.TWait → holding P ∧ isWriter P ∧ now ≤ updAt P + late P
invariant [no_utimes] tpc P ≠ TPC_EnumClass.TUtimes
invariant [no_comp] ¬ comp P
-- LeanPi's recorded mtime matches its lock outside a touch.
invariant [lean_rec] isLean P ∧ holding P ∧ pc P ≠ PC_EnumClass.Record ∧
  pc P ≠ PC_EnumClass.Rec0 ∧ pc P ≠ PC_EnumClass.HRec ∧ pc P ≠ PC_EnumClass.PRec → recMatch P
-- Data: the holder's snapshot is current; token versions are spent in order.
invariant [snap_current] pc P = PC_EnumClass.Send ∨ pc P = PC_EnumClass.Http ∨
  pc P = PC_EnumClass.HSample ∨ pc P = PC_EnumClass.HTouch ∨ pc P = PC_EnumClass.HRec ∨
  pc P = PC_EnumClass.Stage ∨ pc P = PC_EnumClass.PreVerify ∨ pc P = PC_EnumClass.PSample ∨
  pc P = PC_EnumClass.PTouch ∨ pc P = PC_EnumClass.PRec ∨ pc P = PC_EnumClass.Rename ∨
  pc P = PC_EnumClass.Check2 ∨ pc P = PC_EnumClass.Write → snapA P = stA ∧ snapB P = stB
invariant [spent_below] spent V → V < stA ∨ (V = stA ∧ lockOn ∧
  (pc holder = PC_EnumClass.Stage ∨ pc holder = PC_EnumClass.PreVerify ∨
    pc holder = PC_EnumClass.PSample ∨ pc holder = PC_EnumClass.PTouch ∨
    pc holder = PC_EnumClass.PRec ∨ pc holder = PC_EnumClass.Rename))
invariant [lost_idle] lost P → pc P = PC_EnumClass.Idle
invariant [no_bad] ¬ bad P B

#gen_spec

prove_veil_invariant_goal Tick late_bound using wp by
  obtain ⟨-, -, -, -, -, -, -, hoh, hlh, hho, hlb, -, -, -, -, -, hpi, -, hap, hal, hsp, hsl, htl, hpp, hpf, hth, -, -, -, -, -, -, -⟩ := hinv
  have hd := (PC_EnumClass.distinct (PC := PC))
  have ht := (TPC_EnumClass.distinct (TPC := TPC))
  have hr := (Role_EnumClass.distinct (Role := Role))
  simp only [distinctN_cons, List.mem_cons, List.not_mem_nil] at hd ht hr
  grind

prove_veil_invariant_goal Tick age_pi using wp by
  obtain ⟨-, -, -, -, -, -, -, hoh, hlh, hho, hlb, -, -, -, -, -, hpi, -, hap, hal, hsp, hsl, htl, hpp, hpf, hth, -, -, -, -, -, -, -⟩ := hinv
  have hd := (PC_EnumClass.distinct (PC := PC))
  have ht := (TPC_EnumClass.distinct (TPC := TPC))
  have hr := (Role_EnumClass.distinct (Role := Role))
  simp only [distinctN_cons, List.mem_cons, List.not_mem_nil] at hd ht hr
  grind

prove_veil_invariant_goal Tick age_lean using wp by
  obtain ⟨-, -, -, -, -, -, -, hoh, hlh, hho, hlb, -, -, -, -, -, hpi, -, hap, hal, hsp, hsl, htl, hpp, hpf, hth, -, -, -, -, -, -, -⟩ := hinv
  have hd := (PC_EnumClass.distinct (PC := PC))
  have ht := (TPC_EnumClass.distinct (TPC := TPC))
  have hr := (Role_EnumClass.distinct (Role := Role))
  simp only [distinctN_cons, List.mem_cons, List.not_mem_nil] at hd ht hr
  grind

prove_veil_invariant_goal Tick sample_lag using wp by
  obtain ⟨-, -, -, -, -, -, -, hoh, hlh, hho, hlb, -, -, -, -, -, hpi, -, hap, hal, hsp, hsl, htl, hpp, hpf, hth, -, -, -, -, -, -, -⟩ := hinv
  have hd := (PC_EnumClass.distinct (PC := PC))
  have ht := (TPC_EnumClass.distinct (TPC := TPC))
  have hr := (Role_EnumClass.distinct (Role := Role))
  simp only [distinctN_cons, List.mem_cons, List.not_mem_nil] at hd ht hr
  grind

prove_veil_invariant_goal Tick touched_lag using wp by
  obtain ⟨-, -, -, -, -, -, -, hoh, hlh, hho, hlb, -, -, -, -, -, hpi, -, hap, hal, hsp, hsl, htl, hpp, hpf, hth, -, -, -, -, -, -, -⟩ := hinv
  have hd := (PC_EnumClass.distinct (PC := PC))
  have ht := (TPC_EnumClass.distinct (TPC := TPC))
  have hr := (Role_EnumClass.distinct (Role := Role))
  simp only [distinctN_cons, List.mem_cons, List.not_mem_nil] at hd ht hr
  grind

prove_veil_invariant_goal Tick poll_fresh using wp by
  obtain ⟨-, -, -, -, -, -, -, hoh, hlh, hho, hlb, -, -, -, -, -, hpi, -, hap, hal, hsp, hsl, htl, hpp, hpf, hth, -, -, -, -, -, -, -⟩ := hinv
  have hd := (PC_EnumClass.distinct (PC := PC))
  have ht := (TPC_EnumClass.distinct (TPC := TPC))
  have hr := (Role_EnumClass.distinct (Role := Role))
  simp only [distinctN_cons, List.mem_cons, List.not_mem_nil] at hd ht hr
  grind

prove_veil_invariant_goal Tick timer_hold using wp by
  obtain ⟨-, -, -, -, -, -, -, hoh, hlh, hho, hlb, -, -, -, -, -, hpi, -, hap, hal, hsp, hsl, htl, hpp, hpf, hth, -, -, -, -, -, -, -⟩ := hinv
  have hd := (PC_EnumClass.distinct (PC := PC))
  have ht := (TPC_EnumClass.distinct (TPC := TPC))
  have hr := (Role_EnumClass.distinct (Role := Role))
  simp only [distinctN_cons, List.mem_cons, List.not_mem_nil] at hd ht hr
  grind

#check_invariants

#gen_theorems

end AuthLockAll

/-! ## Every reachable state satisfies every clause

Composed from the verification conditions that `#check_invariants` proved and `#gen_theorems`
added, as in `ConfigLockAll` (decision D31); the clauses at the initial state are proved from the
state the initializer writes. -/

public section

namespace AuthLockAll

open Veil

/-- A verification condition of an action, applied to one of its transitions. -/
theorem vc_step {ρ σ : Type} {m : Mode} {act : VeilM m ρ σ Unit} {assu : ρ → Prop}
    {inv post : SProp ρ σ} (h : act.meetsSpecificationIfSuccessfulAssuming assu inv post)
    {th : ρ} {s s' : σ} (ha : assu th) (hi : inv th s) (ht : act.toTransitionDerived th s s') :
    post th s' := by
  rw [← VeilM.toTransitionDerived_sound] at ht
  exact (Transition.meetsSpecificationIfSuccessful_eq act (fun th st => assu th ∧ inv th st) post).mpr
    h th s s' ⟨ha, hi⟩ ht

open Classical in
/-- All clauses, over the module's own state. -/
abbrev Clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] :=
  Invariants (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)

open Classical in
theorem Tick_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach]
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (Tick.ext : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (Tick_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht,
    vc_step (Tick_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach)) ha hi ht⟩

open Classical in
theorem Start_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (Start.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (Start_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Start_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
theorem Mkdir_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (Mkdir.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (Mkdir_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Mkdir_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
theorem Stat1_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (Stat1.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (Stat1_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat1_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
theorem Clock1_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (Clock1.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (Clock1_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Clock1_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
theorem Stat2_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (Stat2.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (Stat2_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stat2_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
theorem RmStale_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (RmStale.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (RmStale_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RmStale_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
theorem Probe_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (Probe.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (Probe_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Probe_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
theorem ProbeFail_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (ProbeFail.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (ProbeFail_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (ProbeFail_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
theorem Record_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (Record.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (Record_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Record_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
theorem StartClock_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (StartClock.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (StartClock_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (StartClock_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
theorem Verify0_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (Verify0.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (Verify0_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Verify0_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
theorem Check1_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (Check1.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (Check1_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check1_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
theorem Read_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (Read.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (Read_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Read_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
theorem Send_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (Send.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (Send_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Send_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
theorem Respond_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (Respond.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (Respond_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Respond_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
theorem Abort_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (Abort.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (Abort_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Abort_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
theorem Poll_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (Poll.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (Poll_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Poll_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
theorem Sample_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (Sample.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (Sample_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Sample_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
theorem Touch_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (Touch.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (Touch_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Touch_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
theorem RecordTouch_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (RecordTouch.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (RecordTouch_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RecordTouch_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
theorem Stage_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (Stage.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (Stage_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Stage_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
theorem PreVerify_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (PreVerify.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (PreVerify_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (PreVerify_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
theorem Rename_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (Rename.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (Rename_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Rename_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
theorem Check2_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (Check2.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (Check2_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Check2_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
theorem Write_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (Write.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (Write_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Write_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
theorem Release_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (Release.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (Release_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (Release_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
theorem RelStat_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (RelStat.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (RelStat_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelStat_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
theorem RelRm_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (RelRm.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (RelRm_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (RelRm_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
theorem TimerStat_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (TimerStat.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (TimerStat_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerStat_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
theorem TimerUtimes_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] (p : proc)
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ha : Assumptions (Theory proc Role PC TPC Breach) proc Role PC TPC Breach th) (hi : Clauses proc Role PC TPC Breach th s)
    (ht : (TimerUtimes.ext p : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' :=
  ⟨vc_step (TimerUtimes_lean_commit_owned (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_lean_release_own (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_lean_takeover_observed (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_lean_fresh_commit (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_no_refresh_reuse (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_monotone (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_sibling (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_owns_holder (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_lock_held (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_holding_owns (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_late_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_dead_paths (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_gap_bound (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_seen_age (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_not_stale (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_lean_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_pi_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_sync_pcs (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_age_pi (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_age_lean (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_sample_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_sample_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_touched_lag (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_poll_past (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_poll_fresh (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_timer_hold (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_no_utimes (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_no_comp (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_lean_rec (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_snap_current (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_spent_below (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_lost_idle (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht,
    vc_step (TimerUtimes_no_bad (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) proc Role PC TPC Breach (FieldAbstractType proc Role PC TPC Breach) p) ha hi ht⟩

open Classical in
/-- The initializer, from any state, gives a state satisfying every clause. -/
theorem initializer_clauses (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach]
    (th : Theory proc Role PC TPC Breach) (s s' : State (FieldAbstractType proc Role PC TPC Breach))
    (ht : (initializer.ext : VeilM Mode.external (Theory proc Role PC TPC Breach) (State (FieldAbstractType proc Role PC TPC Breach)) Unit).toTransitionDerived th s s') :
    Clauses proc Role PC TPC Breach th s' := by
  rw [initializer.ext.derived_eq] at ht
  simp only [initializer.ext.tr] at ht
  simp only [substateSimp, dsimpFieldRepresentationGet, dsimpFieldRepresentationSet,
    fieldRepresentationSetSimpPost] at ht
  simp only [setIn] at ht
  subst ht
  simp only [Clauses, Invariants, lean_commit_owned, lean_release_own, lean_takeover_observed, lean_fresh_commit, no_refresh_reuse, monotone, sibling, owns_holder, lock_held, holding_owns, late_bound, dead_paths, gap_bound, seen_age, not_stale, lean_pcs, pi_pcs, sync_pcs, age_pi, age_lean, sample_past, sample_lag, touched_lag, poll_past, poll_fresh, timer_hold, no_utimes, no_comp, lean_rec, snap_current, spent_below, lost_idle, no_bad]
  simp only [getFrom, readFrom, id, dsimpFieldRepresentationGet, isLean, isSync, isWriter, holding]
  have hd := (PC_EnumClass.distinct (PC := PC))
  have ht := (TPC_EnumClass.distinct (TPC := TPC))
  simp only [distinctN_cons, List.mem_cons, List.not_mem_nil] at hd ht
  simp_all

open Classical in
/-- Every state that `AuthLockAll`'s transition system reaches satisfies all of its clauses. -/
theorem reachable_invariants (proc Role PC TPC Breach : Type) [Inhabited proc] [Inhabited Role] [Inhabited PC] [Inhabited TPC]
    [Inhabited Breach] [Role_EnumClass Role] [PC_EnumClass PC] [TPC_EnumClass TPC] [Breach_EnumClass Breach] :
    (relationalTransitionSystem proc Role PC TPC Breach).Invariant (Clauses proc Role PC TPC Breach) := by
  apply RelationalTransitionSystem.invariant_of_inductive
  · intro th st ha hinit
    simp only [relationalTransitionSystem, Init] at ha hinit
    rw [← initializer.ext.derived_eq] at hinit
    exact initializer_clauses proc Role PC TPC Breach th _ st hinit
  · intro th s lbl s' ha hi ht
    simp only [relationalTransitionSystem, Next, NextAct] at ha ht
    cases lbl with
  | Tick => exact Tick_clauses proc Role PC TPC Breach th s s' ha hi ht
  | Start p => exact Start_clauses proc Role PC TPC Breach p th s s' ha hi ht
  | Mkdir p => exact Mkdir_clauses proc Role PC TPC Breach p th s s' ha hi ht
  | Stat1 p => exact Stat1_clauses proc Role PC TPC Breach p th s s' ha hi ht
  | Clock1 p => exact Clock1_clauses proc Role PC TPC Breach p th s s' ha hi ht
  | Stat2 p => exact Stat2_clauses proc Role PC TPC Breach p th s s' ha hi ht
  | RmStale p => exact RmStale_clauses proc Role PC TPC Breach p th s s' ha hi ht
  | Probe p => exact Probe_clauses proc Role PC TPC Breach p th s s' ha hi ht
  | ProbeFail p => exact ProbeFail_clauses proc Role PC TPC Breach p th s s' ha hi ht
  | Record p => exact Record_clauses proc Role PC TPC Breach p th s s' ha hi ht
  | StartClock p => exact StartClock_clauses proc Role PC TPC Breach p th s s' ha hi ht
  | Verify0 p => exact Verify0_clauses proc Role PC TPC Breach p th s s' ha hi ht
  | Check1 p => exact Check1_clauses proc Role PC TPC Breach p th s s' ha hi ht
  | Read p => exact Read_clauses proc Role PC TPC Breach p th s s' ha hi ht
  | Send p => exact Send_clauses proc Role PC TPC Breach p th s s' ha hi ht
  | Respond p => exact Respond_clauses proc Role PC TPC Breach p th s s' ha hi ht
  | Abort p => exact Abort_clauses proc Role PC TPC Breach p th s s' ha hi ht
  | Poll p => exact Poll_clauses proc Role PC TPC Breach p th s s' ha hi ht
  | Sample p => exact Sample_clauses proc Role PC TPC Breach p th s s' ha hi ht
  | Touch p => exact Touch_clauses proc Role PC TPC Breach p th s s' ha hi ht
  | RecordTouch p => exact RecordTouch_clauses proc Role PC TPC Breach p th s s' ha hi ht
  | Stage p => exact Stage_clauses proc Role PC TPC Breach p th s s' ha hi ht
  | PreVerify p => exact PreVerify_clauses proc Role PC TPC Breach p th s s' ha hi ht
  | Rename p => exact Rename_clauses proc Role PC TPC Breach p th s s' ha hi ht
  | Check2 p => exact Check2_clauses proc Role PC TPC Breach p th s s' ha hi ht
  | Write p => exact Write_clauses proc Role PC TPC Breach p th s s' ha hi ht
  | Release p => exact Release_clauses proc Role PC TPC Breach p th s s' ha hi ht
  | RelStat p => exact RelStat_clauses proc Role PC TPC Breach p th s s' ha hi ht
  | RelRm p => exact RelRm_clauses proc Role PC TPC Breach p th s s' ha hi ht
  | TimerStat p => exact TimerStat_clauses proc Role PC TPC Breach p th s s' ha hi ht
  | TimerUtimes p => exact TimerUtimes_clauses proc Role PC TPC Breach p th s s' ha hi ht

/-- info: 'AuthLockAll.reachable_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reachable_invariants

end AuthLockAll

end
