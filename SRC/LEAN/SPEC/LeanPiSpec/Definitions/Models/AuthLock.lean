import Veil
import SPEC.LeanPiSpec.Definitions.Models.LockModel

/-!
# The auth.json lock shared by Pi and LeanPi

Pi and LeanPi guard `auth.json` with the same lock: the directory `auth.json.lock`, taken with
`mkdir` and judged stale by its modification time. This module models both programs' lock code and
checks which invariants each mix of processes can break. These explicit-state checks assume that
distinct reachable states have distinct fingerprints after Veil truncates their 64-bit hashes to
63 bits.
`sh scripts/fv-check.sh` audits the production sources. The two spec builds run the lock checks.

## Code modelled

- Pi 1.6.0 (1.5.2 is the same here): `dist/core/auth-storage.js` (`withLock` from line 63,
  `acquireLockAsync` from 82, `withLockAsync` from 124) and `proper-lockfile` 4.1.2
  (`lib/lockfile.js`: `acquireLock` from 25, `updateLock` from 99, `lock` from 205, `unlock` from
  268; `lib/mtime-precision.js`).
- LeanPi: the lock kernel `SRC/LEAN/CODE/LeanPi/Lock.lean` (`lockStep` with `LockConfig.auth`). Every LeanPi
  action below passes what it observes to `lockStep` and takes LeanPi's next step from the effect
  it returns, so the model runs LeanPi's own decisions. The shell that carries out the effects is
  `SRC/LEAN/CODE/LeanPi/Auth.lean` (`acquire`, `withLock`, and the `commit` gate before `rename` in
  `writeEntries`), with the HTTP poll in `SRC/LEAN/CODE/LeanPi/OAuth.lean` (`requestTokens`) that calls
  `renew`; `scripts/fv-check.sh` pins those spans by checksum.

Pi's actions cite the lines they follow and are kept in step with Pi's code by hand. The teeth
runs below are variants of LeanPi's kernel (`LockVariant`), not edits to the model.

## Model

- **Processes.** Each runs one locked operation.
  - `piSync`: a starting Pi. Its `reload` takes the synchronous lock (10 s stale, no updates), reads
    and releases. It never writes.
  - `piWriter`: a Pi login or logout of provider B. Asynchronous lock (30 s stale, mtime updated
    every 15 s), in-place write.
  - `piRefresher`: a Pi OAuth refresh of provider A. The same lock, with the HTTP request inside it.
  - `leanPi`: a LeanPi OAuth refresh of provider A. `mkdir`; a lock older than 30 s is removed
    after a second stat. LeanPi records the mtime and samples the clock, then calls `renew` before
    the action, on each HTTP poll and before `rename`. Each call verifies the mtime, samples the
    clock and touches if at least 2 s have elapsed since the saved sample. A touch saves the
    pre-touch sample for the next call. Release compares the mtime first.
- **Check, then act.** Each step that checks the lock and each step that acts on the lock path is
  its own action: stat then `rmdir`, verify then `touch` then record, verify then `rename`, Pi's
  update timer's stat then `utimes`. One exception: Pi's mtime probe after `mkdir` (`utimes`, then
  `stat`) is a single action.
- **Time.** One tick is one second. A process must take its next step before the clock moves,
  except while it waits for the lock or for an HTTP response. LeanPi polls at least once a second
  during HTTP, and Pi's update timer fires 15 s after the last update. Both refreshes set a 15 s
  HTTP timeout (LeanPi in `requestTokens`; Pi with `AbortSignal.timeout`,
  `DEFAULT_OAUTH_REFRESH_TIMEOUT_MS` in `@earendil-works/pi-ai`'s `dist/auth/resolve.js`), and the
  model accepts a successful response only while the HTTP age is below 15 ticks, including time
  spent renewing during a poll. LeanPi polls, checks the deadline and then reads. The model allows
  a response without a poll in the same tick.
- **Stalls.** In a run with `MaxPause = k`, one process may be late by at most `k` ticks in total.
- **Retries.** A process may retry the lock any number of times while the clock does not move;
  Pi's retry limits are not modelled. `termination false` reports a state with no successor, a
  frozen clock, as an error.
- **mtimes.** Pi's probe sets the next whole second plus 5 ms, so two probes in the same second
  give the same mtime. Every other mtime is unique. This assumes millisecond mtimes and that the
  probe runs: `proper-lockfile` caches the precision on its file-system adapter, and an adapter
  that has probed before only stats. The sync lock gets a fresh adapter on every call.
- **auth.json.** The version of providers A and B. A refresh token counts as spent when the
  refresh response arrives.
- **Ghost state.** Lock generations, and flags that record each invariant's first breach.

## Invariants

Each is kept per process; the runs choose which group is checked.
- Lock: a commit happens while holding the current lock; a release removes only the releaser's
  lock; a stale takeover removes only the lock it saw as stale.
- Freshness (LeanPi): LeanPi never commits after its lock was removed in an earlier tick.
- Data: two refreshes never both succeed with the same refresh token; a stored version never goes
  back; a commit keeps the other provider's entry.

The mixed-refresh data check covers token reuse by either refresher. In the other runs only one
refresher is active, so reuse is vacuous.

## Results

Each run below, and in `SRC/LEAN/SPEC/LeanPiSpec/SECONDARY_SPECS/Slow/AuthLockThreshold.lean`, is pinned with `#guard_msgs`, so the
build fails if a result changes. A failing run pins only that some invariant of the checked group
fails; the schedules described below are read from the counterexamples. Canary runs show that
commits by LeanPi, Pi's writer and Pi's refresher are reachable, and that a starting Pi removes a
lock after observing a stale lock.

1. **Pi alone, with no stall, breaks one of its own invariants.** In the counterexample, a starting
   Pi (10 s stale) removes the lock of a refresh that has held it for 11 s, because Pi updates the
   lock's mtime only every 15 s, and the refresh then writes `auth.json` without the lock.
2. **LeanPi with Pi's startup reader and writer, no stall:** every invariant holds.
3. **LeanPi next to Pi's refresher, no stall:** LeanPi's freshness holds. Its lock invariants and the
   shared token-reuse check can each be violated. In both counterexamples, Pi's refresher had first lost its
   lock as in run 1. Pi's unchecked release then removed LeanPi's lock in one run, and both
   refreshers spent the same token in the other.
4. **Teeth.** Without LeanPi's ownership check, or without its `renew` before `rename`, freshness
   fails in run 3. Without `touch`, freshness still holds: touching keeps the lock, it does not make
   a commit safe.
5. **Stall thresholds** (slow; `lake build LeanPiSpecSlow`), with LeanPi, Pi's startup reader and
   Pi's writer, in ticks: with one process late by 8 ticks in total, every invariant holds. At 9, a
   lock invariant and a data invariant of LeanPi fail; freshness holds at 9 and fails at 10. In the
   counterexamples at 9, a starting Pi removes LeanPi's lock while LeanPi releases it, or between
   LeanPi's last verify and its `rename`, and Pi's writer's entry is overwritten.

   These are whole ticks, not a real-time bound. Suppose a poll finds the lock's mtime already
   2.1 s old after a quick previous touch. A stall of 7.95 s before the next touch lets a
   starting Pi see an mtime older than 10 s and remove the lock.

   LeanPi accepts this risk (`DESIGN.md`, known parity tradeoffs). Once a starting Pi has seen a
   stale mtime, it calls `rmdir` without checking again, so a later touch or check by LeanPi cannot
   prevent the removal.

## Not modelled

- Pi's in-place write is one step here; readers that see a half-written file are not modelled.
- `auth.json` exists from the start, so Pi's unlocked `ensureFileExists` is not modelled.
- A refresh token that the server spent while the client dropped the response: after a network
  failure, or when LeanPi aborts because a poll found its lock lost. The new token is then lost,
  and a later refresh can fail if the server invalidated the stored token.
- LeanPi's byte check of its edited `auth.json` failing. LeanPi then keeps the new entry only in a
  recovery file and releases the lock without writing `auth.json`.
- Pi's exit handler that removes held locks, and more than one operation per process.
- Pi's refresher and Pi's writer in the same run as LeanPi: four processes are too many states.
-/

veil module AuthLock

-- BEGIN MODEL. `SRC/LEAN/SPEC/LeanPiSpec/SECONDARY_SPECS/Slow/AuthLockThreshold.lean` holds a verbatim copy of everything up to
-- the end marker below, and its build checks that the copy is still verbatim.

set_option maxRecDepth 4000

/- The processes. Each runs one locked operation.
* `piSync`: a starting Pi process. Its `reload` takes `proper-lockfile`'s sync lock (10 s stale),
  reads auth.json and releases. It never writes.
* `piWriter`: a Pi login or logout. Async lock (30 s stale, 15 s update), writes provider B.
* `piRefresher`: a Pi OAuth refresh of provider A. Async lock, HTTP inside the lock.
* `leanPi`: a LeanPi OAuth refresh of provider A. -/
enum proc = {piSync, piWriter, piRefresher, leanPi}

enum PC = {Idle, Want, Stat1, Stat2, RmStale, Mkdir0, Probe, ProbeFail, Record, StartClock,
  Verify0, Sample0, Touch0, Rec0, Check1, Read, Send, Http, HSample, HTouch, HRec, Stage,
  PreVerify, PSample, PTouch, PRec, Rename, Check2,
  Write, Release, RelStat, RelRm, Done}

/- Pi's update timer: off, waiting for its next tick, or between its stat and its `utimes`. -/
enum TPC = {TOff, TWait, TUtimes}

enum Breach = {CommitOwned, StaleCommit, ReleaseOwn, TakeoverObserved, RefreshReuse, Monotone,
  Sibling}

-- Run selection.
immutable individual withWriter : Bool
immutable individual withRefresher : Bool
immutable individual withLean : Bool
immutable individual MaxPause : Nat
-- The variant of LeanPi's lock client: production, or a mutant for the teeth runs.
immutable individual lockVariant : LeanPi.Lock.LockVariant
-- Invariant groups and reachability canaries.
immutable individual checkPi : Bool
immutable individual checkLeanLock : Bool
immutable individual checkLeanFresh : Bool
immutable individual checkLeanData : Bool
immutable individual canary : Nat

function pc : proc → PC
function tpc : proc → TPC
-- LeanPi's lock client (`LeanPi.Lock`); `lockStep` decides LeanPi's next `pc`.
individual lk : LeanPi.Lock.LockClient

-- The lock directory.
individual lockOn : Bool
individual lockAge : Nat
individual lockProbe : Bool
individual gen : Nat
individual lockGen : Nat

-- Per-process view of the lock.
function myGen : proc → Nat
relation recMatch : proc → Bool
relation recTick : proc → Bool
relation obs : proc → Bool
function obsGen : proc → Nat
relation obsStale : proc → Bool
relation comp : proc → Bool
relation lost : proc → Bool
relation lostOld : proc → Bool

-- Timers.
-- At most one process stalls in a run, for at most `MaxPause` ticks in total.
individual stalled : Bool
individual staller : proc
individual stallUsed : Nat
function sinceUpd : proc → Nat
function httpAge : proc → Nat
function sinceSample : proc → Nat
relation polled : proc → Bool

-- auth.json: the stored version of each provider, and each process's snapshot.
individual stA : Nat
individual stB : Nat
function snapA : proc → Nat
function snapB : proc → Nat
individual consumedA0 : Bool

-- Ghost observations.
relation bad : proc → Breach → Bool
relation committed : proc → Bool
individual syncTookOver : Bool

#gen_state

ghost relation active (p : proc) :=
  (p = piWriter → withWriter = true) ∧ (p = piRefresher → withRefresher = true) ∧
  (p = leanPi → withLean = true)

ghost relation piAsync (p : proc) := p = piWriter ∨ p = piRefresher

ghost relation refresher (p : proc) := p = piRefresher ∨ p = leanPi

ghost relation instant (p : proc) :=
  pc p ≠ Idle ∧ pc p ≠ Want ∧ pc p ≠ Done ∧ pc p ≠ Http

/- `p` has something it must do before the clock moves; ticking anyway uses its stall budget. -/
ghost relation overdue (p : proc) :=
  instant p ∨ tpc p = TUtimes ∨ (tpc p = TWait ∧ sinceUpd p ≥ 15) ∨
  (pc p = Http ∧ (httpAge p ≥ 15 ∨ (p = leanPi ∧ ¬ polled p)))

after_init {
  pc P := Idle
  tpc P := TOff
  lk := LeanPi.Lock.LockClient.init
  lockOn := false
  lockAge := 0
  lockProbe := false
  gen := 0
  lockGen := 0
  myGen P := 0
  recMatch P := false
  recTick P := false
  obs P := false
  obsGen P := 0
  obsStale P := false
  comp P := false
  lost P := false
  lostOld P := false
  stalled := false
  staller := piSync
  stallUsed := 0
  sinceUpd P := 0
  httpAge P := 0
  sinceSample P := 0
  polled P := false
  stA := 0
  stB := 0
  snapA P := 0
  snapB P := 0
  consumedA0 := false
  bad P I := false
  committed P := false
  syncTookOver := false
}

/- A fresh, unique mtime: mkdir, LeanPi's `touch`, or Pi's update `utimes`. -/
procedure NewMtime {
  lockAge := 0
  lockProbe := false
  recMatch Q := false
  obs Q := false
}

procedure RemoveLock {
  lost Q := lost Q || decide (myGen Q = lockGen)
  lockOn := false
  lockAge := 0
  lockProbe := false
  recMatch Q := false
  obs Q := false
}

procedure Commit (p : proc) {
  if ¬ (lockOn ∧ lockGen = myGen p) then
    bad p CommitOwned := true
  if lostOld p then
    bad p StaleCommit := true
  let newA := if refresher p then snapA p + 1 else snapA p
  let newB := if p = piWriter then snapB p + 1 else snapB p
  if newA < stA ∨ newB < stB then
    bad p Monotone := true
  if (refresher p ∧ newB ≠ stB) ∨ (p = piWriter ∧ newA ≠ stA) then
    bad p Sibling := true
  stA := newA
  stB := newB
  committed p := true
}

procedure Advance {
  lockAge := if lockOn then min (lockAge + 1) 31 else 0
  lockProbe := false
  recTick P := false
  sinceUpd P := if tpc P = TWait then min (sinceUpd P + 1) 15 else sinceUpd P
  httpAge P := if pc P = Http ∨ pc P = HSample ∨ pc P = HTouch ∨ pc P = HRec then
    min (httpAge P + 1) 15 else httpAge P
  sinceSample P := min (sinceSample P + 1) 2
  polled P := false
  lostOld P := lost P
}

-- The clock moves while every process has done what it must do first.
action Tick {
  require ∀ p, ¬ overdue p
  Advance
}

-- The clock moves while `p`, the run's only staller, is overdue: a pause of `p`.
action StallTick (p : proc) {
  require overdue p
  require ∀ q, q ≠ p → ¬ overdue q
  require ¬ stalled ∨ staller = p
  require stallUsed < MaxPause
  stalled := true
  staller := p
  stallUsed := stallUsed + 1
  Advance
}

action Start (p : proc) {
  require pc p = Idle
  require active p
  if p = leanPi then
    let r := LockModel.authStep lockVariant lk .begin
    lk := r.1
    if r.2 = LeanPi.Lock.LockEffect.mkdir then
      pc p := Want
  else
    pc p := Want
}

/- mkdir the lock directory (`lockfile.js:29`; LeanPi: `acquire`, kernel phase `mkdir`). `Mkdir0` is Pi's retry with
`stale: 0` after it removed a stale lock or found it gone (`lockfile.js:61,78`). -/
action Mkdir (p : proc) {
  require pc p = Want ∨ pc p = Mkdir0
  if p = leanPi then
    let r := LockModel.authStep lockVariant lk (.mkdirResult (!lockOn))
    lk := r.1
    if ¬ lockOn then
      gen := gen + 1
      lockOn := true
      lockGen := gen
      myGen p := gen
      NewMtime
    if r.2 = LeanPi.Lock.LockEffect.record then
      pc p := Record
    else
      pc p := Stat1
  else
    if lockOn then
      if pc p = Mkdir0 then
        pc p := Want
      else
        pc p := Stat1
    else
      gen := gen + 1
      lockOn := true
      lockGen := gen
      myGen p := gen
      NewMtime
      pc p := Probe
}

/- The stat after EEXIST (`lockfile.js:56-69`; LeanPi: `acquire`, kernel phase `stat`, which
retries at once unless the lock is stale). -/
action Stat1 (p : proc) {
  require pc p = Stat1
  if lockOn then
    obs p := true
    obsGen p := lockGen
    obsStale p := decide (lockAge > (if p = piSync then 10 else 30))
  if p = leanPi then
    let r1 := LockModel.authStep lockVariant lk (.statResult lockOn (lockAge * 1000))
    let r2 := if r1.2 = LeanPi.Lock.LockEffect.wait then LockModel.authStep lockVariant r1.1 (.waited false) else r1
    lk := r2.1
    if r2.2 = LeanPi.Lock.LockEffect.stat2 then
      pc p := Stat2
    else
      pc p := Want
  else
    if lockOn then
      if obsStale p then
        pc p := RmStale
      else
        pc p := Want
    else
      pc p := Mkdir0
}

/- LeanPi's second stat of a stale lock: the mtime must still equal the first stat's (kernel phase
`stat2`). -/
action Stat2 (p : proc) {
  require pc p = Stat2
  let r1 := LockModel.authStep lockVariant lk (.stat2Result (lockOn && obs p))
  let r2 := if r1.2 = LeanPi.Lock.LockEffect.wait then LockModel.authStep lockVariant r1.1 (.waited false) else r1
  lk := r2.1
  if r2.2 = LeanPi.Lock.LockEffect.removeStale then
    pc p := RmStale
  else
    pc p := Want
}

/- Remove a lock judged stale (`lockfile.js:73,90`; LeanPi: kernel phase `removeStale`). -/
action RmStale (p : proc) {
  require pc p = RmStale
  if lockOn then
    if lockGen ≠ obsGen p then
      bad p TakeoverObserved := true
    if p = piSync then
      syncTookOver := true
    RemoveLock
  if p = leanPi then
    let r := LockModel.authStep lockVariant lk .removed
    lk := r.1
    if r.2 = LeanPi.Lock.LockEffect.mkdir then
      pc p := Want
  else
    pc p := Mkdir0
}

/- Pi's mtime probe after mkdir: `utimes` to the next whole second plus 5 ms, then stat
(`mtime-precision.js:20-28`). Two probes in the same second give the same mtime. -/
action Probe (p : proc) {
  require pc p = Probe
  if lockOn then
    lockAge := 0
    lockProbe := true
    recMatch Q := recTick Q
    obs Q := false
    recMatch p := true
    recTick p := true
    if piAsync p then
      tpc p := TWait
      sinceUpd p := 0
      pc p := Check1
    else
      pc p := Read
  else
    pc p := ProbeFail
}

/- A failed probe removes the lock path without a check (`lockfile.js:37`). -/
action ProbeFail (p : proc) {
  require pc p = ProbeFail
  if lockOn then
    if lockGen ≠ myGen p then
      bad p ReleaseOwn := true
    RemoveLock
  pc p := Done
}

/- LeanPi records the lock's mtime, then samples the clock in StartClock (`withLock`; kernel
phases `record` and `startClock`). -/
action Record (p : proc) {
  require pc p = Record
  recMatch p := lockOn
  recTick p := lockOn && lockProbe
  let r := LockModel.authStep lockVariant lk .recorded
  lk := r.1
  if r.2 = LeanPi.Lock.LockEffect.startClock then
    pc p := StartClock
}

action StartClock (p : proc) {
  require pc p = StartClock
  sinceSample p := 0
  let r := LockModel.authStep lockVariant lk .clockStarted
  lk := r.1
  if r.2 = LeanPi.Lock.LockEffect.verify then
    pc p := Verify0
}

/- LeanPi's first renew, before the action (`withLock`; kernel phase `verify`). -/
action Verify0 (p : proc) {
  require pc p = Verify0
  let r := LockModel.authStep lockVariant lk (.verifyResult (lockOn && recMatch p))
  lk := r.1
  if r.2 = LeanPi.Lock.LockEffect.sample then
    pc p := Sample0
  else
    pc p := RelStat
}

/- Pi's compromised check before the read (`auth-storage.js:141`). -/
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
  if p = piSync then
    pc p := Release
  else
    if p = piWriter then
      pc p := Check2
    else
      -- A refresher refreshes only the expired token, version 0; otherwise it writes nothing.
      if snapA p = 0 then
        pc p := Send
      else
        if p = leanPi then
          let r := LockModel.authStep lockVariant lk .finish
          lk := r.1
          if r.2 = LeanPi.Lock.LockEffect.releaseStat then
            pc p := RelStat
        else
          pc p := Release
}

/- The refresh request starts. -/
action Send (p : proc) {
  require pc p = Send
  httpAge p := 0
  polled p := false
  pc p := Http
}

/- The refresh succeeds within the 15 s limit: the server has spent refresh token 0. A request
that fails spends nothing; a response lost after the server spent the token is a network
failure, not a lock failure, and is not modelled. -/
action Respond (p : proc) {
  require pc p = Http
  require httpAge p < 15
  if consumedA0 then
    bad p RefreshReuse := true
  consumedA0 := true
  if p = leanPi then
    pc p := Stage
  else
    pc p := Check2
}

/- The request fails or times out; nothing is written. -/
action Abort (p : proc) {
  require pc p = Http
  if p = leanPi then
    let r := LockModel.authStep lockVariant lk .finish
    lk := r.1
    if r.2 = LeanPi.Lock.LockEffect.releaseStat then
      pc p := RelStat
  else
    pc p := Release
}

/- LeanPi's `renew` on an HTTP poll (`requestTokens` in `OAuth.lean`): verify, then touch if 2 s
have passed. -/
action Poll (p : proc) {
  require pc p = Http
  require p = leanPi
  let r1 := LockModel.authStep lockVariant lk .renew
  let r2 := if r1.2 = LeanPi.Lock.LockEffect.verify then LockModel.authStep lockVariant r1.1 (.verifyResult (lockOn && recMatch p)) else r1
  lk := r2.1
  if r2.2 = LeanPi.Lock.LockEffect.sample then
    pc p := HSample
  else
    pc p := RelStat
}

/- All three renewals sample `now` after verifying. On the touch branch, no renewal can read
`lastRenewed` again before this one returns, so count from the sample immediately. Ticks during
Touch and RecordTouch count towards the next renewal (kernel phase `sample`). -/
action Sample (p : proc) {
  require pc p = Sample0 ∨ pc p = HSample ∨ pc p = PSample
  let r := LockModel.authStep lockVariant lk (.sampleResult (sinceSample p * 1000))
  lk := r.1
  if r.2 = LeanPi.Lock.LockEffect.touch then
    sinceSample p := 0
    pc p := if pc p = Sample0 then Touch0 else if pc p = HSample then HTouch else PTouch
  else
    if pc p = PSample ∧ r.2 = LeanPi.Lock.LockEffect.commit then
      pc p := Rename
    else
      if pc p = HSample ∧ r.2 = LeanPi.Lock.LockEffect.runAction then
        polled p := true
        pc p := Http
      else
        if pc p = Sample0 ∧ r.2 = LeanPi.Lock.LockEffect.runAction then
          pc p := PC_EnumClass.Read
        else
          pc p := RelStat
}

/- `touch -cm` changes whatever directory is at the lock path (kernel phase `touch`). -/
action Touch (p : proc) {
  require pc p = Touch0 ∨ pc p = HTouch ∨ pc p = PTouch
  if lockOn then
    NewMtime
  let r := LockModel.authStep lockVariant lk .touched
  lk := r.1
  if r.2 = LeanPi.Lock.LockEffect.recordTouch then
    pc p := if pc p = Touch0 then Rec0 else if pc p = HTouch then HRec else PRec
}

/- LeanPi records the mtime after `touch`, with no compare (kernel phase `recordTouch`). -/
action RecordTouch (p : proc) {
  require pc p = Rec0 ∨ pc p = HRec ∨ pc p = PRec
  recMatch p := lockOn
  recTick p := lockOn && lockProbe
  let r := LockModel.authStep lockVariant lk .touchRecorded
  lk := r.1
  if pc p = PRec ∧ r.2 = LeanPi.Lock.LockEffect.commit then
    pc p := Rename
  else
    if pc p = HRec ∧ r.2 = LeanPi.Lock.LockEffect.runAction then
      polled p := true
      pc p := Http
    else
      if pc p = Rec0 ∧ r.2 = LeanPi.Lock.LockEffect.runAction then
        pc p := PC_EnumClass.Read
      else
        pc p := RelStat
}

/- LeanPi stages the new file and asks to commit (`writeEntries`); the model takes its byte check
to pass. -/
action Stage (p : proc) {
  require pc p = Stage
  let r := LockModel.authStep lockVariant lk .commitRequested
  lk := r.1
  if r.2 = LeanPi.Lock.LockEffect.verify then
    pc p := PreVerify
  else
    if r.2 = LeanPi.Lock.LockEffect.commit then
      pc p := Rename
    else
      pc p := RelStat
}

/- LeanPi's renew before `rename` (the `commit` gate; kernel phase `verify` before `commit`). -/
action PreVerify (p : proc) {
  require pc p = PreVerify
  let r := LockModel.authStep lockVariant lk (.verifyResult (lockOn && recMatch p))
  lk := r.1
  if r.2 = LeanPi.Lock.LockEffect.sample then
    pc p := PSample
  else
    pc p := RelStat
}

action Rename (p : proc) {
  require pc p = Rename
  Commit p
  let r := LockModel.authStep lockVariant lk .finish
  lk := r.1
  if r.2 = LeanPi.Lock.LockEffect.releaseStat then
    pc p := RelStat
}

/- Pi's compromised check after the refresh (`auth-storage.js:145`). -/
action Check2 (p : proc) {
  require pc p = Check2
  if comp p then
    pc p := Release
  else
    pc p := Write
}

/- Pi writes auth.json in place (`auth-storage.js:148`). -/
action Write (p : proc) {
  require pc p = Write
  Commit p
  pc p := Release
}

/- Pi's release: rmdir with no ownership check, unless the lock was flagged compromised
(`lockfile.js:255-261,288-292`). A pending `utimes` still lands (`lockfile.js:143-148`). -/
action Release (p : proc) {
  require pc p = Release
  if ¬ comp p then
    if lockOn then
      if lockGen ≠ myGen p then
        bad p ReleaseOwn := true
      RemoveLock
  if tpc p = TWait then
    tpc p := TOff
  pc p := Done
}

/- LeanPi's release compares the mtime first (`withLock`; kernel phase `releaseStat`). -/
action RelStat (p : proc) {
  require pc p = RelStat
  let r := LockModel.authStep lockVariant lk (.releaseResult (lockOn && recMatch p))
  lk := r.1
  if r.2 = LeanPi.Lock.LockEffect.releaseRemove then
    pc p := RelRm
  else
    pc p := Done
}

action RelRm (p : proc) {
  require pc p = RelRm
  if lockOn then
    if lockGen ≠ myGen p then
      bad p ReleaseOwn := true
    RemoveLock
  let r := LockModel.authStep lockVariant lk .releaseRemoved
  lk := r.1
  if r.2 = LeanPi.Lock.LockEffect.done then
    pc p := Done
}

/- Pi's update timer: stat, then compare with the recorded mtime (`lockfile.js:114-138`). -/
action TimerStat (p : proc) {
  require tpc p = TWait
  require sinceUpd p ≥ 15
  if lockOn ∧ recMatch p then
    tpc p := TUtimes
  else
    comp p := true
    tpc p := TOff
}

/- Pi's update `utimes`, then `lock.mtime := mtime` with no re-stat (`lockfile.js:141-167`). -/
action TimerUtimes (p : proc) {
  require tpc p = TUtimes
  if lockOn then
    NewMtime
    if pc p ≠ Done then
      recMatch p := true
      sinceUpd p := 0
      tpc p := TWait
    else
      tpc p := TOff
  else
    if pc p ≠ Done then
      comp p := true
    tpc p := TOff
}

-- Pi's invariants, one per property, over its three processes.
invariant [pi_commit_owned] checkPi → ∀ p, p ≠ leanPi → ¬ bad p CommitOwned
invariant [pi_release_own] checkPi → ∀ p, p ≠ leanPi → ¬ bad p ReleaseOwn
invariant [pi_takeover_observed] checkPi → ∀ p, p ≠ leanPi → ¬ bad p TakeoverObserved
invariant [pi_no_refresh_reuse] checkPi → ∀ p, p ≠ leanPi → ¬ bad p RefreshReuse
invariant [pi_monotone] checkPi → ∀ p, p ≠ leanPi → ¬ bad p Monotone
invariant [pi_sibling] checkPi → ∀ p, p ≠ leanPi → ¬ bad p Sibling

-- LeanPi's invariants.
invariant [lean_commit_owned] checkLeanLock → ¬ bad leanPi CommitOwned
invariant [lean_release_own] checkLeanLock → ¬ bad leanPi ReleaseOwn
invariant [lean_takeover_observed] checkLeanLock → ¬ bad leanPi TakeoverObserved
invariant [lean_fresh_commit] checkLeanFresh → ¬ bad leanPi StaleCommit
invariant [no_refresh_reuse] checkLeanData → ∀ p, refresher p → ¬ bad p RefreshReuse
invariant [lean_monotone] checkLeanData → ¬ bad leanPi Monotone
invariant [lean_sibling] checkLeanData → ¬ bad leanPi Sibling

-- Reachability canaries: each run with `canary := n` must report a violation of canary n.
invariant [canary_lean_commits] canary = 1 → ¬ committed leanPi
invariant [canary_sync_takes_over] canary = 2 → ¬ syncTookOver
invariant [canary_refresher_commits] canary = 3 → ¬ committed piRefresher
invariant [canary_writer_commits] canary = 4 → ¬ committed piWriter

-- A state with no successor is a deadlock: the clock froze.
termination false

#gen_spec

-- END MODEL

-- Run 1, Pi only (startup reader, writer, refresher), no stall: Pi breaks its own lock.
/-- error: ❌ Violation: safety_failure (violates: pi_ -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { withWriter := true, withRefresher := true, withLean := false,
    MaxPause := 0, lockVariant := LeanPi.Lock.LockVariant.real, checkPi := true, checkLeanLock := false,
    checkLeanFresh := false, checkLeanData := false, canary := 0 }

-- Canary for run 1: Pi's startup reader takes over a stale lock.
/-- error: ❌ Violation: safety_failure (violates: canary_sync_takes_over) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { withWriter := true, withRefresher := true, withLean := false,
    MaxPause := 0, lockVariant := LeanPi.Lock.LockVariant.real, checkPi := false, checkLeanLock := false,
    checkLeanFresh := false, checkLeanData := false, canary := 2 }

-- Run 2, LeanPi with Pi's startup reader and writer, no stall: every invariant holds.
-- ledger: K1 verdict
/-- info: ✅ No violation (explored 100096 states) -/
#guard_msgs in
#model_check interpreted {}
  { withWriter := true, withRefresher := false, withLean := true,
    MaxPause := 0, lockVariant := LeanPi.Lock.LockVariant.real, checkPi := true, checkLeanLock := true,
    checkLeanFresh := true, checkLeanData := true, canary := 0 }

-- Canaries for run 2: LeanPi and Pi's writer both commit.
-- ledger: K1 canary
/-- error: ❌ Violation: safety_failure (violates: canary_lean_commits) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { withWriter := true, withRefresher := false, withLean := true,
    MaxPause := 0, lockVariant := LeanPi.Lock.LockVariant.real, checkPi := false, checkLeanLock := false,
    checkLeanFresh := false, checkLeanData := false, canary := 1 }


/-- error: ❌ Violation: safety_failure (violates: canary_writer_commits) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { withWriter := true, withRefresher := false, withLean := true,
    MaxPause := 0, lockVariant := LeanPi.Lock.LockVariant.real, checkPi := false, checkLeanLock := false,
    checkLeanFresh := false, checkLeanData := false, canary := 4 }

-- Run 3, LeanPi next to Pi's refresher, no stall: freshness holds.
-- ledger: K1 verdict
/-- info: ✅ No violation (explored 774782 states) -/
#guard_msgs in
#model_check interpreted {}
  { withWriter := false, withRefresher := true, withLean := true,
    MaxPause := 0, lockVariant := LeanPi.Lock.LockVariant.real, checkPi := false, checkLeanLock := false,
    checkLeanFresh := true, checkLeanData := false, canary := 0 }

-- Run 3, lock invariants: broken once Pi's refresher has lost its lock.
/-- error: ❌ Violation: safety_failure (violates: lean_ -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { withWriter := false, withRefresher := true, withLean := true,
    MaxPause := 0, lockVariant := LeanPi.Lock.LockVariant.real, checkPi := false, checkLeanLock := true,
    checkLeanFresh := false, checkLeanData := false, canary := 0 }

-- Run 3, data invariants: both refreshers can succeed with the same token.
/-- error: ❌ Violation: safety_failure (violates: no_refresh_reuse) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { withWriter := false, withRefresher := true, withLean := true,
    MaxPause := 0, lockVariant := LeanPi.Lock.LockVariant.real, checkPi := false, checkLeanLock := false,
    checkLeanFresh := false, checkLeanData := true, canary := 0 }

-- Canary for run 3: Pi's refresher commits.
/-- error: ❌ Violation: safety_failure (violates: canary_refresher_commits) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { withWriter := false, withRefresher := true, withLean := true,
    MaxPause := 0, lockVariant := LeanPi.Lock.LockVariant.real, checkPi := false, checkLeanLock := false,
    checkLeanFresh := false, checkLeanData := false, canary := 3 }

-- Teeth: without the ownership check, freshness fails in run 3.
-- ledger: K1 mutant
/-- error: ❌ Violation: safety_failure (violates: lean_fresh_commit) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { withWriter := false, withRefresher := true, withLean := true,
    MaxPause := 0, lockVariant := { skipOwnershipCheck := true }, checkPi := false, checkLeanLock := false,
    checkLeanFresh := true, checkLeanData := false, canary := 0 }

-- Teeth: without the renew before `rename`, freshness fails in run 3.
/-- error: ❌ Violation: safety_failure (violates: lean_fresh_commit) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { withWriter := false, withRefresher := true, withLean := true,
    MaxPause := 0, lockVariant := { noRenewBeforeCommit := true }, checkPi := false, checkLeanLock := false,
    checkLeanFresh := true, checkLeanData := false, canary := 0 }

-- Without `touch`, freshness still holds in run 3: touching keeps the lock, it does not make
-- commits safe.
/-- info: ✅ No violation (explored 877641 states) -/
#guard_msgs in
#model_check interpreted {}
  { withWriter := false, withRefresher := true, withLean := true,
    MaxPause := 0, lockVariant := { noTouch := true }, checkPi := false, checkLeanLock := false,
    checkLeanFresh := true, checkLeanData := false, canary := 0 }

end AuthLock

/-- The text between the model markers of a spec file. -/
private def modelText (file : String) : String :=
  ((file.splitOn "-- BEGIN MODEL").getD 1 "").splitOn "-- END MODEL" |>.headD ""

-- `SRC/LEAN/SPEC/LeanPiSpec/SECONDARY_SPECS/Slow/AuthLockThreshold.lean` still holds a verbatim copy of the model. Lake does not
-- rebuild a module when a file it reads with `include_str` changes, so each file checks the copy
-- when it is rebuilt.
#guard modelText (include_str "AuthLock.lean") ==
  modelText (include_str "../../SECONDARY_SPECS/Slow/AuthLockThreshold.lean")
#guard (modelText (include_str "AuthLock.lean")).length > 10000
