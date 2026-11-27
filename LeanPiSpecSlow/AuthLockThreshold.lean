module

public import Veil

/-!
# Stall thresholds for the auth.json lock model

Slow checks, built only on request with `lake build LeanPiSpecSlow` (about 35 minutes). The model is
`LeanPiSpec/AuthLock.lean`'s, copied verbatim, because a Veil module cannot be reopened from
another file. A `#guard` at the end of this file fails the build if the copy differs.

Each run has LeanPi, Pi's startup reader and Pi's login/logout writer, and lets one process
stall for at most `MaxPause` seconds in total. These explicit-state checks assume no collision
between reachable states' 64-bit hashes after truncation to Veil's 63-bit fingerprints.
-/

veil module AuthLockThreshold

-- BEGIN MODEL. `LeanPiSpecSlow/AuthLockThreshold.lean` holds a verbatim copy of everything up to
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
-- LeanPi mutations, for the teeth runs.
immutable individual leanVerify : Bool
immutable individual leanPreRenew : Bool
immutable individual leanTouch : Bool
-- Invariant groups and reachability canaries.
immutable individual checkPi : Bool
immutable individual checkLeanLock : Bool
immutable individual checkLeanFresh : Bool
immutable individual checkLeanData : Bool
immutable individual canary : Nat

function pc : proc → PC
function tpc : proc → TPC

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
  pc p := Want
}

/- mkdir the lock directory (`lockfile.js:29`, `Auth.lean:430`). `Mkdir0` is Pi's retry with
`stale: 0` after it removed a stale lock or found it gone (`lockfile.js:61,78`). -/
action Mkdir (p : proc) {
  require pc p = Want ∨ pc p = Mkdir0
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
    if p = leanPi then
      pc p := Record
    else
      pc p := Probe
}

/- The stat after EEXIST (`lockfile.js:56-69`, `Auth.lean:435-437`). -/
action Stat1 (p : proc) {
  require pc p = Stat1
  if lockOn then
    obs p := true
    obsGen p := lockGen
    obsStale p := decide (lockAge > (if p = piSync then 10 else 30))
    if p = leanPi then
      pc p := Stat2
    else
      if obsStale p then
        pc p := RmStale
      else
        pc p := Want
  else
    if p = leanPi then
      pc p := Want
    else
      pc p := Mkdir0
}

/- LeanPi's second stat: the mtime must still equal the first stat's (`Auth.lean:437`). -/
action Stat2 (p : proc) {
  require pc p = Stat2
  if obsStale p ∧ lockOn ∧ obs p then
    pc p := RmStale
  else
    pc p := Want
}

/- Remove a lock judged stale (`lockfile.js:73,90`, `Auth.lean:438`). -/
action RmStale (p : proc) {
  require pc p = RmStale
  if lockOn then
    if lockGen ≠ obsGen p then
      bad p TakeoverObserved := true
    if p = piSync then
      syncTookOver := true
    RemoveLock
  if p = leanPi then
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

/- LeanPi records the lock's mtime, then samples the clock in StartClock (`Auth.lean:452-453`). -/
action Record (p : proc) {
  require pc p = Record
  recMatch p := lockOn
  recTick p := lockOn && lockProbe
  pc p := StartClock
}

action StartClock (p : proc) {
  require pc p = StartClock
  sinceSample p := 0
  pc p := Verify0
}

/- LeanPi's first `renew`, before the action (`Auth.lean:467`). -/
action Verify0 (p : proc) {
  require pc p = Verify0
  if leanVerify ∧ ¬ (lockOn ∧ recMatch p) then
    pc p := RelStat
  else
    pc p := Sample0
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
    pc p := RelStat
  else
    pc p := Release
}

/- LeanPi's `renew` on an HTTP poll (`OAuth.lean:135`): verify, then touch if 2 s have passed. -/
action Poll (p : proc) {
  require pc p = Http
  require p = leanPi
  if leanVerify ∧ ¬ (lockOn ∧ recMatch p) then
    pc p := RelStat
  else
    pc p := HSample
}

/- All three renewals sample `now` after verifying. On the touch branch, no renewal can read
`lastRenewed` again before this one returns, so count from the sample immediately. Ticks during
Touch and RecordTouch count towards the next renewal (`Auth.lean:460-464`). -/
action Sample (p : proc) {
  require pc p = Sample0 ∨ pc p = HSample ∨ pc p = PSample
  if leanTouch ∧ sinceSample p ≥ 2 then
    sinceSample p := 0
    pc p := if pc p = Sample0 then Touch0 else if pc p = HSample then HTouch else PTouch
  else
    if pc p = HSample then
      polled p := true
      pc p := Http
    else
      pc p := if pc p = Sample0 then PC_EnumClass.Read else Rename
}

/- `touch -cm` changes whatever directory is at the lock path (`Auth.lean:462`). -/
action Touch (p : proc) {
  require pc p = Touch0 ∨ pc p = HTouch ∨ pc p = PTouch
  if lockOn then
    NewMtime
  pc p := if pc p = Touch0 then Rec0 else if pc p = HTouch then HRec else PRec
}

/- LeanPi records the mtime after `touch`, with no compare (`Auth.lean:463`). -/
action RecordTouch (p : proc) {
  require pc p = Rec0 ∨ pc p = HRec ∨ pc p = PRec
  recMatch p := lockOn
  recTick p := lockOn && lockProbe
  if pc p = HRec then
    polled p := true
    pc p := Http
  else
    pc p := if pc p = Rec0 then PC_EnumClass.Read else Rename
}

/- LeanPi stages the new file (`Auth.lean:571-588`); the model takes its byte check to pass. -/
action Stage (p : proc) {
  require pc p = Stage
  if leanPreRenew then
    pc p := PreVerify
  else
    pc p := Rename
}

/- LeanPi's `renew` before `rename` (`Auth.lean:590`). -/
action PreVerify (p : proc) {
  require pc p = PreVerify
  if leanVerify ∧ ¬ (lockOn ∧ recMatch p) then
    pc p := RelStat
  else
    pc p := PSample
}

action Rename (p : proc) {
  require pc p = Rename
  Commit p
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

/- LeanPi's release compares the mtime first (`Auth.lean:471`). -/
action RelStat (p : proc) {
  require pc p = RelStat
  if lockOn ∧ recMatch p then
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

-- One process may stall for 8 s in total: every invariant holds.
/-- info: ✅ No violation (explored 5495363 states) -/
#guard_msgs in
#model_check interpreted {}
  { withWriter := true, withRefresher := false, withLean := true,
    MaxPause := 8, leanVerify := true, leanPreRenew := true,
    leanTouch := true, checkPi := true, checkLeanLock := true,
    checkLeanFresh := true, checkLeanData := true, canary := 0 }

-- 9 s: LeanPi's lock invariants fail.
/-- error: ❌ Violation: safety_failure (violates: lean_ -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { withWriter := true, withRefresher := false, withLean := true,
    MaxPause := 9, leanVerify := true, leanPreRenew := true,
    leanTouch := true, checkPi := false, checkLeanLock := true,
    checkLeanFresh := false, checkLeanData := false, canary := 0 }

-- 9 s: LeanPi's data invariants fail.
/-- error: ❌ Violation: safety_failure (violates: lean_ -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { withWriter := true, withRefresher := false, withLean := true,
    MaxPause := 9, leanVerify := true, leanPreRenew := true,
    leanTouch := true, checkPi := false, checkLeanLock := false,
    checkLeanFresh := false, checkLeanData := true, canary := 0 }

-- 9 s: freshness still holds; LeanPi loses the lock in the tick it commits.
/-- info: ✅ No violation (explored 7190531 states) -/
#guard_msgs in
#model_check interpreted {}
  { withWriter := true, withRefresher := false, withLean := true,
    MaxPause := 9, leanVerify := true, leanPreRenew := true,
    leanTouch := true, checkPi := false, checkLeanLock := false,
    checkLeanFresh := true, checkLeanData := false, canary := 0 }

-- 10 s: freshness fails.
/-- error: ❌ Violation: safety_failure (violates: lean_fresh_commit) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { withWriter := true, withRefresher := false, withLean := true,
    MaxPause := 10, leanVerify := true, leanPreRenew := true,
    leanTouch := true, checkPi := false, checkLeanLock := false,
    checkLeanFresh := true, checkLeanData := false, canary := 0 }

end AuthLockThreshold

/-- The text between the model markers of a spec file. -/
def modelText (file : String) : String :=
  ((file.splitOn "-- BEGIN MODEL").getD 1 "").splitOn "-- END MODEL" |>.headD ""

-- The copy above is still verbatim.
#guard modelText (include_str "../LeanPiSpec/AuthLock.lean") ==
  modelText (include_str "AuthLockThreshold.lean")
#guard (modelText (include_str "AuthLockThreshold.lean")).length > 10000
