import Veil
import SPEC.LeanPiSpec.Definitions.Models.LockModel
-- Imported only so that Lake rebuilds this file, and checks the copy, when `ConfigLock.lean` changes.
import SPEC.LeanPiSpec.Definitions.Models.ConfigLock

/-!
# The settings.json and trust.json locks at production's ten attempts

`SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLock.lean`'s runs give each client two attempts (D25): LeanPi two `mkdir` calls,
Pi two outer `lockSync` attempts, each of which may call `mkdir` twice. This file runs the same
model at production's ten, with a 10-tick stall: one run, which `scripts/tlc-check.sh`
also checks with TLC (D40). The model is `ConfigLock`'s, copied verbatim under another name,
because a Veil module cannot be reopened from another file (D41). A `#guard` at the end of this
file fails the build if the copy differs.
-/

veil module ConfigLockTen

set_option maxRecDepth 4000
-- Model checking needs no verification conditions.
set_option veil.deferVCGeneration true

enum proc = {lean, pi}

enum PC = {Idle, Check, Compute, Want, Stat1, Stat2, RmStale, Mkdir0, Probe, ProbeStat, Record, Read, Write,
  Release, RelStat, RelRm, Done, Failed}

-- Run selection.
immutable individual trustFile : Bool
immutable individual startExists : Bool
immutable individual piLockFirst : Bool
immutable individual MaxPause : Nat
immutable individual attempts : Nat
immutable individual lockVariant : LeanPi.Lock.LockVariant
-- Properties and canaries.
immutable individual checkData : Bool
immutable individual checkLock : Bool
immutable individual canary : Nat

function pc : proc → PC
-- LeanPi's lock client; Pi's attempts.
individual lk : LeanPi.Lock.LockClient
individual piTries : Nat

-- The lock directory.
individual lockOn : Bool
individual lockAge : Nat
individual gen : Nat
individual lockGen : Nat
function myGen : proc → Nat
-- The lock seen at a first stat is still there.
relation obs : proc → Bool
-- LeanPi's recorded lock time still matches the lock.
individual leanRec : Bool

-- The file and each writer's snapshot of it.
individual fileExists : Bool
individual fileInit : Option Bool
individual fileLean : Option Bool
individual hasPi : Bool
function snapInit : proc → Option Bool
function snapLean : proc → Option Bool
relation snapPi : proc → Bool
relation read : proc → Bool

-- Stalls.
individual stalled : Bool
individual staller : proc
individual stallUsed : Nat

-- Ghost observations.
relation committed : proc → Bool
individual dataLost : Bool
individual leanNotOwned : Bool
individual leanReleasedOther : Bool
individual tookOver : Bool
individual piOverwrote : Bool

#gen_state

ghost relation instant (p : proc) := pc p ≠ Idle ∧ pc p ≠ Done ∧ pc p ≠ Failed

after_init {
  pc P := Idle
  lk := LeanPi.Lock.LockClient.init
  piTries := 0
  lockOn := false
  lockAge := 0
  gen := 0
  lockGen := 0
  myGen P := 0
  obs P := false
  leanRec := false
  fileExists := startExists
  fileInit := if startExists then some false else none
  fileLean := none
  hasPi := false
  snapInit P := none
  snapLean P := none
  snapPi P := false
  read P := false
  stalled := false
  staller := lean
  stallUsed := 0
  committed P := false
  dataLost := false
  leanNotOwned := false
  leanReleasedOther := false
  tookOver := false
  piOverwrote := false
}

procedure CreateLock (p : proc) {
  gen := gen + 1
  lockOn := true
  lockGen := gen
  lockAge := 0
  myGen p := gen
  obs P := false
  leanRec := false
}

procedure RemoveLock {
  lockOn := false
  lockAge := 0
  obs P := false
  leanRec := false
}

procedure Snapshot (p : proc) {
  snapInit p := fileInit
  snapLean p := fileLean
  snapPi p := hasPi
  read p := true
}

/- Write the snapshot plus the writer's own entry, in place. -/
procedure Commit (p : proc) {
  if fileInit.isSome ∧ snapInit p ≠ fileInit then
    dataLost := true
  if p = lean then
    if hasPi ∧ ¬ snapPi p then
      dataLost := true
    if ¬ (lockOn ∧ lockGen = myGen p) then
      leanNotOwned := true
  else
    if fileLean.isSome ∧ snapLean p ≠ fileLean then
      dataLost := true
      piOverwrote := true
  fileExists := true
  fileInit := snapInit p
  fileLean := if p = lean then some false else snapLean p
  hasPi := snapPi p || decide (p = pi)
  committed p := true
}

procedure Advance {
  lockAge := if lockOn then min (lockAge + 1) 11 else 0
}

-- The clock moves while no process is in the middle of a step.
action Tick {
  require ∀ p, ¬ instant p
  Advance
}

-- The clock moves while `p`, the run's only staller, is in the middle of a step.
action StallTick (p : proc) {
  require instant p
  require ∀ q, q ≠ p → ¬ instant q
  require ¬ stalled ∨ staller = p
  require stallUsed < MaxPause
  stalled := true
  staller := p
  stallUsed := stallUsed + 1
  Advance
}

action Start (p : proc) {
  require pc p = Idle
  if p = lean then
    let r := LockModel.configStep attempts lockVariant lk .begin
    lk := r.1
    if r.2 = LeanPi.Lock.LockEffect.mkdir then
      pc p := Want
  else
    pc p := Check
}

/- Pi's settings writer locks first only if the file exists (`settings-manager.js:156-158`);
its trust writer always locks first. -/
action CheckFile (p : proc) {
  require pc p = Check
  if trustFile ∨ piLockFirst ∨ fileExists then
    pc p := Want
  else
    pc p := Compute
}

/- Pi's settings writer computes its update from no file, before it locks
(`settings-manager.js:159-160`). -/
action ComputeAbsent (p : proc) {
  require pc p = Compute
  snapInit p := none
  snapLean p := none
  snapPi p := false
  read p := true
  pc p := Want
}

/- `mkdir` the lock directory. For Pi, `Mkdir0` is the retry with `stale: 0` after a removal. -/
action Mkdir (p : proc) {
  require pc p = Want ∨ pc p = Mkdir0
  if p = lean then
    let r := LockModel.configStep attempts lockVariant lk (.mkdirResult (!lockOn))
    lk := r.1
    if ¬ lockOn then
      CreateLock p
    if r.2 = LeanPi.Lock.LockEffect.record then
      pc p := Record
    else
      pc p := Stat1
  else
    if lockOn then
      if pc p = Mkdir0 then
        piTries := piTries + 1
        if piTries ≥ attempts then
          pc p := Failed
        else
          pc p := Want
      else
        pc p := Stat1
    else
      CreateLock p
      pc p := Probe
}

action Stat1 (p : proc) {
  require pc p = Stat1
  if lockOn then
    obs p := true
  if p = lean then
    let r1 := LockModel.configStep attempts lockVariant lk (.statResult lockOn (lockAge * 1000))
    let r2 := if r1.2 = LeanPi.Lock.LockEffect.wait then
      LockModel.configStep attempts lockVariant r1.1 (.waited false) else r1
    lk := r2.1
    if r2.2 = LeanPi.Lock.LockEffect.stat2 then
      pc p := Stat2
    else
      if r2.2 = LeanPi.Lock.LockEffect.gaveUp then
        pc p := Failed
      else
        pc p := Want
  else
    if lockOn then
      if lockAge > 10 then
        pc p := RmStale
      else
        piTries := piTries + 1
        if piTries ≥ attempts then
          pc p := Failed
        else
          pc p := Want
    else
      pc p := Mkdir0
}

/- LeanPi's second stat of a stale lock. -/
action Stat2 (p : proc) {
  require pc p = Stat2
  let r1 := LockModel.configStep attempts lockVariant lk (.stat2Result (lockOn && obs p))
  let r2 := if r1.2 = LeanPi.Lock.LockEffect.wait then
    LockModel.configStep attempts lockVariant r1.1 (.waited false) else r1
  lk := r2.1
  if r2.2 = LeanPi.Lock.LockEffect.removeStale then
    pc p := RmStale
  else
    if r2.2 = LeanPi.Lock.LockEffect.gaveUp then
      pc p := Failed
    else
      pc p := Want
}

action RmStale (p : proc) {
  require pc p = RmStale
  if lockOn then
    tookOver := true
    RemoveLock
  if p = lean then
    let r := LockModel.configStep attempts lockVariant lk .removed
    lk := r.1
    if r.2 = LeanPi.Lock.LockEffect.mkdir then
      pc p := Want
    else
      pc p := Failed
  else
    pc p := Mkdir0
}

/- Pi’s sync adapter is fresh for this lock. The probe writes the directory mtime,
invalidating saved comparisons.
See Pi's dist/bundle/chunks/chunk-4KSTFUIK.js:3, proper-lockfile/lib/mtime-precision.js. -/
action ProbeWrite (p : proc) {
  require pc p = Probe
  if lockOn then
    lockAge := 0
    obs Q := false
    leanRec := false
    pc p := ProbeStat
  else
    pc p := Failed
}

/- Pi stats the directory after the probe writes its mtime. -/
action ProbeStat (p : proc) {
  require pc p = ProbeStat
  if lockOn then
    if read p then
      pc p := Write
    else
      pc p := Read
  else
    pc p := Failed
}

/- LeanPi records the lock's time (`withConfigLock`). -/
action Record (p : proc) {
  require pc p = Record
  leanRec := lockOn
  let r := LockModel.configStep attempts lockVariant lk .recorded
  lk := r.1
  if r.2 = LeanPi.Lock.LockEffect.runAction then
    pc p := Read
  else
    pc p := RelStat
}

action Read (p : proc) {
  require pc p = Read
  Snapshot p
  pc p := Write
}

/- The in-place write; for LeanPi the locked action then ends and the release starts. -/
action Write (p : proc) {
  require pc p = Write
  if p = lean then
    let gate := LockModel.configStep attempts lockVariant lk .commitRequested
    lk := gate.1
    if gate.2 = LeanPi.Lock.LockEffect.commit then
      Commit p
    let r := LockModel.configStep attempts lockVariant lk .finish
    lk := r.1
    if r.2 = LeanPi.Lock.LockEffect.releaseStat then
      pc p := RelStat
  else
    Commit p
    pc p := Release
}

/- Pi's release removes the lock without a check. -/
action Release (p : proc) {
  require pc p = Release
  if lockOn then
    RemoveLock
  pc p := Done
}

/- LeanPi's release compares the lock's time first. -/
action RelStat (p : proc) {
  require pc p = RelStat
  let r := LockModel.configStep attempts lockVariant lk (.releaseResult (lockOn && leanRec))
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
      leanReleasedOther := true
    RemoveLock
  let r := LockModel.configStep attempts lockVariant lk .releaseRemoved
  lk := r.1
  if r.2 = LeanPi.Lock.LockEffect.done then
    pc p := Done
}

safety [data_kept] checkData → ¬ dataLost
/- Check the published values after each write, including a Pi write after LeanPi's distrust. -/
safety [distrust_kept] checkData ∧ trustFile →
  (startExists → fileInit = some false) ∧ (committed lean → fileLean = some false)
safety [lean_commit_owned] checkLock → ¬ leanNotOwned
safety [lean_release_own] checkLock → ¬ leanReleasedOther

-- Reachability canaries: a run with `canary := n` must report a violation of canary n.
invariant [canary_both_commit] canary = 1 → ¬ (committed lean ∧ committed pi)
invariant [canary_takeover] canary = 2 → ¬ tookOver
invariant [canary_pi_overwrites] canary = 3 → ¬ piOverwrote

-- Pi changes the mtime between LeanPi's stale stats, or after LeanPi records a replacement lock.
invariant [probe_changes_stat] canary = 4 → ¬ (pc pi = PC_EnumClass.ProbeStat ∧ pc lean = PC_EnumClass.Stat2 ∧ ¬ obs lean)
invariant [probe_changes_record] canary = 5 →
  ¬ (pc pi = PC_EnumClass.ProbeStat ∧ pc lean = PC_EnumClass.Read ∧ lockOn ∧ lockGen = myGen lean ∧ ¬ leanRec)

termination [quiet] (pc lean = Done ∨ pc lean = Failed ∨ pc lean = Idle) ∧
  (pc pi = Done ∨ pc pi = Failed ∨ pc pi = Idle)

#gen_spec

-- Settings present, one process late by 10 ticks in total, ten attempts each: every property
-- holds.
/-- info: ✅ No violation (explored 28047 states) -/
#guard_msgs in
#model_check interpreted {}
  { trustFile := false, startExists := true, piLockFirst := false,
    MaxPause := 10, attempts := 10, lockVariant := LeanPi.Lock.LockVariant.real,
    checkData := true, checkLock := true, canary := 0 }

end ConfigLockTen

/-- The text of a spec file's model: from its `veil module` line to its `#gen_spec`. -/
private def modelBody (file : String) : String :=
  let afterHeader := (((file.splitOn "\nveil module ").getD 1 "").dropWhile (· ≠ '\n')).toString
  (afterHeader.splitOn "\n#gen_spec").headD ""

-- The copy above is still verbatim.
#guard modelBody (include_str "ConfigLock.lean") == modelBody (include_str "ConfigLockTen.lean")
#guard (modelBody (include_str "ConfigLockTen.lean")).length > 10000
