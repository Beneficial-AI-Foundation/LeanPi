import Veil
import SPEC.LeanPiSpec.Definitions.Models.LockModel

/-!
# The settings.json and trust.json locks shared by Pi and LeanPi

Pi and LeanPi guard `settings.json` and `trust.json` with the same lock: the directory
`<file>.lock`, taken with `mkdir` and judged stale after 10 s. Neither renews it. This module
checks that two writers' updates of different entries both survive.

## Code modelled

- LeanPi: the lock kernel `SRC/LEAN/CODE/LeanPi/Lock.lean` (`lockStep` with `LockConfig.config`). Every LeanPi
  action passes what it observes to `lockStep` and takes LeanPi's next step from the effect. The
  shell is `Settings.withConfigLock`, and the locked action reads the file, updates its entry and
  writes the file in place (`updateSettings`, `setProjectTrust`); `scripts/fv-check.sh` pins
  those spans by checksum.
- Pi 1.5.2's settings writer, `dist/core/settings-manager.js:150-176` (`withLock`): if the file
  exists, it locks, reads, computes and writes; if it does not, it computes the new content
  from nothing first, then locks and writes it. Pi's trust writer,
  `dist/core/trust-manager.js:116-121, 194-207` (`withTrustFileLock`, `setMany`), always locks,
  then reads, computes and writes. Both take `proper-lockfile` 4.1.2's `lockSync`
  (`lib/lockfile.js:25-98, 205-220`): `mkdir`; on `EEXIST`, a stat, and a lock older than 10 s
  is removed without a second stat, then `mkdir` once more; the mtime probe after `mkdir`; up to
  ten attempts with a 20 ms busy wait (`acquireLockSyncWithRetry`, `acquireTrustLockSync`).
  `lockSync`'s update timer cannot fire while Pi's synchronous section runs, so Pi never renews.
  Release removes the lock without a check.

## Model

- **Processes.** LeanPi and Pi each write one entry once: LeanPi entry `lean`, Pi entry `pi`.
  With `startExists`, the file starts with a third entry, `init`, that both must keep.
  Settings keys are disjoint and in the current schema. Pi migrates older keys before merging
  (e.g. it removes `queueMode`, settings-manager.js:281–305, 449–454).
  For trust, the initial decision and LeanPi's decision are both explicit `false` values.
- **Time.** One tick is one second; a lock is stale when its age exceeds 10 ticks. A process
  must take its next step before the clock moves, except while idle or done. One process may
  stall for at most `MaxPause` ticks in total.
- **Attempts.** Each client tries `mkdir` at most `attempts` times (production: ten). Retries
  take no time. A real 20 ms wait can carry an already-aged lock over the stale cutoff.
- **Pi-side switch.** `piLockFirst` makes Pi's settings writer lock before it reads, as the trust
  writer does. It is not LeanPi code; it shows that the failure needs Pi's order.

## Not modelled

- `Settings.readConfig`, a lock client that reads and never commits, and that skips the lock
  when neither the file nor the lock exists.
- Intermediate bytes of an in-place write or a writer interleaving inside it after takeover (D28).
- Failures of `mkdir`, stat, `rmdir` or the write other than those listed, and Pi's mtime probe
  failing.

## Properties

- `data_kept`: once both writers have committed, both entries are in the file, and every
  commit keeps `init`.
- `lean_commit_owned`, `lean_release_own`: LeanPi commits only while the lock is its own, and
  releases only its own lock.
-/

veil module ConfigLock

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

-- Runs.

-- K2: settings.json present, no stall: both updates survive.
-- ledger: K2 verdict
/-- info: ✅ No violation (explored 122 states) -/
#guard_msgs in
#model_check interpreted {}
  { trustFile := false, startExists := true, piLockFirst := false,
    MaxPause := 0, attempts := 2, lockVariant := LeanPi.Lock.LockVariant.real,
    checkData := true, checkLock := true, canary := 0 }

-- K2 canary: both writers commit.
-- ledger: K2 canary
/-- error: ❌ Violation: safety_failure (violates: canary_both_commit) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { trustFile := false, startExists := true, piLockFirst := false,
    MaxPause := 0, attempts := 2, lockVariant := LeanPi.Lock.LockVariant.real,
    checkData := false, checkLock := false, canary := 1 }

-- K2 mutant: LeanPi goes ahead past a held lock.
-- ledger: K2 mutant
/-- error: ❌ Violation: safety_failure (violates: data_kept) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { trustFile := false, startExists := true, piLockFirst := false,
    MaxPause := 0, attempts := 2, lockVariant := { ignoreHeldLock := true },
    checkData := true, checkLock := false, canary := 0 }

-- K3: settings.json absent, no stall: Pi computes its first write before it locks, and loses LeanPi's update.
-- ledger: K3 failing
/-- error: ❌ Violation: safety_failure (violates: data_kept) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { trustFile := false, startExists := false, piLockFirst := false,
    MaxPause := 0, attempts := 2, lockVariant := LeanPi.Lock.LockVariant.real,
    checkData := true, checkLock := false, canary := 0 }

-- ledger: K6 failing
/-- error: ❌ Violation: safety_failure (violates: data_kept) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { trustFile := false, startExists := false, piLockFirst := false,
    MaxPause := 0, attempts := 2, lockVariant := LeanPi.Lock.LockVariant.real,
    checkData := true, checkLock := false, canary := 0 }

-- K3 with Pi locking first: both updates survive.
-- ledger: K3 passing
/-- info: ✅ No violation (explored 122 states) -/
#guard_msgs in
#model_check interpreted {}
  { trustFile := false, startExists := false, piLockFirst := true,
    MaxPause := 0, attempts := 2, lockVariant := LeanPi.Lock.LockVariant.real,
    checkData := true, checkLock := true, canary := 0 }

-- ledger: K6 passing
/-- info: ✅ No violation (explored 122 states) -/
#guard_msgs in
#model_check interpreted {}
  { trustFile := false, startExists := false, piLockFirst := true,
    MaxPause := 0, attempts := 2, lockVariant := LeanPi.Lock.LockVariant.real,
    checkData := true, checkLock := true, canary := 0 }

-- K3 canary: both writers commit.
-- ledger: K3 canary
/-- error: ❌ Violation: safety_failure (violates: canary_both_commit) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { trustFile := false, startExists := false, piLockFirst := false,
    MaxPause := 0, attempts := 2, lockVariant := LeanPi.Lock.LockVariant.real,
    checkData := false, checkLock := false, canary := 1 }

-- K3 mutant: with Pi locking first, LeanPi goes ahead past a held lock.
-- ledger: K3 mutant
/-- error: ❌ Violation: safety_failure (violates: data_kept) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { trustFile := false, startExists := false, piLockFirst := true,
    MaxPause := 0, attempts := 2, lockVariant := { ignoreHeldLock := true },
    checkData := true, checkLock := false, canary := 0 }

-- ledger: K6 mutant
/-- error: ❌ Violation: safety_failure (violates: data_kept) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { trustFile := false, startExists := false, piLockFirst := true,
    MaxPause := 0, attempts := 2, lockVariant := { ignoreHeldLock := true },
    checkData := true, checkLock := false, canary := 0 }

-- K6 canary: Pi overwrites LeanPi’s entry after observing an absent settings file.
-- ledger: K6 canary
/-- error: ❌ Violation: safety_failure (violates: canary_pi_overwrites) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { trustFile := false, startExists := false, piLockFirst := false,
    MaxPause := 0, attempts := 2, lockVariant := LeanPi.Lock.LockVariant.real,
    checkData := false, checkLock := false, canary := 3 }

-- K4: trust.json present, no stall: both decisions survive.
-- ledger: K4 verdict
/-- info: ✅ No violation (explored 122 states) -/
#guard_msgs in
#model_check interpreted {}
  { trustFile := true, startExists := true, piLockFirst := false,
    MaxPause := 0, attempts := 2, lockVariant := LeanPi.Lock.LockVariant.real,
    checkData := true, checkLock := true, canary := 0 }

-- K4 canary: both writers commit.
-- ledger: K4 canary
/-- error: ❌ Violation: safety_failure (violates: canary_both_commit) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { trustFile := true, startExists := true, piLockFirst := false,
    MaxPause := 0, attempts := 2, lockVariant := LeanPi.Lock.LockVariant.real,
    checkData := false, checkLock := false, canary := 1 }

-- K4 mutant: LeanPi goes ahead past a held lock. Pin the sequential witness.
-- ledger: K4 mutant
/-- error: ❌ Violation: safety_failure (violates: data_kept, distrust_kept) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { trustFile := true, startExists := true, piLockFirst := false,
    MaxPause := 0, attempts := 2, lockVariant := { ignoreHeldLock := true },
    checkData := true, checkLock := false, canary := 0 } (sequential := true)

-- K5: trust.json absent, no stall: both decisions survive.
-- ledger: K5 verdict
/-- info: ✅ No violation (explored 122 states) -/
#guard_msgs in
#model_check interpreted {}
  { trustFile := true, startExists := false, piLockFirst := false,
    MaxPause := 0, attempts := 2, lockVariant := LeanPi.Lock.LockVariant.real,
    checkData := true, checkLock := true, canary := 0 }

-- K5 canary: both writers commit.
-- ledger: K5 canary
/-- error: ❌ Violation: safety_failure (violates: canary_both_commit) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { trustFile := true, startExists := false, piLockFirst := false,
    MaxPause := 0, attempts := 2, lockVariant := LeanPi.Lock.LockVariant.real,
    checkData := false, checkLock := false, canary := 1 }

-- K5 mutant: LeanPi goes ahead past a held lock. Pin the sequential witness.
-- ledger: K5 mutant
/-- error: ❌ Violation: safety_failure (violates: data_kept, distrust_kept) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { trustFile := true, startExists := false, piLockFirst := false,
    MaxPause := 0, attempts := 2, lockVariant := { ignoreHeldLock := true },
    checkData := true, checkLock := false, canary := 0 } (sequential := true)

-- K7, settings present: one process late by 10 ticks in total: every property holds.
-- ledger: K7 verdict
/-- info: ✅ No violation (explored 7287 states) -/
#guard_msgs in
#model_check interpreted {}
  { trustFile := false, startExists := true, piLockFirst := false,
    MaxPause := 10, attempts := 2, lockVariant := LeanPi.Lock.LockVariant.real,
    checkData := true, checkLock := true, canary := 0 }

-- K7, settings present: late by 11 ticks: LeanPi's lock properties fail.
-- ledger: K7 settings-lock-failure
/-- error: ❌ Violation: safety_failure (violates: lean_commit_owned) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { trustFile := false, startExists := true, piLockFirst := false,
    MaxPause := 11, attempts := 2, lockVariant := LeanPi.Lock.LockVariant.real,
    checkData := false, checkLock := true, canary := 0 }

-- K7, settings present: late by 11 ticks: the data property fails.
-- ledger: K7 settings-data-failure
/-- error: ❌ Violation: safety_failure (violates: data_kept) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { trustFile := false, startExists := true, piLockFirst := false,
    MaxPause := 11, attempts := 2, lockVariant := LeanPi.Lock.LockVariant.real,
    checkData := true, checkLock := false, canary := 0 }

-- K7, trust present: one process late by 10 ticks in total: every property holds.
-- ledger: K7 trust-present-passing
/-- info: ✅ No violation (explored 7287 states) -/
#guard_msgs in
#model_check interpreted {}
  { trustFile := true, startExists := true, piLockFirst := false,
    MaxPause := 10, attempts := 2, lockVariant := LeanPi.Lock.LockVariant.real,
    checkData := true, checkLock := true, canary := 0 }

-- K7, trust present: late by 11 ticks: LeanPi's lock properties fail.
-- ledger: K7 trust-present-lock-failure
/-- error: ❌ Violation: safety_failure (violates: lean_commit_owned) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { trustFile := true, startExists := true, piLockFirst := false,
    MaxPause := 11, attempts := 2, lockVariant := LeanPi.Lock.LockVariant.real,
    checkData := false, checkLock := true, canary := 0 }

-- K7, trust present: late by 11 ticks: the data property fails.
-- ledger: K7 trust-present-data-failure
/-- error: ❌ Violation: safety_failure (violates: data_kept, distrust_kept) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { trustFile := true, startExists := true, piLockFirst := false,
    MaxPause := 11, attempts := 2, lockVariant := LeanPi.Lock.LockVariant.real,
    checkData := true, checkLock := false, canary := 0 }

-- K7, trust absent: one process late by 10 ticks in total: every property holds.
-- ledger: K7 trust-absent-passing
/-- info: ✅ No violation (explored 7287 states) -/
#guard_msgs in
#model_check interpreted {}
  { trustFile := true, startExists := false, piLockFirst := false,
    MaxPause := 10, attempts := 2, lockVariant := LeanPi.Lock.LockVariant.real,
    checkData := true, checkLock := true, canary := 0 }

-- K7, trust absent: late by 11 ticks: LeanPi's lock properties fail.
-- ledger: K7 trust-absent-lock-failure
/-- error: ❌ Violation: safety_failure (violates: lean_commit_owned) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { trustFile := true, startExists := false, piLockFirst := false,
    MaxPause := 11, attempts := 2, lockVariant := LeanPi.Lock.LockVariant.real,
    checkData := false, checkLock := true, canary := 0 }

-- K7, trust absent: late by 11 ticks: the data property fails.
-- ledger: K7 trust-absent-data-failure
/-- error: ❌ Violation: safety_failure (violates: data_kept, distrust_kept) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { trustFile := true, startExists := false, piLockFirst := false,
    MaxPause := 11, attempts := 2, lockVariant := LeanPi.Lock.LockVariant.real,
    checkData := true, checkLock := false, canary := 0 }

-- K7 canary: a stall of 11 ticks lets the other process take over a stale lock.
-- ledger: K7 canary
/-- error: ❌ Violation: safety_failure (violates: canary_takeover) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { trustFile := false, startExists := true, piLockFirst := false,
    MaxPause := 11, attempts := 2, lockVariant := LeanPi.Lock.LockVariant.real,
    checkData := false, checkLock := false, canary := 2 }

-- ledger: K7 canary
/-- error: ❌ Violation: safety_failure (violates: probe_changes_stat) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { trustFile := false, startExists := true, piLockFirst := false,
    MaxPause := 11, attempts := 2, lockVariant := LeanPi.Lock.LockVariant.real,
    checkData := false, checkLock := false, canary := 4 }

-- ledger: K7 canary
/-- error: ❌ Violation: safety_failure (violates: probe_changes_record) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { trustFile := false, startExists := true, piLockFirst := false,
    MaxPause := 11, attempts := 2, lockVariant := LeanPi.Lock.LockVariant.real,
    checkData := false, checkLock := false, canary := 5 }

-- K7 mutant: LeanPi goes ahead past a held lock, at 10 ticks.
-- ledger: K7 mutant
/-- error: ❌ Violation: safety_failure (violates: data_kept) -/
#guard_msgs (substring := true) in
#model_check interpreted {}
  { trustFile := false, startExists := true, piLockFirst := false,
    MaxPause := 10, attempts := 2, lockVariant := { ignoreHeldLock := true },
    checkData := true, checkLock := false, canary := 0 }


end ConfigLock
