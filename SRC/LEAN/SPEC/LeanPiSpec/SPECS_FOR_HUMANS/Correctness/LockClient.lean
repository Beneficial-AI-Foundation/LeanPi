import SPEC.LeanPiSpec.Definitions.Runtime.Lock

namespace Specs.LockClient

open LeanPi LeanPi.Lock

/-! The conditions the production lock client checks before acting. -/

/-- PRIMARY SPEC
LeanPi's lock controller acts only on reports from its caller and never touches files or the
clock directly. Take any run of LeanPi's real lock controller from startup, under any lock
settings. The controller tells its caller to run the locked action or save changes only
after an earlier step reported that creating the lock folder succeeded (and asked the caller
to record it).
-/
def onlyActsAfterCreatingLock : Prop :=
  ∀ (cfg : LockConfig) {s : LockClient}
    {h : List (LockEvent × LockEffect)} (_hr : Run .real cfg s h) (e : LockEvent)
    (_he : (lockStep .real cfg s e).2 = .runAction ∨ (lockStep .real cfg s e).2 = .commit),
    (.mkdirResult true, .record) ∈ h

/-- PRIMARY SPEC
LeanPi's real lock controller for credentials acts only on caller reports. In any run from
startup, it issues a save instruction only after an earlier ownership check reported that
the lock was still its own. Between that check and the save instruction, every step asks
only to update the lock's timestamp, record that update, or do nothing.
-/
def credentialsCommitFollowsCheck : Prop :=
  ∀ {s : LockClient} {h : List (LockEvent × LockEffect)}
    (_hr : Run .real .auth s h) (e : LockEvent) (_he : (lockStep .real .auth s e).2 = .commit),
    VerifiedSince h

/-- PRIMARY SPEC
For any variant and lock settings, LeanPi's lock controller (which only reads caller reports
and returns instructions) asks to remove the lock folder on release only during its
release-check step. That instruction comes only in answer to a check that reports the lock
is still its own.
-/
def releaseChecksOwnership : Prop :=
  ∀ (v : LockVariant) (cfg : LockConfig) (s : LockClient)
    (e : LockEvent) (_he : (lockStep v cfg s e).2 = .releaseRemove),
    s.phase = .releaseStat ∧ e = .releaseResult true

/-- PRIMARY SPEC
Take any run from startup of LeanPi's lock controller, in any variant and setting. It asks
its caller to remove an expired lock only when a second file check reports the same lock.
Earlier in that run, a first check must have reported a lock older than the configured age
limit, with only ignored steps in between.
-/
def staleRemovalChecksAge : Prop :=
  ∀ (v : LockVariant) (cfg : LockConfig) {s : LockClient}
    {h : List (LockEvent × LockEffect)} (_hr : Run v cfg s h) (e : LockEvent)
    (_he : (lockStep v cfg s e).2 = .removeStale),
    e = .stat2Result true ∧ StaleSince cfg.staleMs h

/-- PRIMARY SPEC
In any run from startup, every variant of LeanPi's lock controller for settings and trust
counts at most ten attempts. It also asks its caller to create the lock folder at most ten
times.
-/
def configurationRetriesBounded : Prop :=
  ∀ (v : LockVariant) {s : LockClient} {h : List (LockEvent × LockEffect)}
    (_hr : Run v .config s h),
    s.attempts ≤ 10 ∧ mkdirs h ≤ 10

/-- PRIMARY SPEC
Suppose LeanPi's real lock controller for credentials is in its clock-sampling step and its
caller reports that at least two seconds have passed. Then the controller asks to update the
lock's timestamp and enters its timestamp-update step.
-/
def credentialsRenewAtTwoSeconds : Prop :=
  ∀ (s : LockClient) (_hs : s.phase = .sample) (elapsedMs : Nat)
    (_he : 2000 ≤ elapsedMs),
    (lockStep .real .auth s (.sampleResult elapsedMs)).2 = .touch ∧
      (lockStep .real .auth s (.sampleResult elapsedMs)).1.phase = .touch

end Specs.LockClient
