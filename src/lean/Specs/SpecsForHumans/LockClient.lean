import Specs.SecondarySpecs.Runtime.Lock

namespace Specs.LockClient

open LeanPi LeanPi.Lock

/-- PRIMARY SPEC
The lock client is a pure state machine that acts only on events reported by its caller,
without touching the filesystem or clock directly. In any run of the production lock client
from startup, for any configuration, the client asks to run the action or commit only after an
earlier step reported that creating the lock directory succeeded (and asked the caller to
record it).
-/
def onlyActsAfterCreatingLock : Prop :=
  ∀ (cfg : LockConfig) {s : LockClient}
    {h : List (LockEvent × LockEffect)} (_hr : Run .real cfg s h) (e : LockEvent)
    (_he : (lockStep .real cfg s e).2 = .runAction ∨ (lockStep .real cfg s e).2 = .commit),
    (.mkdirResult true, .record) ∈ h

/-- PRIMARY SPEC
In any run of the production credentials lock client from startup, the client issues a commit
instruction only after an earlier ownership check reported that the lock was still its own.
Between that check and the commit, every step asks only to touch the lock (update its
modification time), record that touch, or do nothing.
-/
def credentialsCommitFollowsCheck : Prop :=
  ∀ {s : LockClient} {h : List (LockEvent × LockEffect)}
    (_hr : Run .real .auth s h) (e : LockEvent) (_he : (lockStep .real .auth s e).2 = .commit),
    VerifiedSince h

/-- PRIMARY SPEC
For any lock client variant and configuration, the client asks to remove the lock at release
only while in its release-check phase and in answer to a check reporting that the lock is still
its own.
-/
def releaseChecksOwnership : Prop :=
  ∀ (v : LockVariant) (cfg : LockConfig) (s : LockClient)
    (e : LockEvent) (_he : (lockStep v cfg s e).2 = .releaseRemove),
    s.phase = .releaseStat ∧ e = .releaseResult true

/-- PRIMARY SPEC
For any lock client variant and configuration, over any run from startup, the client asks to
remove a stale lock only in answer to a second check reporting the same lock. Earlier in the
run, a first check must have reported a lock older than the configured stale limit, with only
ignored (no-effect) steps in between.
-/
def staleRemovalChecksAge : Prop :=
  ∀ (v : LockVariant) (cfg : LockConfig) {s : LockClient}
    {h : List (LockEvent × LockEffect)} (_hr : Run v cfg s h) (e : LockEvent)
    (_he : (lockStep v cfg s e).2 = .removeStale),
    e = .stat2Result true ∧ StaleSince cfg.staleMs h

/-- PRIMARY SPEC
Over any run from startup of the settings-and-trust lock client (in any variant), the client
counts at most ten attempts and asks to create the lock directory at most ten times.
-/
def configurationRetriesBounded : Prop :=
  ∀ (v : LockVariant) {s : LockClient} {h : List (LockEvent × LockEffect)}
    (_hr : Run v .config s h),
    s.attempts ≤ 10 ∧ mkdirs h ≤ 10

/-- PRIMARY SPEC
When the production credentials lock client is in its clock-sampling phase and the caller
reports an elapsed time of two seconds or more, the client asks to touch the lock (update its
modification time) and enters its touch phase.
-/
def credentialsRenewAtTwoSeconds : Prop :=
  ∀ (s : LockClient) (_hs : s.phase = .sample) (elapsedMs : Nat)
    (_he : 2000 ≤ elapsedMs),
    (lockStep .real .auth s (.sampleResult elapsedMs)).2 = .touch ∧
      (lockStep .real .auth s (.sampleResult elapsedMs)).1.phase = .touch

end Specs.LockClient
