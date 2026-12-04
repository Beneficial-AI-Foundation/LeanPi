import Specs.SecondarySpecs.Runtime.Lock

namespace Specs.LockClient

open LeanPi LeanPi.Lock

/-- PRIMARY SPEC
The production lock client issues a run or save instruction only after a request to create
the lock directory has reported success.
-/
def onlyActsAfterCreatingLock : Prop :=
  ∀ (cfg : LockConfig) {s : LockClient}
    {h : List (LockEvent × LockEffect)} (_hr : Run .real cfg s h) (e : LockEvent)
    (_he : (lockStep .real cfg s e).2 = .runAction ∨ (lockStep .real cfg s e).2 = .commit),
    (.mkdirResult true, .record) ∈ h

/-- PRIMARY SPEC
In a run of the production credentials lock client, a commit follows a successful check of
lock ownership. Only touches, recorded touches, and ignored events intervene.
-/
def credentialsCommitFollowsCheck : Prop :=
  ∀ {s : LockClient} {h : List (LockEvent × LockEffect)}
    (_hr : Run .real .auth s h) (e : LockEvent) (_he : (lockStep .real .auth s e).2 = .commit),
    VerifiedSince h

/-- PRIMARY SPEC
The client requests removal at release only in answer to a file check that reported the
lock was still its own.
-/
def releaseChecksOwnership : Prop :=
  ∀ (v : LockVariant) (cfg : LockConfig) (s : LockClient)
    (e : LockEvent) (_he : (lockStep v cfg s e).2 = .releaseRemove),
    s.phase = .releaseStat ∧ e = .releaseResult true

/-- PRIMARY SPEC
The client requests stale removal only after checking that the lock is older than its
stale age, and receiving a second file check reporting the same lock.
-/
def staleRemovalChecksAge : Prop :=
  ∀ (v : LockVariant) (cfg : LockConfig) {s : LockClient}
    {h : List (LockEvent × LockEffect)} (_hr : Run v cfg s h) (e : LockEvent)
    (_he : (lockStep v cfg s e).2 = .removeStale),
    e = .stat2Result true ∧ StaleSince cfg.staleMs h

/-- PRIMARY SPEC
Over any run of the settings and trust lock client, it makes at most ten attempts and
asks to create the lock directory at most ten times.
-/
def configurationRetriesBounded : Prop :=
  ∀ (v : LockVariant) {s : LockClient} {h : List (LockEvent × LockEffect)}
    (_hr : Run v .config s h),
    s.attempts ≤ 10 ∧ mkdirs h ≤ 10

/-- PRIMARY SPEC
When the production credentials lock client handles a clock reading in its sampling phase,
it asks to touch the lock if two seconds or more have elapsed.
-/
def credentialsRenewAtTwoSeconds : Prop :=
  ∀ (s : LockClient) (_hs : s.phase = .sample) (elapsedMs : Nat)
    (_he : 2000 ≤ elapsedMs),
    (lockStep .real .auth s (.sampleResult elapsedMs)).2 = .touch ∧
      (lockStep .real .auth s (.sampleResult elapsedMs)).1.phase = .touch

end Specs.LockClient
