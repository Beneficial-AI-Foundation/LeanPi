import PROOF.LeanPiProofs.Code.LockTheorems

/-!
# Lock client traces checked at build time

Concrete event lists run through `lockStep`. Each `#guard` with a `ledger:` comment is a row part
of the verification ledger (`FV-LEDGER.md`):

- a canary shows that the phases and effects a theorem of `LockTheorems` talks about are reached;
- a mutant shows that a named `LockVariant` switch breaks a theorem: the trace ends with the step
  the theorem rules out.

The checks below the ledger parts show the same for the other three switches.
-/

namespace LeanPi.Lock.Traces

open LeanPi.Lock

/-- The effects of `events` from `LockClient.init`. -/
def effects (v : LockVariant) (cfg : LockConfig) (events : List LockEvent) : List LockEffect :=
  (trace v cfg .init events).2.map Prod.snd

/-- The history before the last event of `events`, and that event's effect. -/
def lastStep (v : LockVariant) (cfg : LockConfig) (events : List LockEvent) :
    List (LockEvent × LockEffect) × Option LockEffect :=
  let h := (trace v cfg .init events).2
  (h.dropLast, h.getLast?.map Prod.snd)

/-- Whether `h` has a successful `mkdir`. -/
def hasMkdir (h : List (LockEvent × LockEffect)) : Bool :=
  h.contains (.mkdirResult true, .record)

/-- Whether `h` ends with a verify that found the lock the client's, followed only by touches,
recorded touches and ignored events. A separate executable check, read from the last such
verify, with the meaning of `VerifiedSince`; no theorem relates the two. -/
def verified (h : List (LockEvent × LockEffect)) : Bool :=
  match (h.reverse.takeWhile fun x => x != (.verifyResult true, .sample)) with
  | rest =>
    rest.length < h.length &&
      rest.all fun x => x.2 == .touch || x.2 == .recordTouch || x.2 == .none

/-- A config client that takes the lock, writes and releases it. -/
def configWrite : List LockEvent :=
  [.begin, .mkdirResult true, .recorded, .commitRequested, .finish, .releaseResult true,
    .releaseRemoved]

/-- An auth.json client that takes the lock, renews before its action, asks to commit, renews
with a touch, and commits. -/
def authCommit : List LockEvent :=
  [.begin, .mkdirResult true, .recorded, .clockStarted, .verifyResult true, .sampleResult 0,
    .commitRequested, .verifyResult true, .sampleResult 2000, .touched, .touchRecorded]

/-- A config client that finds the lock held ten times, waiting between attempts. -/
def configBusy : List LockEvent :=
  .begin :: (List.replicate 9 [.mkdirResult false, .statResult true 0, .waited false]).flatten ++
    [.mkdirResult false, .statResult true 0]

-- ledger: K8 canary
#guard effects .real .config configWrite ==
    [.mkdir, .record, .runAction, .commit, .releaseStat, .releaseRemove, .done] &&
  effects .real .auth authCommit ==
    [.mkdir, .record, .startClock, .verify, .sample, .runAction, .verify, .sample, .touch,
      .recordTouch, .commit] &&
  verified (lastStep .real .auth authCommit).1 &&
  effects .real .config
      [.begin, .mkdirResult false, .statResult true 10001, .stat2Result true, .removed] ==
    [.mkdir, .stat, .stat2, .removeStale, .mkdir] &&
  (trace .real .config .init configBusy).1.phase == .failed &&
  mkdirs (trace .real .config .init configBusy).2 == 10 &&
  (effects .real .config configBusy).getLast? == some .gaveUp

-- Mutant: a client that goes ahead when `mkdir` finds the lock held runs its action without a
-- successful `mkdir` (`acts_after_mkdir`).
-- ledger: K8 mutant
#guard (lastStep { ignoreHeldLock := true } .config [.begin, .mkdirResult false, .recorded]).2 ==
    some .runAction &&
  !hasMkdir (lastStep { ignoreHeldLock := true } .config [.begin, .mkdirResult false, .recorded]).1

/-- An auth.json client whose renew before the commit finds the lock gone. -/
def authLost : List LockEvent :=
  [.begin, .mkdirResult true, .recorded, .clockStarted, .verifyResult true, .sampleResult 0,
    .commitRequested, .verifyResult false, .sampleResult 0]

-- Mutant: a renew that skips the ownership check commits after a verify that found the lock gone
-- (`commit_after_verify`). Production gives up the lock instead.
#guard (lastStep { skipOwnershipCheck := true } .auth authLost).2 == some .commit &&
  !verified (lastStep { skipOwnershipCheck := true } .auth authLost).1 &&
  (effects .real .auth authLost).getLast? == some .none &&
  (effects .real .auth authLost).contains .lost

-- Mutant: a commit without a renew follows the action, not a verify (`commit_after_verify`).
#guard (lastStep { noRenewBeforeCommit := true } .auth
      [.begin, .mkdirResult true, .recorded, .clockStarted, .verifyResult true, .sampleResult 0,
        .commitRequested]).2 == some .commit &&
  !verified (lastStep { noRenewBeforeCommit := true } .auth
      [.begin, .mkdirResult true, .recorded, .clockStarted, .verifyResult true, .sampleResult 0,
        .commitRequested]).1

-- Mutant: a renew that never touches goes on with the action when a touch is due
-- (`touch_when_due`).
#guard (lastStep { noTouch := true } .auth
      [.begin, .mkdirResult true, .recorded, .clockStarted, .verifyResult true,
        .sampleResult 2000]).2 == some .runAction &&
  (lastStep .real .auth
      [.begin, .mkdirResult true, .recorded, .clockStarted, .verifyResult true,
        .sampleResult 2000]).2 == some .touch

end LeanPi.Lock.Traces
