/-!
# Lock client kernel

LeanPi guards `auth.json`, `settings.json` and `trust.json` with Pi's directory locks: the
directory `<file>.lock`, created with `mkdir` and judged stale by its modification time. This
module is LeanPi's side of those locks as one pure client machine. `Auth.withLock` and
`Settings.withConfigLock` drive it, and the Veil lock models (`SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/AuthLock.lean`,
`SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLock.lean`) call the same `lockStep` for LeanPi's process.

The machine never touches the file system or the clock. Each step returns an effect, the next
thing the caller must do (create the directory, stat it, remove a stale lock, wait, record the
lock's modification time, sample the clock, touch the lock, run or resume the locked action,
commit, release). The caller reports what it saw as the next event: whether `mkdir` created the
directory, whether the lock is present and how old it is, whether a second stat saw the same
lock, whether the recorded modification time still matches. The caller keeps the recorded
modification time and the clock sample; the machine decides.

A `LockConfig` sets what differs between the clients: the stale age, whether the client renews
its lock while it holds it, whether a commit needs a renew first, and the attempt limit.
`LockVariant.real` is production; its other switches are mutants for the ledger's checks.
-/

namespace LeanPi.Lock

/-- How a client takes and keeps a lock. -/
structure LockConfig where
  /-- A lock whose modification time is older than this is stale. -/
  staleMs : Nat
  /-- The client verifies and touches its lock while it holds it. -/
  renews : Bool
  /-- A renew touches the lock if this long has passed since the last sample. -/
  renewMs : Nat := 2000
  /-- The number of `mkdir` attempts; `none` for a deadline that the caller checks. -/
  maxAttempts : Option Nat := none
  /-- A commit must renew first. -/
  renewBeforeCommit : Bool := false
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- `auth.json`: 30 s stale, renewed while held and before the `rename` that commits. -/
def LockConfig.auth : LockConfig :=
  { staleMs := 30000, renews := true, renewBeforeCommit := true }

/-- `settings.json` and `trust.json`: 10 s stale, ten attempts, never renewed. -/
def LockConfig.config : LockConfig :=
  { staleMs := 10000, renews := false, maxAttempts := some 10 }

/-- Which behaviour `lockStep` follows. Production passes `LockVariant.real`. -/
structure LockVariant where
  /-- A renew does not check that the lock is still the client's. -/
  skipOwnershipCheck : Bool := false
  /-- A renew never touches the lock. -/
  noTouch : Bool := false
  /-- A commit does not renew first. -/
  noRenewBeforeCommit : Bool := false
  /-- The client goes ahead when `mkdir` finds a lock. -/
  ignoreHeldLock : Bool := false
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- The production behaviour. -/
def LockVariant.real : LockVariant := {}

/-- Where the client is. -/
inductive LockPhase where
  | idle | mkdir | stat | stat2 | removeStale | wait | record | startClock
  | verify | sample | touch | recordTouch | action | commit
  | releaseStat | releaseRemove | done | failed
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- The client's state. A renew returns to the action, or to the commit it guards. -/
structure LockClient where private mk ::
  phase : LockPhase
  toCommit : Bool
  attempts : Nat
  deriving DecidableEq, Hashable, Repr

/-- A client that has not started. -/
def LockClient.init : LockClient := LockClient.mk .idle false 0

instance : Inhabited LockClient := ⟨LockClient.init⟩

/-- What the caller reports. -/
inductive LockEvent where
  | begin
  | mkdirResult (created : Bool)
  | statResult (present : Bool) (ageMs : Nat)
  | stat2Result (same : Bool)
  | removed
  | waited (expired : Bool)
  | recorded
  | clockStarted
  | verifyResult (owned : Bool)
  | sampleResult (elapsedMs : Nat)
  | touched
  | touchRecorded
  | renew
  | commitRequested
  | finish
  | releaseResult (owned : Bool)
  | releaseRemoved
  deriving DecidableEq, Hashable, Repr

/-- What the caller does next. -/
inductive LockEffect where
  | mkdir | stat | stat2 | removeStale | wait | record | startClock
  | verify | sample | touch | recordTouch
  /-- Run, or go on with, the locked action. -/
  | runAction
  /-- The action may commit now. -/
  | commit
  /-- The lock is no longer the client's: stop the action. -/
  | lost
  /-- The lock could not be taken. -/
  | gaveUp
  | releaseStat | releaseRemove | done | none
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- The phases in which the client holds the lock (or believes it does). -/
def LockPhase.held : LockPhase → Bool
  | .record | .startClock | .verify | .sample | .touch | .recordTouch | .action | .commit => true
  | _ => false

/-- After an attempt failed: give up at the attempt limit, otherwise wait, or (after removing a
stale lock) try again at once. -/
private def retry (cfg : LockConfig) (s : LockClient) (afterRemoval : Bool) : LockClient × LockEffect :=
  match cfg.maxAttempts with
  | some limit =>
    if s.attempts + 1 ≥ limit then ({ s with phase := .failed, attempts := s.attempts + 1 }, .gaveUp)
    else if afterRemoval then ({ s with phase := .mkdir, attempts := s.attempts + 1 }, .mkdir)
    else ({ s with phase := .wait, attempts := s.attempts + 1 }, .wait)
  | none => if afterRemoval then ({ s with phase := .mkdir }, .mkdir) else ({ s with phase := .wait }, .wait)

/-- The end of a renew: back to the action, or on to the commit it guards. -/
private def resume (s : LockClient) : LockClient × LockEffect :=
  if s.toCommit then ({ s with phase := .commit, toCommit := false }, .commit)
  else ({ s with phase := .action }, .runAction)

/-- The kernel: apply `event` to `s`. -/
def lockStep (v : LockVariant) (cfg : LockConfig) (s : LockClient) (event : LockEvent) :
    LockClient × LockEffect :=
  match s.phase, event with
  | .idle, .begin => ({ s with phase := .mkdir }, .mkdir)
  | .mkdir, .mkdirResult created =>
    if created || v.ignoreHeldLock then ({ s with phase := .record }, .record)
    else ({ s with phase := .stat }, .stat)
  | .stat, .statResult present ageMs =>
    if present && ageMs > cfg.staleMs then ({ s with phase := .stat2 }, .stat2)
    else retry cfg s false
  | .stat2, .stat2Result same =>
    if same then ({ s with phase := .removeStale }, .removeStale) else retry cfg s false
  | .removeStale, .removed => retry cfg s true
  | .wait, .waited expired =>
    if expired then ({ s with phase := .failed }, .gaveUp) else ({ s with phase := .mkdir }, .mkdir)
  | .record, .recorded =>
    if cfg.renews then ({ s with phase := .startClock }, .startClock)
    else ({ s with phase := .action }, .runAction)
  | .startClock, .clockStarted => ({ s with phase := .verify, toCommit := false }, .verify)
  | .verify, .verifyResult owned =>
    if owned || v.skipOwnershipCheck then ({ s with phase := .sample }, .sample)
    else ({ s with phase := .releaseStat, toCommit := false }, .lost)
  | .sample, .sampleResult elapsedMs =>
    if elapsedMs ≥ cfg.renewMs && !v.noTouch then ({ s with phase := .touch }, .touch)
    else resume s
  | .touch, .touched => ({ s with phase := .recordTouch }, .recordTouch)
  | .recordTouch, .touchRecorded => resume s
  | .action, .renew =>
    if cfg.renews then ({ s with phase := .verify, toCommit := false }, .verify) else (s, .runAction)
  | .action, .commitRequested =>
    if cfg.renews && cfg.renewBeforeCommit && !v.noRenewBeforeCommit then
      ({ s with phase := .verify, toCommit := true }, .verify)
    else ({ s with phase := .commit }, .commit)
  | .releaseStat, .finish => (s, .releaseStat)
  | .releaseStat, .releaseResult owned =>
    if owned then ({ s with phase := .releaseRemove }, .releaseRemove) else ({ s with phase := .done }, .done)
  | .releaseRemove, .releaseRemoved => ({ s with phase := .done }, .done)
  | phase, .finish =>
    if phase.held then ({ s with phase := .releaseStat, toCommit := false }, .releaseStat) else (s, .none)
  | _, _ => (s, .none)

end LeanPi.Lock
