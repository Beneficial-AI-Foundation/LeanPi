import Specs.SecondarySpecs.Models.AuthLockSystem

namespace Specs.CredentialsLocks

open LeanPi.Lock AuthLockKernel

/-- PRIMARY SPEC
In a hand-written model of Pi processes alongside LeanPi refreshers running LeanPi's production
credentials lock client, take any finite nonempty set of LeanPi refreshers, Pi startup readers,
and Pi writers, with no Pi refresher and no lock on disk at startup. Two limits apply to all
processes: one on overdue ticks during any single lock hold, and one on ticks between finding
an existing lock and reading the clock to judge its age. The two limits together are at most
eight whole-second ticks.

Under those limits, every LeanPi refresher commits only while it owns the lock, removes only
its own lock at release, never removes an unobserved lock as stale, and never commits after
losing its lock in an earlier whole tick. Across all processes, no process judges a lock stale
or enters stale removal. No modelled refresh token version is spent twice, no commit lowers a
stored version, and every commit preserves the other provider's entry.

The model assumes atomic lock-directory creation, atomic commits, a whole-second clock, and
millisecond modification times. It assumes that `auth.json` starts present with both providers'
entries and that each Pi process starts without a cached measurement of filesystem timestamp
precision. Each Pi process also finishes its update timer before starting a new operation. Pi
writers update only the other provider's entry, and every successful refresh stores and
publishes a new token version before unlocking. Locks left by crashed processes are outside
the model.
-/
def productionCredentialsLocks : Prop :=
  ∀ {P : Type} [DecidableEq P] [Inhabited P] (pr : Params P) (_hv : pr.variant = .real) (_hall : ∀ p, p ∈ pr.procs)
    (_hmax : pr.MaxPause + pr.MaxGap ≤ 8) (_hpi : ∀ p, pr.role p ≠ .RRefresher) {c : CState P} (_hr : Reachable pr c),
    ak pr = lockStep .real .auth ∧
    (∀ p, pr.role p = .RLean →
      c.bad p .CommitOwned = false ∧ c.bad p .ReleaseOwn = false ∧
        c.bad p .TakeoverObserved = false ∧ c.bad p .StaleCommit = false) ∧
    (∀ p, c.bad p .RefreshReuse = false ∧ c.bad p .Monotone = false ∧ c.bad p .Sibling = false) ∧
    (∀ p, c.obsStale p = false ∧ c.pc p ≠ .RmStale)

/-- PRIMARY SPEC
In the same hand-written authentication-lock system, with any mix of processes (including Pi
refreshers) and any stall bounds, a LeanPi refresher running the production credentials lock
client never commits after its lock was removed in an earlier whole-second tick if these
conditions hold throughout the run:

- after creating a lock or touching it (updating its modification time), the process recorded
  the lock it just created or last verified;
- no passing ownership check mistook a replacement lock with the same modification time for
  its own lock;
- every committing file rename ran in the same whole-second tick as the pre-commit ownership
  check before it.

This theorem governs only stale commits by that LeanPi process and relies on the same model
assumptions (atomic lock-directory creation, whole-second ticks, no lock at startup, and Pi
finishing its update timer before starting a new operation). Without these conditions, a Pi
refresher or a long stall can break the first condition and allow a stale commit.
-/
def credentialsFreshnessConditions : Prop :=
  ∀ {P : Type} [DecidableEq P] [Inhabited P] (pr : Params P) (_hv : pr.variant = .real)
    {c : CState P} (_hr : Reachable pr c) (p : P) (_hp : pr.role p = .RLean)
    (_h1 : c.contBroken p = false) (_h2 : c.crossMatch p = false) (_h3 : c.lateRename p = false),
    c.bad p .StaleCommit = false

end Specs.CredentialsLocks
