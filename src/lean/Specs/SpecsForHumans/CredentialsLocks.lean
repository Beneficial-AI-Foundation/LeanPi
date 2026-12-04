import Specs.SecondarySpecs.Models.AuthLockSystem

namespace Specs.CredentialsLocks

open LeanPi.Lock AuthLockKernel

/-- PRIMARY SPEC
In the hand-written model with LeanPi's production lock client, any finite number of LeanPi
refreshers, Pi startup readers and Pi writers, no Pi refresher and no lock initially, take
the total of the per-hold stall and the stall between inspecting the lock and reading the clock
to be at most eight whole ticks. LeanPi commits or removes only its own lock and does not
commit after losing it in an earlier tick. No process judges a lock stale or enters stale
removal. Token versions are not used twice or lowered, and the other provider entry survives.
Directory creation is atomic. The file starts with both providers' entries, and each Pi
process starts without a cached measurement of the filesystem's lock timestamp precision.
Pi writes only the other provider entry, and successful refreshes publish a new token version
before unlocking.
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
In the hand-written authentication-lock system, including runs with Pi refreshers, a
LeanPi process using the production lock client cannot commit after its lock was removed
in an earlier tick if it recorded the right lock after creation and renewal, its checks
never mistook a replacement lock with the same timestamp for its own, and its rename
went through in the same whole tick as its preceding check.
-/
def credentialsFreshnessConditions : Prop :=
  ∀ {P : Type} [DecidableEq P] [Inhabited P] (pr : Params P) (_hv : pr.variant = .real)
    {c : CState P} (_hr : Reachable pr c) (p : P) (_hp : pr.role p = .RLean)
    (_h1 : c.contBroken p = false) (_h2 : c.crossMatch p = false) (_h3 : c.lateRename p = false),
    c.bad p .StaleCommit = false

end Specs.CredentialsLocks
