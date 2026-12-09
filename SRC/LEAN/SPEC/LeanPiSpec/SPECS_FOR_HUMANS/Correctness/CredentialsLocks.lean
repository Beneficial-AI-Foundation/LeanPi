import SPEC.LeanPiSpec.Definitions.Models.AuthLockSystem

namespace Specs.CredentialsLocks

open LeanPi.Lock AuthLockKernel

/-! Ownership and freshness during credential updates in the model. -/

/-- PRIMARY SPEC
In this hand-written model, any finite, nonempty group of LeanPi refreshers, Pi startup
readers, and Pi writers can repeat operations. LeanPi uses its real credentials lock
controller. There is no Pi refresher. All processes share two limits whose sum is at most
eight whole-second ticks. One limits overdue ticks during a single lock hold. The other
limits ticks between finding a lock and reading the clock to judge its age. Under those
limits, each LeanPi refresher saves only while it owns the lock, removes only its own lock
on release, and never saves after losing its lock in an earlier tick. No process judges a
lock expired or enters the step that removes expired locks. Across all refreshers combined,
each modeled token version is spent at most once. Every save preserves the other provider’s
entry and keeps stored versions from going backwards. The file starts with both providers’
entries and no lock. The model assumes millisecond filesystem timestamps and calculates lock
age in whole-second ticks. It treats lock creation and each file save as separate
indivisible operations. Each Pi process starts without a saved measurement of timestamp
precision and finishes its own lock-update timer before its next operation. Pi writers
update only the other provider. In the model, a refresher that has spent a token can release
its lock only after saving the new version. Lost refresh responses, failed checks of the
edited file, and locks left by crashed programs are outside the model.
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
In the hand-written credentials model, a LeanPi refresher using its real lock controller
never saves after its lock was removed in an earlier whole-second tick if three conditions
hold for that refresher throughout the run. First, after creating a lock it records the lock
it created, and after updating a timestamp it records the lock its last successful check
identified. Second, its ownership checks never accept a replacement lock because its
timestamp matches. Third, each of its saves occurs in the same tick as its ownership check
for that save. This holds for any mix of modelled processes, including Pi refreshers, and
for any delay limits. The model starts without a lock, treats lock creation as indivisible,
and requires each Pi process to finish its own lock-update timer before starting its next
operation. The model includes examples where a Pi refresher or a long pause breaks the first
condition and LeanPi saves late.
-/
def credentialsFreshnessConditions : Prop :=
  ∀ {P : Type} [DecidableEq P] [Inhabited P] (pr : Params P) (_hv : pr.variant = .real)
    {c : CState P} (_hr : Reachable pr c) (p : P) (_hp : pr.role p = .RLean)
    (_h1 : c.contBroken p = false) (_h2 : c.crossMatch p = false) (_h3 : c.lateRename p = false),
    c.bad p .StaleCommit = false

end Specs.CredentialsLocks
