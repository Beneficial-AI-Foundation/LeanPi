import Specs.SecondarySpecs.Models.ConfigLockSystem

namespace Specs.SettingsAndTrustLocks

open LeanPi.Lock ConfigLockKernel

/-- PRIMARY SPEC
In a hand-written model of Pi writers alongside LeanPi writers running LeanPi's production
settings-and-trust lock client, take any finite nonempty set of LeanPi and Pi writers, each
allowed ten lock attempts and any number of operations, starting with no lock on disk. Two limits apply
to all writers: one on ticks elapsed during any single lock hold, and one on ticks between
finding an existing lock and reading the clock to judge its age. The two limits together are at
most ten whole-second ticks.

Under those limits, no process judges a lock stale. Each LeanPi writer commits only while it
owns the lock and removes only its own lock at release. When `settings.json` exists at startup,
when the file is `trust.json`, or in the model variant where Pi locks before reading, no commit
by any writer drops a starting entry or another writer's latest committed entry. If
`settings.json` starts absent and Pi uses its real read-before-lock order, this theorem does
not exclude lost updates. For `trust.json`, the file retains its starting entries and the
latest committed entry of each LeanPi writer that has committed.

The model assumes atomic lock-directory creation, atomic file writes, zero-time retries, and a
whole-second clock. It also assumes that each writer updates a fixed current-format key that
does not overlap the starting entries or another writer's key. Locks left by crashed processes
are outside the model.
-/
def productionSettingsAndTrustLocks : Prop :=
  ∀ {P : Type} [DecidableEq P] [Inhabited P] (pr : Params P) (_hv : pr.variant = .real) (_ha : pr.attempts = 10)
    (_hall : ∀ p, p ∈ pr.procs) (_hmax : pr.MaxPause + pr.MaxGap ≤ 10) {c : CState P} (_hr : Reachable pr c),
    kstep pr = lockStep .real .config ∧
    c.staleSeen = false ∧ c.leanNotOwned = false ∧ c.leanReleasedOther = false ∧
      ((pr.startExists = true ∨ pr.trustFile = true ∨ pr.piLockFirst = true) → c.dataLost = false) ∧
      (pr.trustFile = true →
        c.initKept = true ∧ ∀ p, pr.lean p = true → c.committed p = true → c.fileHas p = true)

end Specs.SettingsAndTrustLocks
