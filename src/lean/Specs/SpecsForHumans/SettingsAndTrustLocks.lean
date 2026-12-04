import Specs.SecondarySpecs.Models.ConfigLockSystem

namespace Specs.SettingsAndTrustLocks

open LeanPi.Lock ConfigLockKernel

/-- PRIMARY SPEC
In the hand-written model, LeanPi uses its production lock client. For any finite number of
LeanPi and Pi writers, with ten attempts and the sum of the per-hold stall and the stall between
checking the lock and reading the clock at most ten whole ticks, a held lock is never judged
stale. LeanPi commits only while it owns the lock and removes only its own lock. Disjoint
updates survive when the settings file exists initially, when the file is the trust file, or
when Pi locks before reading. In the trust model, initial and LeanPi distrust entries are
preserved. The model assumes atomic lock-directory creation and atomic publication of file writes.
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
