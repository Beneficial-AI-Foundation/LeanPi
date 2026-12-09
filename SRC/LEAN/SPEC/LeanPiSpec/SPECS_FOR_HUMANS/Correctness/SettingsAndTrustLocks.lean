import SPEC.LeanPiSpec.Definitions.Models.ConfigLockSystem

namespace Specs.SettingsAndTrustLocks

open LeanPi.Lock ConfigLockKernel

/-! Concurrent settings and trust updates in the model of Pi and LeanPi. -/

/-- PRIMARY SPEC
In a hand-written model of Pi writers alongside LeanPi writers, LeanPi uses its real lock
controller for settings and trust. The model allows any finite, nonempty group of LeanPi and
Pi writers, starting with no lock on disk. Each writer can repeat updates, gets up to ten
lock attempts per update, and can give up if those attempts fail. Every writer obeys two
delay limits. One caps whole-second clock ticks during any single lock hold. The other caps
ticks between finding an existing lock and reading the clock to judge its age. Together,
those two limits are at most ten whole-second ticks. Under those limits, no process judges a
lock expired. Each LeanPi writer saves only while it owns the lock and removes only its own
lock on release. Suppose the settings file exists at startup, the file is the trust file, or
a model variant makes Pi lock before reading. Then no save by any writer drops a starting
entry or another writer's latest saved entry. If the settings file starts absent and Pi uses
its real read-before-lock order, this proof does not exclude lost updates. The trust file
keeps its starting entries and the latest saved entry of each LeanPi writer that saved one.
The model assumes whole-second ticks, zero-time retries, and indivisible steps for creating
the lock folder and saving the file. It also assumes each writer updates one fixed
current-format entry that does not overlap the starting entries or another writer's entry.
Locks left by crashed programs are outside this model.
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
