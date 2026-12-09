import CODE.LeanPi.Lock

/-!
# The lock kernel, as the lock models call it

`SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/AuthLock.lean`, `SRC/LEAN/SPEC/LeanPiSpec/SECONDARY_SPECS/Slow/AuthLockThreshold.lean` and
`SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLock.lean` step LeanPi's process with `LeanPi.Lock.lockStep`, through these
functions. They live in their own file so that the fast and slow copies of a model import the
same definitions.
-/

namespace LockModel

open LeanPi.Lock

/-- One step of LeanPi's `auth.json` lock client. -/
def authStep (v : LockVariant) (k : LockClient) (e : LockEvent) : LockClient × LockEffect :=
  lockStep v .auth k e

/-- One step of LeanPi's `settings.json` or `trust.json` lock client, with `attempts` `mkdir`
attempts (production has ten). -/
def configStep (attempts : Nat) (v : LockVariant) (k : LockClient) (e : LockEvent) :
    LockClient × LockEffect :=
  lockStep v { LockConfig.config with maxAttempts := some attempts } k e

end LockModel
