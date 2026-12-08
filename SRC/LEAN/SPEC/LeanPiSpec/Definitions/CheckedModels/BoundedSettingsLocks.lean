import SPEC.LeanPiSpec.Definitions.Models.ConfigLock
import SPEC.LeanPiSpec.Definitions.Models.ConfigLockTen

namespace Specs.BoundedSettingsLocks

/-- FINITE MODEL CHECK
This check tests a hand-written finite model of one Pi writer and one LeanPi writer that
update an existing settings file. LeanPi runs its real lock controller. Each writer attempts
one update to its own current-format entry, gets up to two lock attempts, and can give up if
those attempts fail. In the checked runs, every save keeps the starting entry and any entry
the other writer already saved. That holds with no pause and when one process pauses for up
to ten whole-second clock ticks in total. The model assumes indivisible lock-folder
creation, indivisible file saves, zero-time retries, and no lock at startup. The checker
finds a lost update when the settings file starts absent and Pi computes its update before
locking, even with no pause. With an existing file, allowing eleven whole-second ticks also
lets a run lose an update.
-/
abbrev boundedSettingsUpdates := @ConfigLock.data_kept

/-- FINITE MODEL CHECK
In a hand-written finite model of the trust file, one Pi writer and one LeanPi writer each
attempt one update to their own entry. LeanPi runs its real lock controller, and each writer
gets up to two lock attempts and can give up if those attempts fail. In the checked runs, an
unrelated write keeps the starting distrust decision (when the file starts present) and any
distrust decision LeanPi already saved. The checks cover a trust file that starts present or
absent. They test both no pause and one process that pauses for up to ten whole-second clock
ticks in total. The model assumes indivisible lock-folder creation, indivisible file saves,
zero-time retries, and no lock at startup. Allowing eleven whole-second ticks lets a run
lose a distrust decision, whether the trust file starts present or absent.
-/
abbrev boundedTrustUpdates := @ConfigLock.distrust_kept

/-- FINITE MODEL CHECK
The checker explored 28,047 states of one hand-written model with an existing settings file,
one Pi writer, and one LeanPi writer using its real lock controller. Each writer attempts
one update to its own current-format entry, has up to ten lock attempts, and can give up.
One writer can pause for up to ten whole-second ticks in total. Throughout the check, every
save keeps the starting entry and any entry the other writer has already saved. The model
starts without a lock, gives retries zero elapsed time, and treats lock creation and each
file save as separate indivisible operations.
-/
abbrev boundedSettingsWithTenAttempts := @ConfigLockTen.data_kept

end Specs.BoundedSettingsLocks
