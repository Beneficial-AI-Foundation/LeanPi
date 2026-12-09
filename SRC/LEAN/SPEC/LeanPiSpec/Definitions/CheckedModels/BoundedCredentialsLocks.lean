import SPEC.LeanPiSpec.Definitions.Models.AuthLock

namespace Specs.BoundedCredentialsLocks

/-- FINITE MODEL CHECK
These finite checks use a hand-written credentials model and LeanPi’s real lock controller.
The file starts with both providers’ entries and no lock. Creating the lock directory is one
indivisible step. Saving the file is a separate indivisible step. Each process can attempt
one operation. With one LeanPi refresher, one Pi startup reader, and one Pi writer, LeanPi
never saves after losing its lock in an earlier whole-second tick, both with no pause and
with up to nine ticks of total delay for one process. At nine ticks it can lose the lock in
the same tick as its save, and a save can overwrite the other provider’s entry. At ten ticks
an earlier-tick loss can precede a save. A second setup replaces the Pi writer with one Pi
refresher. With no pause, the earlier-tick guarantee still holds, although LeanPi can lose
ownership and the two refreshers can use the same token.

While LeanPi is waiting for a refresh response, it must check the lock before the clock
advances unless it uses its delay allowance. A response can arrive before that tick’s check.
A refresh response counts as successful only before 15 ticks of waiting. File timestamps
have millisecond precision. Pi’s timestamp probe can repeat a timestamp within the same
second. Other updates get distinct timestamps.
-/
abbrev boundedCredentialFreshness := @AuthLock.lean_fresh_commit

/-- FINITE MODEL CHECK
The hand-written credentials model has one LeanPi refresher using its real lock controller,
one Pi startup reader, and one Pi writer. Each can attempt one operation. The file starts
with both providers’ entries and no lock. Creating the lock directory is one indivisible
step. Saving the file is a separate indivisible step. In the finite checks with no pause or
with up to eight whole-second ticks of total delay for one process, every LeanPi save
preserves the other provider’s entry as it stands at the time of the save. Pi’s saves have a
separate check. At nine ticks, the model admits a LeanPi save that overwrites the Pi
writer’s entry.

While LeanPi is waiting for a refresh response, it must check the lock before the clock
advances unless it uses its delay allowance. A response can arrive before that tick’s check.
A refresh response counts as successful only before 15 ticks of waiting. File timestamps
have millisecond precision. Pi’s timestamp probe can repeat a timestamp within the same
second. Other updates get distinct timestamps.
-/
abbrev boundedCredentialSiblingPreservation := @AuthLock.lean_sibling

end Specs.BoundedCredentialsLocks
