import Specs.SecondarySpecs.Models.AuthLock

namespace Specs.BoundedCredentialsLocks

/-- PRIMARY SPEC
In the hand-written authentication-lock model, LeanPi never commits after losing
its lock in an earlier tick in the checked runs with a Pi startup reader and one operation
per process. With Pi’s writer and no Pi refresher, freshness holds when one process can
stall for up to nine whole ticks. Next to Pi’s refresher and without Pi’s writer, freshness
holds in the zero-stall run. The file starts present and creating the lock is atomic.
-/
abbrev boundedCredentialFreshness := @AuthLock.lean_fresh_commit

/-- PRIMARY SPEC
In the hand-written authentication-lock model with one LeanPi refresher, one Pi
startup reader, and one Pi writer, committing preserves the other provider entry in the
checked runs with no stall or up to eight whole ticks of stall by one process. Each process
performs one operation, the file starts present, and creating the lock is atomic.
-/
abbrev boundedCredentialSiblingPreservation := @AuthLock.lean_sibling

end Specs.BoundedCredentialsLocks
