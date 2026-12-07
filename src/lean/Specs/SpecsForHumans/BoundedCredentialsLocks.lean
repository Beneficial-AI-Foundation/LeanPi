import Specs.SecondarySpecs.Models.AuthLock

namespace Specs.BoundedCredentialsLocks

/-- PRIMARY SPEC
In the hand-written finite authentication-lock model, LeanPi (running its production
credentials lock client) never commits after losing its lock in an earlier whole-second tick
(the freshness property) in the checked runs. Each process runs one locked operation alongside
a Pi startup reader, with `auth.json` starting present (holding both providers' entries), no
lock at startup, atomic lock-directory creation, and atomic commits. The writer runs have exactly
one LeanPi refresher, one Pi startup reader, and one Pi writer, each attempting one operation.
In these runs freshness holds with no stall and when one process stalls for up to nine
whole-second ticks in total. At nine ticks, lock-ownership and data checks already fail, and
freshness fails past nine ticks. Next to Pi's refresher and without Pi's writer, freshness
holds in the zero-stall single-operation run, where lock-ownership and token-reuse checks fail.
-/
abbrev boundedCredentialFreshness := @AuthLock.lean_fresh_commit

/-- PRIMARY SPEC
When one LeanPi refresher (running LeanPi's production credentials lock client), one Pi
startup reader, and one Pi writer run one operation each in the hand-written finite model
(with no Pi refresher), LeanPi's commit preserves the other provider's entry in the checked
runs. That holds with no stall and when one process stalls for up to eight whole-second ticks
in total. This property checks LeanPi's commit only (Pi's commit has its own check in the
model), and LeanPi's data checks fail past eight ticks. In the model, `auth.json` starts
present with both providers' entries, no lock exists at startup, and lock-directory creation
and commits are atomic.
-/
abbrev boundedCredentialSiblingPreservation := @AuthLock.lean_sibling

end Specs.BoundedCredentialsLocks
