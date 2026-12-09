/-!
# Audit canary

A witness type that exists so the constructor audit in `SRC/LEAN/PROOF/LeanPiProofs/Audit/ConstructorAudit.lean` always has a
private constructor to watch. `AuditCanary.mint` is the only constant allowed to use
it. Any other way of building an `AuditCanary` (anonymous constructor, the
`constructor` tactic, a call to a generated wrapper, an `opaque` or foreign-function
declaration) must make `lake build LeanPi` fail.
-/

namespace LeanPi

/-- Evidence that only `AuditCanary.mint` produces. -/
structure AuditCanary where private mk ::

/-- The one allowed use of the `AuditCanary` constructor. -/
def AuditCanary.mint : AuditCanary := AuditCanary.mk

end LeanPi
