import LeanPi.AuditCanary
import LeanPi.PackageSource

/-!
# Build-time checks for verified code

`Main` imports this module, so every build of `leanpi` runs these checks:

- `#print axioms` audits: each verified theorem or checker may depend only on `propext`,
  `Classical.choice` and `Quot.sound`;
- forgery tests: a witness type's private constructor cannot be used through the
  anonymous constructor from another module.

The constructor audit over elaborated terms needs `Lean` and must see `Main`, so it
lives in the root module `LeanPi.lean` instead.
-/

namespace LeanPi.Verified

/-- info: 'LeanPi.AuditCanary.mint' does not depend on any axioms -/
#guard_msgs in #print axioms AuditCanary.mint

/-- error: Invalid `⟨...⟩` notation: Constructor for `LeanPi.AuditCanary` is marked as private -/
#guard_msgs in example : AuditCanary := ⟨⟩

/-- info: 'LeanPi.PackageSource.parse_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PackageSource.parse_safe

end LeanPi.Verified
