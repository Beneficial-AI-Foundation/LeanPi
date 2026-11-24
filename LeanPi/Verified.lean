import LeanPi.AuditCanary
import LeanPi.Guard
import LeanPi.PackageSource

/-!
# Build-time checks for verified code

`Main` imports this module, so every build of `leanpi` runs these checks:

- `#print axioms` audits: each verified theorem or checker may depend only on `propext`,
  `Classical.choice` and `Quot.sound`;
- forgery tests: a witness type's private constructor cannot be used through the
  anonymous constructor from another module, and a witness type has no `Nonempty`
  instance.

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

/-- info: 'LeanPi.Guard.firstDenial_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Guard.firstDenial_none

/-- info: 'LeanPi.Guard.checkGate_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms Guard.checkGate_ok

/-- info: 'LeanPi.Guard.checkGate' does not depend on any axioms -/
#guard_msgs in #print axioms Guard.checkGate

/-- error: Invalid `⟨...⟩` notation: Constructor for `LeanPi.Guard.Permit` is marked as private -/
#guard_msgs in example (c : ToolCall) : Guard.Permit c := ⟨⟩

/--
error: failed to synthesize instance of type class
  Nonempty (Guard.Permit c)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in example (c : ToolCall) : Nonempty (Guard.Permit c) := inferInstance

end LeanPi.Verified
