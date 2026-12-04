import LeanPi.Guard

namespace Specs.ToolPermission

/-- PRIMARY SPEC
The tool gate accepts a complete request exactly when the tool is known, no guard blocks
it, and the run is not cancelled before or after the guards.
-/
def toolCallAdmission : Prop :=
  type_of% (@LeanPi.Guard.checkGate_ok)

/-- PRIMARY SPEC
In the pure calculation over the guards’ answers, the tool gate receives no denial exactly
when none of the guards supplies a reason to block the call.
-/
def guardAgreement : Prop :=
  type_of% (@LeanPi.Guard.firstDenial_none)

end Specs.ToolPermission
