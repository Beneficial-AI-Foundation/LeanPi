import CODE.LeanPi.Guard

namespace Specs.ToolPermission

/-! Tool admission and the agreement between checks and reported denial. -/

/-- PRIMARY SPEC
This proof covers only the decision function that evaluates the inputs passed to it before a
tool runs. That function allows a tool call if and only if those inputs mark the reply as
not cut off, mark the tool as known, report no stop before or after the permission checks
(guards), and give no reason to block the call. The program code that runs add-on guards and
checks the live stop flag is outside this proof.
-/
def toolCallAdmission : Prop :=
  type_of% (@LeanPi.Guard.checkGate_ok)

/-- PRIMARY SPEC
Given a list of answers already collected from permission checks (guards) with no outside
actions, the first-denial check returns no denial if and only if none of those answers gives
a reason to block the tool call. This proof does not cover outside actions by guards or
errors that guards raise when they run.
-/
def guardAgreement : Prop :=
  type_of% (@LeanPi.Guard.firstDenial_none)

end Specs.ToolPermission
