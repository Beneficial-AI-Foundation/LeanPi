import LeanPi.Guard

namespace Specs.ToolPermission

/-- PRIMARY SPEC
The pure tool-permission decision function accepts exactly when its inputs mark the reply as
untruncated, mark the tool as known, report no abort before or after the guard checks, and
supply no denial reason. This theorem covers only that pure decision function on its inputs.
The runtime code that runs extension guards and reads the live abort flag is outside this proof.
-/
def toolCallAdmission : Prop :=
  type_of% (@LeanPi.Guard.checkGate_ok)

/-- PRIMARY SPEC
Given a list of precomputed guard answers with no side effects, the first-denial check returns
no denial if and only if none of the answers gives a reason to block the call. This theorem
does not cover guard side effects or exceptions thrown by guards at run time.
-/
def guardAgreement : Prop :=
  type_of% (@LeanPi.Guard.firstDenial_none)

end Specs.ToolPermission
