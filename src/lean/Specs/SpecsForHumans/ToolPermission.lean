import LeanPi.Guard

namespace Specs.ToolPermission

/-- PRIMARY SPEC
The pure tool-permission decision function accepts a tool call if and only if the call was not
truncated (cut off at the output limit), the run was not aborted before guards ran, the tool
name is known, the guard-check input carries no denial reason, and the run was not aborted
after guards ran. This theorem covers only that pure decision function on its inputs. The runtime code that runs extension guards and reads the live abort flag is outside this proof.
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
