import SPEC.LeanPiSpec.Definitions.Runtime.Lifecycle

namespace Specs.Secondary.PromptAdmission

/-! Each part of the one-run-at-a-time guarantee has its own proof. -/

/-- SECONDARY SPEC
The production run controller refuses to start a second worker while one is already
running. The refusal leaves the state unchanged.
-/
def workerEntrySingleFlight : Prop := LeanPi.Lifecycle.WorkerEntrySingleFlight

/-- SECONDARY SPEC
The production run controller refuses to start a prompt while one is already active.
The refusal leaves the state unchanged.
-/
def promptStartSingleFlight : Prop := LeanPi.Lifecycle.PromptStartSingleFlight

end Specs.Secondary.PromptAdmission
