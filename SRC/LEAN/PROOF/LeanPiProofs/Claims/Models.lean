import SPEC.LeanPiSpec.SPECS_FOR_HUMANS.Correctness.CredentialsLocks
import SPEC.LeanPiSpec.SPECS_FOR_HUMANS.Correctness.SettingsAndTrustLocks
import PROOF.LeanPiProofs.Models.AuthLockRefines
import PROOF.LeanPiProofs.Models.ConfigLockKernel

/-! Each primary lock proposition has the same type as its existing refinement proof. -/

example : Specs.SettingsAndTrustLocks.productionSettingsAndTrustLocks := @ConfigLockKernel.safe_production

example : Specs.CredentialsLocks.productionCredentialsLocks := @AuthLockKernel.safe_production

example : Specs.CredentialsLocks.credentialsFreshnessConditions := @AuthLockKernel.fresh_of_conditions_production
