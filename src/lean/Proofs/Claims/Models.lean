import Specs.SpecsForHumans.Correctness.CredentialsLocks
import Specs.SpecsForHumans.Correctness.SettingsAndTrustLocks
import Proofs.Models.AuthLockRefines
import Proofs.Models.ConfigLockKernel

/-! Each primary lock proposition has the same type as its existing refinement proof. -/

example : Specs.SettingsAndTrustLocks.productionSettingsAndTrustLocks := @ConfigLockKernel.safe_production

example : Specs.CredentialsLocks.productionCredentialsLocks := @AuthLockKernel.safe_production

example : Specs.CredentialsLocks.credentialsFreshnessConditions := @AuthLockKernel.fresh_of_conditions_production
