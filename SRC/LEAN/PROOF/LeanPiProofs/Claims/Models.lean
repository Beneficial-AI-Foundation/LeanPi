import SPEC.LeanPiSpec.SPECS_FOR_HUMANS.Correctness.CredentialsLocks
import SPEC.LeanPiSpec.SPECS_FOR_HUMANS.Correctness.SettingsAndTrustLocks
import PROOF.LeanPiProofs.Models.AuthLockRefines
import PROOF.LeanPiProofs.Models.ConfigLockKernel

namespace LeanPiProofs

theorem productionSettingsAndTrustLocks : Specs.SettingsAndTrustLocks.productionSettingsAndTrustLocks :=
  @ConfigLockKernel.safe_production

theorem productionCredentialsLocks : Specs.CredentialsLocks.productionCredentialsLocks :=
  @AuthLockKernel.safe_production

theorem credentialsFreshnessConditions : Specs.CredentialsLocks.credentialsFreshnessConditions :=
  @AuthLockKernel.fresh_of_conditions_production

end LeanPiProofs
