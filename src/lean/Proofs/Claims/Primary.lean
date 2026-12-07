import Specs.SpecsForHumans.Correctness.CredentialEntries
import Specs.SpecsForHumans.Correctness.LockClient
import Specs.SpecsForHumans.Security.PackageSources
import Specs.SpecsForHumans.Security.ProjectTrust
import Specs.SpecsForHumans.Stability.PromptRuns
import Specs.SpecsForHumans.Correctness.SessionHistory
import Specs.SpecsForHumans.Correctness.ToolHistory
import Specs.SpecsForHumans.Security.ToolPermission
import Proofs.Code.LifecycleTheorems
import Proofs.Code.LockTheorems
import Proofs.Code.TranscriptTheorems
import Specs.SecondarySpecs.Session

example : Specs.Secondary.Session.projectEntriesWithAnchor := @LeanPi.Session.projectEntries_split

/-! Each primary proposition has the same type as its existing proof. -/

example : Specs.ToolPermission.toolCallAdmission := @LeanPi.Guard.checkGate_ok

example : Specs.ToolPermission.guardAgreement := @LeanPi.Guard.firstDenial_none

example : Specs.ProjectTrust.untrustedProjectInputs := @LeanPi.Settings.projectInputs_untrusted

example : Specs.ProjectTrust.untrustedProjectAccess := @LeanPi.Settings.mintAccess_untrusted

example : Specs.PackageSources.parsedPackageSource := @LeanPi.PackageSource.parse_safe

example : Specs.CredentialEntries.otherCredentialEntries := @LeanPi.Auth.siblings_of_check

example : Specs.SessionHistory.sessionTreeAfterInsert := @LeanPi.Session.insert_wellFormed

example : Specs.SessionHistory.sessionBranchBound := @LeanPi.Session.activeEntries_fuel

example : Specs.SessionHistory.sessionCompactionWithoutAnchor := @LeanPi.Session.projectEntries_noAnchor

example : Specs.SessionHistory.sessionContextEdits := @LeanPi.Session.visibleEntries_split

example : Specs.PromptRuns.promptExcludesManualCompaction := @LeanPi.Lifecycle.real_exclusion

example : Specs.PromptRuns.abortPreservesQueues := @LeanPi.Lifecycle.real_abort_stops_run

example : Specs.PromptRuns.clearAndAbort := @LeanPi.Lifecycle.real_interrupt_clears

example : Specs.PromptRuns.queuedMessagesAccountedFor := @LeanPi.Lifecycle.real_conservation

example : Specs.PromptRuns.orderedSettlement := @LeanPi.Lifecycle.real_settled_once

example : Specs.PromptRuns.holdsShellRecords := @LeanPi.Lifecycle.real_record_held

example : Specs.PromptRuns.settlementAfterShellRecords := @LeanPi.Lifecycle.real_settled_after_flush

example : Specs.PromptRuns.continuationHasMessages := @LeanPi.Lifecycle.real_continue_delivers

example : Specs.PromptRuns.compactionEndsItsOwnTask := @LeanPi.Lifecycle.real_compactEnd_own

example : Specs.ToolHistory.pairedToolResults := @LeanPi.Transcript.closePending_paired

example : Specs.ToolHistory.preservedMessages := @LeanPi.Transcript.closePending_kept

example : Specs.LockClient.onlyActsAfterCreatingLock := @LeanPi.Lock.real_acts_after_mkdir

example : Specs.LockClient.credentialsCommitFollowsCheck := @LeanPi.Lock.real_commit_after_verify

example : Specs.LockClient.releaseChecksOwnership := @LeanPi.Lock.releaseRemove_after_check

example : Specs.LockClient.staleRemovalChecksAge := @LeanPi.Lock.removeStale_after_stale_stat

example : Specs.LockClient.configurationRetriesBounded := @LeanPi.Lock.config_attempts_le

example : Specs.LockClient.credentialsRenewAtTwoSeconds := @LeanPi.Lock.real_auth_touch_when_due

namespace SpecProofs

/-- The two admission rules hold together for the production run controller. -/
theorem oneRunAtATime : Specs.PromptRuns.oneRunAtATime :=
  ⟨LeanPi.Lifecycle.real_runBegin_single, LeanPi.Lifecycle.real_start_single⟩

end SpecProofs
