import SPEC.LeanPiSpec.SPECS_FOR_HUMANS.Correctness.CredentialEntries
import SPEC.LeanPiSpec.SPECS_FOR_HUMANS.Correctness.LockClient
import SPEC.LeanPiSpec.SPECS_FOR_HUMANS.Security.PackageSources
import SPEC.LeanPiSpec.SPECS_FOR_HUMANS.Security.ProjectTrust
import SPEC.LeanPiSpec.SPECS_FOR_HUMANS.Stability.PromptRuns
import SPEC.LeanPiSpec.SPECS_FOR_HUMANS.Correctness.SessionHistory
import SPEC.LeanPiSpec.SPECS_FOR_HUMANS.Correctness.ToolHistory
import SPEC.LeanPiSpec.SPECS_FOR_HUMANS.Security.ToolPermission
import PROOF.LeanPiProofs.Code.LifecycleTheorems
import PROOF.LeanPiProofs.Code.LockTheorems
import PROOF.LeanPiProofs.Code.TranscriptTheorems
import SPEC.LeanPiSpec.SECONDARY_SPECS.PromptAdmission
import SPEC.LeanPiSpec.SECONDARY_SPECS.Session

namespace SpecProofs

/-- The two admission rules hold together for the production run controller. -/
theorem oneRunAtATime : Specs.PromptRuns.oneRunAtATime :=
  ⟨LeanPi.Lifecycle.real_runBegin_single, LeanPi.Lifecycle.real_start_single⟩

end SpecProofs

namespace LeanPiProofs

theorem projectEntriesWithAnchor : Specs.Secondary.Session.projectEntriesWithAnchor :=
  @LeanPi.Session.projectEntries_split

theorem toolCallAdmission : Specs.ToolPermission.toolCallAdmission :=
  @LeanPi.Guard.checkGate_ok

theorem guardAgreement : Specs.ToolPermission.guardAgreement :=
  @LeanPi.Guard.firstDenial_none

theorem untrustedProjectInputs : Specs.ProjectTrust.untrustedProjectInputs :=
  @LeanPi.Settings.projectInputs_untrusted

theorem untrustedProjectAccess : Specs.ProjectTrust.untrustedProjectAccess :=
  @LeanPi.Settings.mintAccess_untrusted

theorem parsedPackageSource : Specs.PackageSources.parsedPackageSource :=
  @LeanPi.PackageSource.parse_safe

theorem otherCredentialEntries : Specs.CredentialEntries.otherCredentialEntries :=
  @LeanPi.Auth.siblings_of_check

theorem sessionTreeAfterInsert : Specs.SessionHistory.sessionTreeAfterInsert :=
  @LeanPi.Session.insert_wellFormed

theorem sessionBranchBound : Specs.SessionHistory.sessionBranchBound :=
  @LeanPi.Session.activeEntries_fuel

theorem sessionCompactionWithoutAnchor : Specs.SessionHistory.sessionCompactionWithoutAnchor :=
  @LeanPi.Session.projectEntries_noAnchor

theorem sessionContextEdits : Specs.SessionHistory.sessionContextEdits :=
  @LeanPi.Session.visibleEntries_split

theorem promptExcludesManualCompaction : Specs.PromptRuns.promptExcludesManualCompaction :=
  @LeanPi.Lifecycle.real_exclusion

theorem abortPreservesQueues : Specs.PromptRuns.abortPreservesQueues :=
  @LeanPi.Lifecycle.real_abort_stops_run

theorem clearAndAbort : Specs.PromptRuns.clearAndAbort :=
  @LeanPi.Lifecycle.real_interrupt_clears

theorem queuedMessagesAccountedFor : Specs.PromptRuns.queuedMessagesAccountedFor :=
  @LeanPi.Lifecycle.real_conservation

theorem orderedSettlement : Specs.PromptRuns.orderedSettlement :=
  @LeanPi.Lifecycle.real_settled_once

theorem holdsShellRecords : Specs.PromptRuns.holdsShellRecords :=
  @LeanPi.Lifecycle.real_record_held

theorem settlementAfterShellRecords : Specs.PromptRuns.settlementAfterShellRecords :=
  @LeanPi.Lifecycle.real_settled_after_flush

theorem continuationHasMessages : Specs.PromptRuns.continuationHasMessages :=
  @LeanPi.Lifecycle.real_continue_delivers

theorem compactionEndsItsOwnTask : Specs.PromptRuns.compactionEndsItsOwnTask :=
  @LeanPi.Lifecycle.real_compactEnd_own

theorem pairedToolResults : Specs.ToolHistory.pairedToolResults :=
  @LeanPi.Transcript.closePending_paired

theorem preservedMessages : Specs.ToolHistory.preservedMessages :=
  @LeanPi.Transcript.closePending_kept

theorem onlyActsAfterCreatingLock : Specs.LockClient.onlyActsAfterCreatingLock :=
  @LeanPi.Lock.real_acts_after_mkdir

theorem credentialsCommitFollowsCheck : Specs.LockClient.credentialsCommitFollowsCheck :=
  @LeanPi.Lock.real_commit_after_verify

theorem releaseChecksOwnership : Specs.LockClient.releaseChecksOwnership :=
  @LeanPi.Lock.releaseRemove_after_check

theorem staleRemovalChecksAge : Specs.LockClient.staleRemovalChecksAge :=
  @LeanPi.Lock.removeStale_after_stale_stat

theorem configurationRetriesBounded : Specs.LockClient.configurationRetriesBounded :=
  @LeanPi.Lock.config_attempts_le

theorem credentialsRenewAtTwoSeconds : Specs.LockClient.credentialsRenewAtTwoSeconds :=
  @LeanPi.Lock.real_auth_touch_when_due

theorem oneRunAtATime : Specs.PromptRuns.oneRunAtATime :=
  @SpecProofs.oneRunAtATime

theorem workerEntrySingleFlight : Specs.Secondary.PromptAdmission.workerEntrySingleFlight :=
  @LeanPi.Lifecycle.real_runBegin_single

theorem promptStartSingleFlight : Specs.Secondary.PromptAdmission.promptStartSingleFlight :=
  @LeanPi.Lifecycle.real_start_single

end LeanPiProofs
