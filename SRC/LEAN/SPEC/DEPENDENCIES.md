# Spec dependencies

Generated from the elaborated proofs by `SRC/TOOLS/SpecGraph.lean`. An edge points from
a spec to a spec whose proof it uses. Root specs are primary. A used spec is primary only
if its category README explains the promotion.

34 specs, 31 primary (0 promoted), 3 secondary.

| Spec | Class | Uses | Used by | Wraps |
| --- | --- | --- | --- | --- |
| `CredentialEntries.otherCredentialEntries` | PRIMARY | — | — | `LeanPi.Auth.siblings_of_check` |
| `CredentialsLocks.credentialsFreshnessConditions` | PRIMARY | — | — | `AuthLockKernel.fresh_of_conditions_production` |
| `CredentialsLocks.productionCredentialsLocks` | PRIMARY | — | — | `AuthLockKernel.safe_production` |
| `LockClient.configurationRetriesBounded` | PRIMARY | — | — | `LeanPi.Lock.config_attempts_le` |
| `LockClient.credentialsCommitFollowsCheck` | PRIMARY | — | — | `LeanPi.Lock.real_commit_after_verify` |
| `LockClient.credentialsRenewAtTwoSeconds` | PRIMARY | — | — | `LeanPi.Lock.real_auth_touch_when_due` |
| `LockClient.onlyActsAfterCreatingLock` | PRIMARY | — | — | `LeanPi.Lock.real_acts_after_mkdir` |
| `LockClient.releaseChecksOwnership` | PRIMARY | — | — | `LeanPi.Lock.releaseRemove_after_check` |
| `LockClient.staleRemovalChecksAge` | PRIMARY | — | — | `LeanPi.Lock.removeStale_after_stale_stat` |
| `PackageSources.parsedPackageSource` | PRIMARY | — | — | `LeanPi.PackageSource.parse_safe` |
| `ProjectTrust.untrustedProjectAccess` | PRIMARY | — | — | `LeanPi.Settings.mintAccess_untrusted` |
| `ProjectTrust.untrustedProjectInputs` | PRIMARY | — | — | `LeanPi.Settings.projectInputs_untrusted` |
| `PromptRuns.abortPreservesQueues` | PRIMARY | — | — | `LeanPi.Lifecycle.real_abort_stops_run` |
| `PromptRuns.clearAndAbort` | PRIMARY | — | — | `LeanPi.Lifecycle.real_interrupt_clears` |
| `PromptRuns.compactionEndsItsOwnTask` | PRIMARY | — | — | `LeanPi.Lifecycle.real_compactEnd_own` |
| `PromptRuns.continuationHasMessages` | PRIMARY | — | — | `LeanPi.Lifecycle.real_continue_delivers` |
| `PromptRuns.holdsShellRecords` | PRIMARY | — | — | `LeanPi.Lifecycle.real_record_held` |
| `PromptRuns.oneRunAtATime` | PRIMARY | `Secondary.PromptAdmission.promptStartSingleFlight`, `Secondary.PromptAdmission.workerEntrySingleFlight` | — | `SpecProofs.oneRunAtATime` |
| `PromptRuns.orderedSettlement` | PRIMARY | — | — | `LeanPi.Lifecycle.real_settled_once` |
| `PromptRuns.promptExcludesManualCompaction` | PRIMARY | — | — | `LeanPi.Lifecycle.real_exclusion` |
| `PromptRuns.queuedMessagesAccountedFor` | PRIMARY | — | — | `LeanPi.Lifecycle.real_conservation` |
| `PromptRuns.settlementAfterShellRecords` | PRIMARY | — | — | `LeanPi.Lifecycle.real_settled_after_flush` |
| `Secondary.PromptAdmission.promptStartSingleFlight` | SECONDARY | — | `PromptRuns.oneRunAtATime` | `LeanPi.Lifecycle.real_start_single` |
| `Secondary.PromptAdmission.workerEntrySingleFlight` | SECONDARY | — | `PromptRuns.oneRunAtATime` | `LeanPi.Lifecycle.real_runBegin_single` |
| `Secondary.Session.projectEntriesWithAnchor` | SECONDARY | — | `SessionHistory.sessionContextEdits` | `LeanPi.Session.projectEntries_split` |
| `SessionHistory.sessionBranchBound` | PRIMARY | — | — | `LeanPi.Session.activeEntries_fuel` |
| `SessionHistory.sessionCompactionWithoutAnchor` | PRIMARY | — | — | `LeanPi.Session.projectEntries_noAnchor` |
| `SessionHistory.sessionContextEdits` | PRIMARY | `Secondary.Session.projectEntriesWithAnchor` | — | `LeanPi.Session.visibleEntries_split` |
| `SessionHistory.sessionTreeAfterInsert` | PRIMARY | — | — | `LeanPi.Session.insert_wellFormed` |
| `SettingsAndTrustLocks.productionSettingsAndTrustLocks` | PRIMARY | — | — | `ConfigLockKernel.safe_production` |
| `ToolHistory.pairedToolResults` | PRIMARY | — | — | `LeanPi.Transcript.closePending_paired` |
| `ToolHistory.preservedMessages` | PRIMARY | — | — | `LeanPi.Transcript.closePending_kept` |
| `ToolPermission.guardAgreement` | PRIMARY | — | — | `LeanPi.Guard.firstDenial_none` |
| `ToolPermission.toolCallAdmission` | PRIMARY | — | — | `LeanPi.Guard.checkGate_ok` |
