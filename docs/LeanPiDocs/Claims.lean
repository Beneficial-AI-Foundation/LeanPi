import VersoManual
import LeanPi.AuditCanary
import LeanPi.Auth
import LeanPi.Guard
import LeanPi.Interactive
import LeanPi.Lifecycle
import LeanPi.LifecycleTheorems
import LeanPi.LifecycleTraces
import LeanPi.Lock
import LeanPi.PackageSource
import LeanPi.Session
import LeanPi.Settings
import LeanPi.Tools.Bash
import LeanPi.Transcript
import LeanPi.TranscriptTheorems
import LeanPi.Types

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open LeanPi

#doc (Manual) "Claims Table" =>
%%%
tag := "claims"
%%%

This table lists every formal-verification claim in the repository at commit `6c405e4`: the five phase-1 properties (`P1`–`P5`), the witness and constructor audit, and every row of `FV-LEDGER.md` (`L1`–`L9`, `R1`–`R8`, `T1`–`T4`, `K1`–`K7`).
Evidence kinds follow {ref "evidence"}[What "Verified" Means Here]: *(a) Lean theorem*, *(b) Veil model check*, *(c) Trusted assumption*, and *(d) Test*.
Rows that are pinned as failing on the production kernel (`L6`, `R3`, matching Pi 1.5.2) or failing in the model (`P5`, `K3`, `K6`, reflecting Pi's lock behaviour) say so plainly in the claim column.

:::table +header (align := left)
*
  * Row
  * Plain-English claim
  * Evidence kind
  * Where (file and declaration)
  * What stays trusted
  * Limits

*
  * *P1*
  * When the trust decision is `false`, private `mintAccess` returns no {name}`Settings.ProjectAccess`. {name}`Settings.load` therefore supplies no project settings to private `resolve` and no witness for project resource roots. Startup reads `sessionDir` separately.
  * *(a) Lean theorem* + witness and constructor audit + source lint + *(d) Test* (`ResourceTests.lean`, `tests/datasafety.py`, `tests/packages.py`).
  * `LeanPi/Settings.lean`: {name}`Settings.ProjectAccess`, {name}`Settings.projectInputs`, {name}`Settings.projectInputs_untrusted`, {name}`Settings.mintAccess_untrusted`, {name}`Settings.Config.projectTrusted`. Axioms and forgery pins in `LeanPi/Verified.lean`. Audit in `LeanPi.lean` (`Audit.witnesses`). `projectInputs` call-site limit and `PROJECT_DIR_LITERALS` in `scripts/fv-check.sh`.
  * {name}`Settings.load` passes the real trust decision (derived from `override`, `storedTrust`, and the global `defaultProjectTrust` setting) to private `mintAccess`. Global settings and global resource roots stay trusted. The `".pi"` / `".agents"` literal lint counts matching lines per file and is textual.
  * Startup reads `.pi/settings.json` before the trust decision and uses its `sessionDir` even when untrusted (Pi parity, `LeanPi/Settings.lean:279,294-296`). Private `readConfig` may create a lock directory when `.pi/settings.json` or its lock exists (`LeanPi/Settings.lean:92-94,279`). `AGENTS.md` / `CLAUDE.md` (`LeanPi/Prompt.lean:6-24,53`) and Powerline's `git` call in `cwd` (`LeanPi/Powerline.lean:255-282`) are outside this gate.

*
  * *P2*
  * A model-issued tool call runs only with a {name}`Guard.Permit` minted by {name}`Guard.authorizeCall` after {name}`Guard.checkGate` and {name}`Guard.firstDenial` pass (not truncated, not aborted before or after guards, known tool, every guard returned `none` without throwing).
  * *(a) Lean theorem* + witness and constructor audit + *(d) Test* (`AgentTests.lean`, `tests/extensions.py`).
  * `LeanPi/Guard.lean`: {name}`Guard.Permit`, {name}`Guard.Rejection`, {name}`Guard.firstDenial`, {name}`Guard.firstDenial_none`, {name}`Guard.checkGate`, {name}`Guard.checkGate_ok`, {name}`Guard.authorizeCall`. `LeanPi/Tools.lean` (`Tools.run`) and `LeanPi/Tools/*.lean`. `LeanPi/Agent.lean` (private `execute`). Pins in `LeanPi/Verified.lean`. Audit in `LeanPi.lean`. Call-site limits in `scripts/fv-check.sh`.
  * The `IO` body of {name}`Guard.authorizeCall` (which converts a throwing guard into a denial). `Agent.execute` passes every active extension's `toolCall` guard. Guard and extension bodies stay trusted. {name}`Guard.firstDenial` is proved on `Id` and trusted to behave the same in `IO`. `tool_result` hooks (`Extension.afterToolCall`) fail open (Pi parity).
  * Covers model-issued tool calls only. RPC `bash` calls {name}`Tools.executeBash` without a permit (`LeanPi/Rpc.lean`, allow-listed in `scripts/fv-check.sh:63`). Does not verify what a permitted tool does once it runs.

*
  * *P3*
  * Replacing `auth.json` requires a {name}`Auth.CheckedSplice` from {name}`Auth.checkSplice` confirming both locked and candidate texts parse as duplicate-free JSON objects, `provider` is ASCII, every sibling keeps its raw key and value text, the target holds `value.map Json.compress`, and every UTF-8 byte outside the target entry and its adjacent comma and whitespace (BOM included) is unchanged.
  * *(a) Lean theorem* + proof-carrying runtime checker + witness and constructor audit + build-time `#guard` and `#eval` checks + *(d) Test* (`OAuthTests.lean`, `tests/oauth.py`, `tests/datasafety.py`).
  * `LeanPi/Auth.lean`: {name}`Auth.CheckedSplice`, {name}`Auth.checkSplice`, {name}`Auth.siblings_of_check`, {name}`Auth.parseDoc`, {name}`Auth.rawMembers`, {name}`Auth.rawLookup`, {name}`Auth.outsideTarget`, private `writeEntries`. `LeanPi/Compat/Json.lean`: {name}`Compat.Json.parse`. Pins in `LeanPi/Verified.lean`. Audit in `LeanPi.lean`.
  * {name}`Auth.scanObject` and {name}`Auth.rawMembers` offset scanner. {name}`Compat.Json.parse` checks rejecting duplicate keys and positive exponents above `100,000`. `partial` `Json.compress`. Private `writeEntries` IO body binding the witness to the locked text. POSIX `rename` atomicity. The lock (P5, K1).
  * Rejects non-ASCII provider names. Does not prove `editEntry` itself. If `checkSplice` rejects an edit, `auth.json` stays untouched and login or refresh retains a recovery file holding only `{provider: value}`. Does not cover private `ensureAuthFile`, which creates `{}` when `auth.json` is absent.

*
  * *P4*
  * For every input string, every git source returned by {name}`PackageSource.parse` has `g.segments.all validPart = true`, `g.path = "/".intercalate g.segments`, one of the six allowed URL prefixes (`https://`, `http://`, `ssh://`, `git://`, `file://`, `git@`), and no ref starting with `-`. Every npm spec returned is non-empty and does not start with `-`.
  * *(a) Lean theorem* + build-time `#guard` checks + *(d) Test* (`tests/packages.py`).
  * `LeanPi/PackageSource.lean`: {name}`PackageSource.parse`, {name}`PackageSource.parse_safe`, {name}`PackageSource.validPart`, {name}`PackageSource.Git`. Axioms pinned in `LeanPi/Verified.lean`.
  * `git` and `npm` argument handling. Symlink checks on disk (`managedPath` in `LeanPi/Packages.lean`).
  * Checks path segments as text only. Symlinks on disk are not covered (`LeanPi/PackageSource.lean:178`). Local sources are unrestricted. Leading `-` is excluded on hosts, refs, and `ssh://` authorities, not on arbitrary path segments.

*
  * *P5*
  * Explicit-state model of the `auth.json.lock` directory protocol between LeanPi ({name}`Lock.lockStep` with {name}`Lock.LockConfig.auth`) and Pi 1.5.2. *Pinned model failures on Pi and mixed-refresher schedules*: Run 1 (Pi startup reader + Pi writer + Pi refresher, zero stall) fails a Pi lock invariant. Run 2 (LeanPi refresher + Pi startup reader + Pi writer, zero stall) passes all invariants. Run 3 includes LeanPi's refresher, Pi's refresher, and Pi's startup reader: freshness passes in `774,782` states, while separate checks find a lock violation and token reuse after Pi's startup reader removes Pi's refresher lock. In the threshold mix (LeanPi refresher + Pi startup reader + Pi writer), all invariants hold up to 8 ticks, a lock invariant and a data invariant fail at 9 (freshness holds), and freshness fails at 10.
  * *(b) Veil model check* (`#model_check interpreted`, pinned with `#guard_msgs`, bound to {name}`Lock.lockStep` in stage C, row K1, D24).
  * `LeanPiSpec/AuthLock.lean` (Run 2: `100,096` states. Run 3 freshness: `774,782` states. `noTouch`: `877,641` states. Canaries and teeth mutants `skipOwnershipCheck`, `noRenewBeforeCommit`, `noTouch`). `LeanPiSpecSlow/AuthLockThreshold.lean` (LeanPi refresher + Pi startup reader + Pi writer: 8 ticks `5,487,352` states, 9 ticks freshness `7,181,163` states, 9 ticks a lock invariant and a data invariant fail, 10 ticks freshness fails). `LeanPi/Lock.lean`: {name}`Lock.lockStep`, {name}`Lock.LockConfig.auth`.
  * Hand-written model of Pi's `auth-storage.js` and `proper-lockfile` 4.1.2. `LeanPi/Auth.lean` and `LeanPi/OAuth.lean` shell spans pinned in `CITED_SPANS`. Atomic `mkdir`, millisecond mtimes, 1 s ticks, and bounded stalls.
  * Checked finite instances only (one operation per process, 63-bit hash collision bound `< 3 × 10^-6` for threshold runs and `< 10^-7` for Runs 2–3, D13). Whole ticks differ from real time: a stall under 8 s (for example 7.95 s after a 2.1 s mtime) can fail (`DESIGN.md:27`). The model combines Pi's post-`mkdir` mtime probe into one action, assumes the probe runs, allows same-tick retries without Pi's retry limit, and omits four-process runs, partial in-place writes, absent `auth.json` at start, splice rejection, Pi exit cleanup, and network drops after server token spend (`LeanPiSpec/AuthLock.lean:43-61,112-122`).

*
  * *Audit*
  * Witness and constructor audit across every `LeanPi.*` module and `Main`: for the four ordinary witnesses ({name}`AuditCanary`, {name}`Guard.Permit`, {name}`Settings.ProjectAccess`, {name}`Auth.CheckedSplice`), the audit pins the allowed minters and generated constructor referrers. For the two kernel states ({name}`Lifecycle.LifecycleState`, {name}`Lock.LockClient`), it permits constructor references throughout the kernel module and in designated proof-module theorems and matchers, and checks callers outside those exceptions. No scanned declaration is `unsafe`, uses `implemented_by`, registers an initializer, or uses non-standard axioms. Every `@[extern]` declaration is opaque with an exact pinned signature.
  * Build-time elaborated-term metaprogram audit (`#eval LeanPi.Audit.run`) + `#guard_msgs` axiom and forgery pins + static source checks.
  * `LeanPi.lean` (`LeanPi.Audit.run`, `LeanPi.Audit.witnesses`, `LeanPi.Audit.foreign`). `LeanPi/AuditCanary.lean` ({name}`AuditCanary`, {name}`AuditCanary.mint`). `LeanPi/Verified.lean`. `scripts/fv-check.sh`.
  * Lean 4.35.0 kernel, elaborator, and compiler. Human review of the 33 pinned `@[extern]` signatures (`LeanPi.lean:176-209`) and 10 `EXTERN_FILES`. C shim (`c/shim.c`, `c/tui.c`, `c/frontmatter.c`) matching those signatures.
  * Targets Lean 4.35.0. Toolchain upgrades may rename generated constants. `check_kernel_state` in `scripts/fv-check.sh` is syntactic and does not expand type aliases (`FV-LEDGER.md:26`). Source checks scan `LeanPi/` and `Main.lean`, not `tests/`.

*
  * *L1*
  * Single flight: if `running = true`, `runBegin` returns `alreadyRunning`. If `busy = true`, `start` returns `rejectedBusy`. Both refusals leave the kernel state unchanged.
  * *(a) Lean theorem* (kernel binding, canary + mutant `runIgnoresRunning`).
  * `LeanPi/LifecycleTheorems.lean`: {name}`Lifecycle.real_runBegin_single`, {name}`Lifecycle.real_start_single`. `LeanPi/Lifecycle.lean`: {name}`Lifecycle.lifecycleStep`. Axioms in `LeanPi/Verified.lean`. Traces in `LeanPi/LifecycleTraces.lean`.
  * `Std.Mutex` exclusion. The caller acts on the returned effect.
  * Step lemmas over {name}`Lifecycle.lifecycleStep` `.real`. Does not prove that caller IO obeys the effect.

*
  * *L2*
  * Manual compaction exclusion: in every reachable kernel state, an admitted RPC or interactive prompt (`busy = true`) never overlaps manual compaction (`manual = true`) through admission release.
  * *(a) Lean theorem* (kernel binding) + *(b) Veil model check* (`exclusion` on ghost task state, canary + mutant `compactIgnoresBusy`).
  * `LeanPi/LifecycleTheorems.lean`: {name}`Lifecycle.real_exclusion`. `LeanPi/Verified.lean` (axioms). `LeanPi/LifecycleTraces.lean`. `LeanPiSpec/Lifecycle.lean` (combined `10,461,506` states, two-compact `3,919` states). Interactive admission and release pinned at `LeanPi/InteractiveProvider.lean:68-70,243-253`.
  * `Std.Mutex` exclusion. The RPC reader handles one command at a time. Cited IO spans in `CITED_SPANS`.
  * End notifications (`compaction_end`) and RPC command responses can follow admission release once inner compaction starts (D17). Covers manual compaction only. Threshold and overflow compaction run inside an active prompt.

*
  * *L3*
  * RPC abort: `.abort` preserves both queues. If the kernel is busy, it sets `abortRequested = true`. Once set, the flag persists until the next `.start`. While it is set, `.settle` cannot continue, any settlement it emits reports `aborted = true`, and an admitted `.runBegin` starts cancelled.
  * *(a) Lean theorem* (kernel binding) + *(b) Veil model check* (`abort_stops_run`, `retry_cancelled`, canaries + mutant `abortForgotten`).
  * `LeanPi/LifecycleTheorems.lean`: {name}`Lifecycle.real_abort_stops_run`. `LeanPi/Verified.lean` (axioms). `LeanPi/LifecycleTraces.lean`. `LeanPiSpec/Lifecycle.lean` (`canary_retry_cancel`, combined `10,461,506` states).
  * `Std.Mutex` exclusion. `Runtime.cancelled` is lock-free for readers (D11).
  * Covers the settlement continuation claim. Inside an active turn (`LeanPi/Agent.lean:220-227`), cancellation is read before separate steering and follow-up drains, so a reader abort between read and drain can still precede a queued message emission (D2).

*
  * *L4*
  * Interactive interrupt: for every kernel state, applying `.clear` then `.abort` leaves both queues empty and `cancelled = true`.
  * *(a) Lean theorem* (kernel binding, canary + mutant `clearKeepsFollowUp`).
  * `LeanPi/LifecycleTheorems.lean`: {name}`Lifecycle.real_interrupt_clears`. `LeanPi/Verified.lean` (axioms). `LeanPi/LifecycleTraces.lean`. Call site at `LeanPi/Interactive.lean:493-494` (`CITED_SPANS`).
  * The terminal UI calls `clearPending` and then `abort` (`LeanPi/Interactive.lean`, not modelled).
  * Proves the two-step kernel trace `[.clear, .abort]`. The terminal UI itself is not modelled.

*
  * *L5*
  * Queue conservation: over every event sequence from any kernel state, the multiset of messages accepted plus initial queued messages is a permutation of messages released (by drain, continuation, or clear) plus remaining queued messages.
  * *(a) Lean theorem* (kernel binding, canary + mutant `drainKeeps`).
  * `LeanPi/LifecycleTheorems.lean`: {name}`Lifecycle.real_conservation`. `LeanPi/Verified.lean` (axioms). `LeanPi/LifecycleTraces.lean`.
  * `Std.Mutex` exclusion.
  * Conservation ends at kernel handoff (D29). If appending the handed-off message to the session fails, LeanPi drops it without requeuing. Makes no claim about which run consumes a message left queued after an error (L6).

*
  * *L6*
  * Continuations belong to their run: a settlement reported as not aborted leaves both queues empty. *Failing on the production kernel (kept, as in Pi, D4, D29)*: a failed prompt settles as `aborted = false` with messages still queued.
  * *Pinned failing trace* on production kernel + *(a) Lean theorem* for passing variant {name}`Lifecycle.reportsQueued` (kernel binding, canary + mutant `settleIgnoresQueue`).
  * `LeanPi/LifecycleTraces.lean` (failing traces including {name}`Lifecycle.Traces.steeringAcrossRuns`, canary, mutant). `LeanPi/LifecycleTheorems.lean`: {name}`Lifecycle.reportsQueued`, {name}`Lifecycle.reportsQueued_continuations` (axioms in `LeanPi/Verified.lean`).
  * `Std.Mutex` exclusion.
  * Production matches Pi's escaping-error settlement behaviour (D4). Enabling `failReportsQueued := true` in {name}`Lifecycle.Variant.real` makes the property hold.

*
  * *L7*
  * For every event sequence without `.abandon` from a state with `owed = 0`, acknowledged starts and settlements strictly alternate. Each start owns at most one settlement before the next start.
  * *(a) Lean theorem* (kernel binding) + *(b) Veil model check* (`settlement_order`, canary + mutant `startIgnoresBusy`).
  * `LeanPi/LifecycleTheorems.lean`: {name}`Lifecycle.real_settled_once`, {name}`Lifecycle.Alternates`. `LeanPi/Verified.lean` (axioms). `LeanPi/LifecycleTraces.lean`. `LeanPiSpec/Lifecycle.lean`.
  * RPC emits `started` acknowledgements and settlements inside the kernel step's critical section ({name}`Agent.Queues.applyWith`). This assumes a working RPC output channel.
  * L7 covers RPC settlement order on traces without `.abandon`. In RPC, `.abandon` marks a failed acknowledgement write. Interactive prompt callbacks use `.abandon` on exit. L9 checks eventual RPC settlement separately under D14.

*
  * *L8*
  * Bash records: when `.record r` reaches a busy kernel, it appends `r` after the records already held. In a reachable state, a settlement requires an empty held list except on the failed-write event `.fail a false`.
  * *(a) Lean theorem* (kernel binding) + *(b) Veil model check* (`bash_flushed`, canary + mutant `recordIgnoresBusy`).
  * `LeanPi/LifecycleTheorems.lean`: {name}`Lifecycle.real_record_held`, {name}`Lifecycle.real_settled_after_flush`. `LeanPi/Verified.lean` (axioms). `LeanPi/LifecycleTraces.lean`. `LeanPiSpec/Lifecycle.lean`.
  * The session file accepts the writes (for flush before settlement).
  * Ordering applies to `.record` events reaching the kernel, not task completion order before `Runtime.recordBash` (`LeanPi/Rpc.lean:294-300`). When writing held records fails (`.fail a false`), LeanPi restores the unwritten suffix and still settles (unlike Pi, which retains the whole list and skips settlement, D5).

*
  * *L9*
  * Eventual settlement: in the two checked finite instances, once input stops and under finite work, a returning provider, and fair scheduling (D14), every acknowledged prompt settles.
  * *(b) Veil model check* (two `#temporal_check [settles] interpreted` runs, kernel and model binding, canary `canary_settles` + mutant `continueWhenEmpty`).
  * `LeanPiSpec/Lifecycle.lean`: run 1 (two prompts, one queued message, abort, throw, one retry: `60,318` product states) and run 2 (one prompt, one queued message, one tool-call reply, one bash, `clear_queue`, `compact`: `87,993` product states). No state constraints. Finite budgets bound each instance.
  * Thread control flow between kernel calls (`CITED_SPANS`). D14's fairness and finiteness assumptions (weak fairness on every action except the reader's choice of next command).
  * Checked finite instances only. 63-bit fingerprint collision bound `< 10^-7` (D13). Runs keep retry and auto-compaction settings fixed and omit more than one retry per run, retry delays, threshold or overflow compaction, `Terminal.interrupted`, output and session-file write failures (except the abstract escaping prompt failure), `all` queue mode, and session switch or reset (D14, `LeanPiSpec/Lifecycle.lean:60-67`).

*
  * *R1*
  * After an RPC abort, the run continued with a queued follow-up. LeanPi fixed this race as in Pi (D2). Under the lifecycle mutex, LeanPi records the kernel abort before setting the external flag. If abort acquires the mutex before settlement claims the follow-up, settlement leaves that follow-up queued.
  * *(b) Veil model check* + *(a) Lean theorem* + pinned kernel traces + *(d) Test* (`tests/rpc.py`, kernel and model binding, canary + mutant `abortForgotten`).
  * `LeanPiSpec/Lifecycle.lean` (old `abortContinues := true` fails. Production passes in `7,354` states and combined `10,461,506` states). `LeanPi/LifecycleTheorems.lean`: {name}`Lifecycle.real_abort_stops_run`. `LeanPi/LifecycleTraces.lean` (including {name}`Lifecycle.Traces.lateAbortRecord`). `tests/rpc.py`.
  * As L3 (`Std.Mutex` exclusion, `Runtime.cancelled` lock-free for readers, `CITED_SPANS`).
  * Combined run 63-bit hash collision bound `< 6.0 × 10^-6` (D13). Covers the settlement claim. The in-turn drain window at `LeanPi/Agent.lean:220-227` (D2) remains.

*
  * *R2*
  * LeanPi used to acknowledge the next prompt before the failed prompt settled. LeanPi fixed this race by clearing `busy` and emitting settlement in one kernel step under the lifecycle mutex. Pi prevents the same interleaving when no extension handles `agent_settled` (D3).
  * *(b) Veil model check* + *(a) Lean theorem* + pinned kernel traces (kernel and model binding, canary + mutant `startIgnoresBusy`).
  * `LeanPiSpec/Lifecycle.lean` (`splitFail := true` fails. Production passes in `42` states and combined `10,461,506` states). `LeanPi/LifecycleTheorems.lean`: {name}`Lifecycle.real_settled_once`. `LeanPi/LifecycleTraces.lean`.
  * As L7.
  * No deterministic macOS replay (window lies between two statements of the failing task). LeanPi has no `agent_settled` extension hook (D3).

*
  * *R3*
  * Race (*failing on the production kernel, confirmed and kept as in Pi, D4*): an error escaping the agent call leaves a message queued during its run, with a settlement reported as not aborted.
  * *(b) Veil model check* (pinned failing on production kernel, passing variant `failReportsQueued := true` in `175` states) + pinned kernel traces (kernel and model binding, canary + mutant `settleIgnoresQueue`).
  * `LeanPiSpec/Lifecycle.lean` pins the `continuations` violation and the passing `failReportsQueued := true` run in `175` states. `LeanPi/LifecycleTraces.lean` pins concrete failing kernel traces under `Variant.real`.
  * As L6.
  * Kept deliberately for Pi parity on escaping errors (D4).

*
  * *R4*
  * Race (fixed on successful appends as in Pi, D5): a failed prompt settled without writing held bash records. Production now flushes held records before settlement under the lifecycle mutex.
  * *(b) Veil model check* + *(a) Lean theorem* + pinned traces + *(d) Test* (moved-file fixture in `tests/rpc.py`, kernel and model binding, canary + mutant `settleSkipsBash`).
  * `LeanPiSpec/Lifecycle.lean` (`failKeepsBash := true` fails. Production passes in `50` states and combined `10,461,506` states). `LeanPi/LifecycleTheorems.lean`: {name}`Lifecycle.real_settled_after_flush`. `LeanPi/LifecycleTraces.lean`. `tests/rpc.py`.
  * As L8.
  * On append failure, LeanPi restores the unwritten suffix and still settles. The moved-file fixture checks LeanPi's settlement and later recovery of held records. D5 cites the Pi source that retains the whole list and skips settlement. The Veil check assumes successful appends. The flush-order theorem excludes `.fail _ false`, the settlement event used after a held-record write fails.

*
  * *R5*
  * Race (refuted, D7): bash records and session commands appending during RPC `compact` (`busy = false`) are not lost, because compaction commits on the live session after them and projection keeps eligible entries between `firstKeptEntryId` and the compaction.
  * *(a) Lean theorem* (row T4) + build-time `#guard` checks + model canary (production function binding, canary + mutant `fromCompactionOnly`).
  * `LeanPi/Session.lean`: {name}`Session.projectEntries_split` and `R5` `#guard`s. `LeanPiSpec/Lifecycle.lean` (`canary_compacts`). Pinned commit path: `LeanPi/RpcSession.lean:59-64,216-257` and `LeanPi/InteractiveCompaction.lean:163`.
  * {name}`Session.append` file IO. Pinned commit path (`Runtime.appendEntry` reads, appends, and updates live session under mutex).
  * Here `firstKeptEntryId` names an earlier entry on the active branch. Projection keeps eligible entries (non-system, non-earlier-compaction) from that anchor up to the compaction. Relies on file IO succeeding.

*
  * *R6*
  * Race (refuted, D8): interactive compaction cannot lose a concurrent session write, because every session-changing command is refused while the worker runs and interactive prompt and manual compaction take kernel admission.
  * Build-time `#guard` check over production function + kernel admission (production function binding, canary + mutant `busyCommands.erase`).
  * `LeanPi/Interactive.lean`: {name}`Interactive.busyCommands`, {name}`Interactive.refusedWhileRunning`. `LeanPi/Verified.lean` (`R6` `#guard`s). Admission pinned at `LeanPi/InteractiveProvider.lean:68-70,243-253`.
  * Terminal UI key handling (cycle keys check `!state.running`, menus open only from commands), cited in D8 and `CITED_SPANS`, not modelled. Atomic `IO.Ref` reads.
  * The terminal UI itself is not formally modelled.

*
  * *R7*
  * Race (found by the model, fixed as in Pi, D6): a `clear_queue` between a run's decision to continue and its drain started an empty turn. Production now drains continuation messages in the same kernel `.settle` step.
  * *(a) Lean theorem* + *(b) Veil model check* + pinned kernel traces (kernel and model binding, canary + mutant `continueWhenEmpty`).
  * `LeanPi/LifecycleTheorems.lean`: {name}`Lifecycle.real_continue_delivers` (axioms in `LeanPi/Verified.lean`). `LeanPiSpec/Lifecycle.lean` (`separateDrain := true` fails. Production passes in `326` states and combined `10,461,506` states). `LeanPi/LifecycleTraces.lean`.
  * As L5.
  * No deterministic macOS replay (window lies between two kernel steps of the prompt task). On steering continuations, LeanPi emits `queue_update` after `agent_start` and before the first user message (D6).

*
  * *R8*
  * Race (found by the model, fixed by generation-checked cleanup, a deliberate divergence from concurrent Pi commands, D17): a `compact` task's late `finally` ended a newer compaction, allowing a prompt to start during it. Production now numbers compactions (`compactGen`) and clears compaction flags only for the latest generation.
  * *(a) Lean theorem* + *(b) Veil model check* + pinned traces (kernel and model binding, canary `canary_stale_compact` + mutant `staleCompactEnd`).
  * `LeanPi/LifecycleTheorems.lean`: {name}`Lifecycle.real_compactEnd_own` (axioms in `LeanPi/Verified.lean`). `LeanPiSpec/Lifecycle.lean` (`staleCompactEnd := true` fails. Two-prompt, two-compact production run passes in `3,919` states). `LeanPi/LifecycleTraces.lean` ({name}`Lifecycle.Traces.staleEnd`).
  * As L2.
  * No deterministic macOS replay (window lies between a compact task's response and its `finally`). Deliberately diverges from Pi's shared `_compactionAbortController` cleanup under concurrent commands (D17).

*
  * *T1*
  * {name}`Transcript.closePending` is pure (caller passes the timestamp). At the end of a supplied or prepared history, {name}`Transcript.closePending` inserts a synthetic error result ({name}`Transcript.missingResult`) for each call still pending from a finished assistant reply (fixed, as in Pi, D19). Normal crash resume already appends a user message that closes the old batch.
  * Production function fix + build-time `#guard` failing (`closeTrailing := false`), verdict, canary, and mutant (`closeTrailing`), backed by T2 theorems.
  * `LeanPi/Transcript.lean`: {name}`Transcript.closePending`, {name}`Transcript.missingResult`. `LeanPi/TranscriptTheorems.lean`: {name}`Transcript.DistinctCalls` and `T1` `#guard`s.
  * Distinct full call ids in each finished assistant reply (for pairing) and distinct wire ids (for wire serialization, D21).
  * LeanPi validates neither full-id nor wire-id uniqueness. `call_x|fc_1` and `call_x|fc_2` both map to `call_x` under {name}`ToolCall.wireId` (`LeanPi/Types.lean:313`), unlike Pi's Chat Completions normalizer (D21).

*
  * *T2*
  * Tool-call pairing: assuming distinct full call ids in each finished assistant reply ({name}`Transcript.DistinctCalls`), {name}`Transcript.closePending` returns a {name}`Transcript.Paired` history where held system messages follow results and nothing except tool results and unfinished assistant messages is dropped.
  * *(a) Lean theorem* (production function binding, canary + mutant `keepUnmatched`).
  * `LeanPi/TranscriptTheorems.lean`: {name}`Transcript.closePending_paired`, {name}`Transcript.closePending_kept`, {name}`Transcript.Paired`, {name}`Transcript.openAfter`. Axioms in `LeanPi/Verified.lean`.
  * Distinct full call ids in each finished reply (pairing theorem) and distinct wire ids for wire serialization (D21).
  * Drops unmatched tool results, unlike Pi, which keeps every result (D20). LeanPi validates neither full-id nor wire-id uniqueness, and provider wire serialization after {name}`Transcript.closePending` is not proved.

*
  * *T3*
  * Session tree well-formedness: from any {name}`Session.WellFormed` state, a successful private `Session.insert` preserves unique non-empty ids, parents before children ({name}`Session.Ordered`), and exact `byId` lookup. For a well-formed session, extra fuel beyond `entries.size + 1` in {name}`Session.activeEntries` returns the same branch.
  * *(a) Lean theorem* + build-time fixture equivalence `#guard` against `activeEntriesLoop` (production function binding, canary + mutant `checkParent`).
  * `LeanPi/Session.lean`: {name}`Session.WellFormed`, {name}`Session.Ordered`, {name}`Session.insert_wellFormed`, {name}`Session.activeEntries`, {name}`Session.activeEntries_fuel`. Axioms in `LeanPi/Verified.lean`. Fixture: `tests/fixtures/session-v3.jsonl` (D22).
  * JSON parsing of `id`, `parentId`, `type`, and `timestamp`. Every session starts empty and grows only through `insert` (`parse`, `load`, `fork`, `append`).
  * Covers in-memory {name}`Session.State`. Does not model concurrent session-file edits across processes or an external in-place restore (`DESIGN.md:25`).

*
  * *T4*
  * Session projection: when `firstKeptEntryId` names an earlier entry on the active branch, {name}`Session.projectEntries` returns the last compaction, then eligible entries (not system messages or earlier compactions) from `firstKeptEntryId` up to it, then every later entry. {name}`Session.visibleEntries` removes entries deleted by a `context_edit` among them. A self, missing, or off-branch anchor keeps only the compaction and later entries before edits.
  * *(a) Lean theorem* (production function binding, canary + mutant `keepIneligible`).
  * `LeanPi/Session.lean`: {name}`Session.projectEntries`, {name}`Session.projectEntries_split`, {name}`Session.visibleEntries`, {name}`Session.visibleEntries_split`, {name}`Session.projectEntries_noAnchor`, {name}`Session.eligible`. Axioms in `LeanPi/Verified.lean`.
  * Converting each visible entry to a `Message` in {name}`Session.projected`.
  * Proves entry selection and ordering only. Does not prove JSON-to-`Message` decoding or content replacement inside {name}`Session.projected`.

*
  * *K1*
  * Unified lock client: `auth.json`, `settings.json`, and `trust.json` share {name}`Lock.lockStep` ({name}`Lock.LockConfig.auth`, {name}`Lock.LockConfig.config`), and stepping LeanPi's `auth.json` process through it keeps every `auth.json` verdict and stall bound (in the threshold mix of LeanPi refresher + Pi startup reader + Pi writer: holds to 8 ticks, a lock invariant and a data invariant fail at 9 while freshness holds, freshness fails at 10, D24).
  * *(b) Veil model check* (`#model_check interpreted`, kernel and model binding, canary `canary_lean_commits` + mutant `skipOwnershipCheck`, plus `noRenewBeforeCommit` and `noTouch`).
  * `LeanPi/Lock.lean`: {name}`Lock.lockStep`, {name}`Lock.LockConfig.auth`, {name}`Lock.LockConfig.config`, {name}`Lock.LockClient`. `LeanPiSpec/AuthLock.lean` (Run 2 — LeanPi refresher + Pi startup reader + Pi writer: `100,096` states. Run 3 — LeanPi refresher + Pi refresher + Pi startup reader, freshness: `774,782` states. `noTouch`: `877,641` states). `LeanPiSpecSlow/AuthLockThreshold.lean` (LeanPi refresher + Pi startup reader + Pi writer: 8 ticks `5,487,352` states, 9 ticks freshness `7,181,163` states, 9 ticks a lock invariant and a data invariant fail, 10 ticks freshness fails). No state constraints.
  * Pi's `auth-storage.js` and `proper-lockfile` 4.1.2 cited by line. `LeanPi/Auth.lean` and `LeanPi/OAuth.lean` shell spans pinned in `CITED_SPANS`. Atomic `mkdir`, millisecond mtimes, and 1 s ticks.
  * Finite instances only. 63-bit hash collision bound `< 3 × 10^-6` for threshold runs and `< 10^-7` for Runs 2–3 (D13). Whole ticks differ from real time (a stall under 8 s can fail, `DESIGN.md:27`). {name}`Auth.storeOAuth` can still create an empty `auth.json` before taking the lock. Same model omissions as P5 (`LeanPiSpec/AuthLock.lean:43-61,112-122`).

*
  * *K2*
  * Disjoint successful updates of current-schema `settings.json` keys by Pi and LeanPi both survive at zero stall when the file exists at the start.
  * *(b) Veil model check* (`#model_check interpreted`, kernel and model binding, canary `canary_both_commit` + mutant `ignoreHeldLock`).
  * `LeanPiSpec/ConfigLock.lean`: one write each, `attempts := 2`, `MaxPause := 0`, `startExists := true`, `trustFile := false`, no state constraints (`122` states). `LeanPi/Lock.lean`: {name}`Lock.lockStep`, {name}`Lock.LockConfig.config`.
  * Current-schema keys (Pi migrates legacy keys such as `queueMode` before merging, `settings-manager.js:281-305,449-454`). Pi's writer and `lockSync` (D26). `LeanPi/Settings.lean` shell spans (`CITED_SPANS`). Atomic write publication in the model (D28).
  * Zero stall only. `attempts := 2` instead of production's 10 (D25). 63-bit hash collision bound `< 10^-7` (D13). The model omits the read-only config client (`Settings.readConfig`), a failing Pi mtime probe, partial in-place writes (D28), and filesystem failures outside its listed cases (`LeanPiSpec/ConfigLock.lean:44-50`).

*
  * *K3*
  * Disjoint successful updates of `settings.json` by Pi and LeanPi both survive at zero stall when the file is absent at the start. *Pinned failure in the zero-stall model with an initially absent settings file (D23)*: Pi can compute its update before locking and later overwrite LeanPi's entry. The `piLockFirst` model variant passes in `122` states.
  * *(b) Veil model check* (pinned model failure with LeanPi's lock step and a hand-written Pi writer, passing Pi-model variant `piLockFirst := true` in `122` states, kernel and model binding, canary + mutant `ignoreHeldLock`).
  * `LeanPiSpec/ConfigLock.lean` (`startExists := false`, `trustFile := false`, `MaxPause := 0`, `attempts := 2`, `data_kept` fails, `piLockFirst := true` passes in `122` states).
  * As K2.
  * Reflects upstream Pi 1.5.2 ordering (`settings-manager.js:156-170`), checked in the model rather than by running the two programs together. `piLockFirst` switches the Pi model, not LeanPi code (D23). Same model omissions as K2.

*
  * *K4*
  * An unrelated `trust.json` write by Pi preserves the initial and LeanPi distrust values (`some false`) and Pi's entry at zero stall when the file exists at the start.
  * *(b) Veil model check* (`#model_check interpreted`, kernel and model binding, canary `canary_both_commit` + mutant `ignoreHeldLock`).
  * `LeanPiSpec/ConfigLock.lean`: `trustFile := true`, `startExists := true`, `MaxPause := 0`, `attempts := 2`, no state constraints (`122` states).
  * Pi's trust writer (`trust-manager.js:116-121,194-207`) and `lockSync` (D26). `LeanPi/Settings.lean` shell spans (`CITED_SPANS`). Atomic write publication in the model (D28).
  * Zero stall only. `attempts := 2` (D25). 63-bit hash collision bound `< 10^-7` (D13). The model omits the read-only config client, a failing Pi mtime probe, partial in-place writes (D28), and filesystem failures outside its listed cases (`LeanPiSpec/ConfigLock.lean:44-50`).

*
  * *K5*
  * Pi preserves LeanPi's stored `false` on an unrelated `trust.json` write at zero stall when `trust.json` is absent at the start.
  * *(b) Veil model check* (`#model_check interpreted`, kernel and model binding, canary `canary_both_commit` + mutant `ignoreHeldLock`).
  * `LeanPiSpec/ConfigLock.lean`: `trustFile := true`, `startExists := false`, `MaxPause := 0`, `attempts := 2`, no state constraints (`122` states).
  * As K4 (Pi's trust writer locks before reading, D23).
  * As K4.

*
  * *K6*
  * Pi's first `settings.json` write, computed before locking, at zero stall. *Pinned failure in the zero-stall model with an initially absent settings file (D23)*: Pi can compute its update before locking and later overwrite LeanPi's entry. The `piLockFirst` model variant passes in `122` states.
  * *(b) Veil model check* (pinned model failure with LeanPi's lock step and a hand-written Pi writer, passing Pi-model variant `piLockFirst := true` in `122` states, kernel and model binding, canary `canary_pi_overwrites` + mutant `ignoreHeldLock`).
  * `LeanPiSpec/ConfigLock.lean` (`startExists := false`, `trustFile := false`, `MaxPause := 0`, `attempts := 2`).
  * As K2.
  * Reflects upstream Pi 1.5.2 ordering (`settings-manager.js:156-170`), checked in the model rather than by running the two programs together, and not a LeanPi change (D23). Same model omissions as K2.

*
  * *K7*
  * Stall thresholds of the `settings.json` and `trust.json` locks across settings present, trust present, and trust absent: every property holds up to 10 whole model ticks of stall by one process. At 11 ticks, stale takeover breaks LeanPi's commit ownership and data preservation.
  * *(b) Veil model check* (nine boundary `#model_check interpreted` runs pinned by checksum in `scripts/fv-check.sh:574-585`, kernel and model binding, canaries `canary_takeover`, `probe_changes_stat`, `probe_changes_record` + mutant `ignoreHeldLock`).
  * `LeanPiSpec/ConfigLock.lean`: `attempts := 2`, no state constraints. `MaxPause := 10` passes (`7,287` states in each of the three scenarios). `MaxPause := 11` fails `lean_commit_owned` and `data_kept` (plus `distrust_kept` on trust scenarios).
  * As K2.
  * Each 20 ms retry costs zero model ticks. An already-aged real lock can cross the 10 s stale cutoff during a retry (D25). Config writes publish atomically in the model (D28). The model omits the read-only config client, a failing Pi mtime probe, and filesystem failures outside its listed cases (`LeanPiSpec/ConfigLock.lean:44-50`). 63-bit hash collision bound `< 10^-7` (D13).
:::
