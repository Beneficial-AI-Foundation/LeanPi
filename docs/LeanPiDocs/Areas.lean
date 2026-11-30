import VersoManual
import LeanPi.AuditCanary
import LeanPi.Auth
import LeanPi.Compat.Json
import LeanPi.Guard
import LeanPi.Interactive
import LeanPi.Lifecycle
import LeanPi.LifecycleTheorems
import LeanPi.LifecycleTraces
import LeanPi.Lock
import LeanPi.PackageSource
import LeanPi.Session
import LeanPi.Settings
import LeanPi.Tools
import LeanPi.Tools.Bash
import LeanPi.Transcript
import LeanPi.TranscriptTheorems
import LeanPi.Types

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open LeanPi

#doc (Manual) "Verification by Area" =>
%%%
tag := "areas"
%%%

This chapter summarizes what each verified area proves or model-checks, where LeanPi matches Pi 1.5.2, and where LeanPi deliberately diverges.

# Tool Guards, Project Trust, and the Witness Audit

LeanPi guards two high-impact trust boundaries with private-constructor witness types and a build-time audit: project trust (`P1`) and model-issued tool calls (`P2`).

*Project trust (`P1`).*
An untrusted repository can contain `.pi/settings.json` keys such as `shellPath`, `shellCommandPrefix`, `packages`, or `defaultTools`, as well as project skills, prompts, and `SYSTEM.md`.
In `LeanPi/Settings.lean`, {name}`Settings.ProjectAccess` holds a project's `root` and `settings` behind a private constructor.
The pure function {name}`Settings.projectInputs` returns `.ok none` when `trusted = false` ({name}`Settings.projectInputs_untrusted`), and private `mintAccess` preserves that property ({name}`Settings.mintAccess_untrusted`).
In {name}`Settings.load`, the trust decision comes from `override`, `storedTrust`, and the global `defaultProjectTrust` setting (`LeanPi/Settings.lean:280-287`).
When the trust decision is `false`, private `mintAccess` returns no {name}`Settings.ProjectAccess`, so {name}`Settings.load` supplies no project settings to private `resolve` and no witness for project resource roots.
`Settings.Config.project` and `Resources.Paths.project` carry `Option Settings.ProjectAccess`, and {name}`Settings.Config.projectTrusted` is derived as `config.project.isSome` so the flag cannot disagree with the witness.
`scripts/fv-check.sh` restricts {name}`Settings.projectInputs` to `LeanPi/Settings.lean` and pins the number of matching lines in each file that contain a `".pi"` or `".agents"` literal across six files (`PROJECT_DIR_LITERALS`).
Three carve-outs stay outside this gate: startup reads `.pi/settings.json` before the trust decision and uses its `sessionDir` even when untrusted for Pi parity (`LeanPi/Settings.lean:279,294-296`), private `readConfig` may create a lock directory when `.pi/settings.json` or its lock exists (`LeanPi/Settings.lean:92-94,279`), and `AGENTS.md`/`CLAUDE.md` (`LeanPi/Prompt.lean:6-24,53`) plus Powerline's `git` call in `cwd` (`LeanPi/Powerline.lean:255-282`) are not gated.

*Tool guards (`P2`).*
Every built-in tool ({name}`Tools.run`, `Tools.read`, `Tools.write`, `Tools.edit`, `Tools.bash`) and every extension tool's `invoke` function requires a {name}`Guard.Permit` indexed by the `ToolCall`.
In `LeanPi/Guard.lean`, {name}`Guard.authorizeCall` is the only allowed minter of {name}`Guard.Permit`.
Two Lean theorems cover its pure decision logic for every input: {name}`Guard.firstDenial_none` proves that {name}`Guard.firstDenial` on `Id` returns `none` if and only if every guard returns `none`, and {name}`Guard.checkGate_ok` proves that {name}`Guard.checkGate` returns `.ok ()` if and only if the call is not truncated, not aborted before guards, known, denied by no guard, and not aborted after guards.
{name}`Guard.authorizeCall` converts a throwing guard into a denial (`.blocked`), and private `execute` in `LeanPi/Agent.lean` skips `Extension.afterToolCall` result hooks for `.blocked` (`LeanPi/Guard.lean:68-77`, `LeanPi/Agent.lean:143-147,167`).
This boundary covers model-issued tool calls only: RPC `bash` invokes {name}`Tools.executeBash` directly without a permit, and `scripts/fv-check.sh` restricts {name}`Tools.executeBash` to `LeanPi/Tools/Bash.lean` and `LeanPi/Rpc.lean`.

*Witness and constructor audit.*
Because Lean's `private` keyword alone does not block construction through tactics, generated wrappers such as `mk._flat_ctor`, `opaque`, or `@[extern]`, `LeanPi.lean` runs `LeanPi.Audit.run` during `lake build LeanPi`.
It scans every constant defined outside `Init`, `Std`, `Lean`, and `Lake` (covering every `LeanPi.*` module and `Main`).
For the four ordinary witnesses ({name}`AuditCanary`, {name}`Guard.Permit`, {name}`Settings.ProjectAccess`, and {name}`Auth.CheckedSplice`), the audit pins the allowed minters and generated constructor referrers (`LeanPi.lean:130-162`).
For the two kernel states ({name}`Lifecycle.LifecycleState` and {name}`Lock.LockClient`), it permits constructor references throughout the kernel module and in designated proof-module theorems and matchers (`LeanPi.lean:104-108,163-171,261-263,321-325`, D16), and it checks callers outside those exceptions.
It also bans `unsafe`, `implemented_by`, initializers, and non-standard postulates (including `sorryAx`), and pins all 33 unfolded `@[extern]` signatures (`LeanPi.lean:176-209`).
{name}`AuditCanary` and {name}`AuditCanary.mint` (`LeanPi/AuditCanary.lean`) stay in the codebase as a permanent self-test for the audit.

# Package Paths

`LeanPi/PackageSource.lean` parses package specifications into `.npm`, `.git`, or `.local` values ({name}`PackageSource.Source`).
The theorem {name}`PackageSource.parse_safe` proves for every input string `raw` that:

* Whenever {name}`PackageSource.parse` returns `.ok (.git g)`, every element of `g.segments` satisfies {name}`PackageSource.validPart` (non-empty, not `.` or `..`, no `/`, `\`, NUL, whitespace, or encoded `%2e`, `%2f`, `%5c`, `%00`), `g.path = "/".intercalate g.segments`, `g.repo` starts with one of `https://`, `http://`, `ssh://`, `git://`, `file://`, or `git@`, and any `g.ref = some r` does not start with `-`.
* Whenever {name}`PackageSource.parse` returns `.ok (.npm s n v)`, `s` is non-empty and does not start with `-`.

Build-time `#guard` checks in `LeanPi/PackageSource.lean:179-203` test rejected traversal and option-injection inputs (such as `git:git@../../x:a/b` and `ssh://-oProxyCommand=x@host/a/b`) alongside accepted URL forms.
The theorem checks path components as text only (`LeanPi/PackageSource.lean:178`).
Symlinks on disk, `git` and `npm` argument handling, and `.local` paths remain outside the theorem.

# Byte-for-Byte `auth.json` Edits

LeanPi edits `auth.json` with a hand-written byte splicer (`editEntry`, `LeanPi/Auth.lean:104-145`) so untouched credentials keep their exact formatting and encoding.
Rather than verifying `editEntry`, LeanPi verifies every candidate output at runtime with {name}`Auth.checkSplice`, which returns `Option (Auth.CheckedSplice locked provider value)`.
A {name}`Auth.CheckedSplice` witness carries proof fields stating that:

* `provider` is ASCII (`c.toNat < 128` for every character), so matching the target by decoded key avoids lossy lone-surrogate collisions.
* Both the locked file text and the candidate text pass {name}`Auth.parseDoc` (optional BOM strip, {name}`Compat.Json.parse` rejecting duplicate keys and positive exponents above `100,000`, and single JSON object check).
* Every sibling key keeps its exact raw key slice and raw value slice under {name}`Auth.rawMembers` and {name}`Auth.rawLookup`, backed by the Lean theorem {name}`Auth.siblings_of_check`.
* The target entry's raw value slice equals `value.map Json.compress` (or is absent on removal).
* {name}`Auth.outsideTarget` holds, meaning every UTF-8 byte outside the target entry and its adjacent comma and whitespace (including any byte order mark, sibling whitespace, and sibling order) is identical.

Comparing raw bytes catches changes that Lean's JSON parser ignores but JavaScript's `JSON.parse` distinguishes, such as `-0` versus `0` and lone surrogates versus `U+FFFD` (`LeanPi/Auth.lean:338-375`).
Inside the lock, private `writeEntries` (`LeanPi/Auth.lean:608-646`) follows a fixed sequence: locked read, plan decision (returning early on `.unchanged`), `editEntry`, stage a `cp -p` copy, run the refresh effect if any, check the candidate with {name}`Auth.checkSplice`, and `commit` then `rename`.
If {name}`Auth.checkSplice` rejects the candidate, `auth.json` stays untouched.
On rejection, login and refresh write a recovery file containing only `{provider: value}` built without `editEntry`, while logout writes nothing.
{name}`Auth.storeOAuth` still calls private `ensureAuthFile` before locking when `auth.json` does not exist (`LeanPi/Auth.lean:555-568,657`).

# Run Lifecycle Kernel

The run lifecycle state shared across RPC, JSON, and interactive threads lives in {name}`Lifecycle.LifecycleState` (`LeanPi/Lifecycle.lean`), wrapped in a `Std.Mutex` inside {name}`Agent.Queues` (`LeanPi/Agent.lean`).
Every production state transition calls {name}`Lifecycle.lifecycleStep` with {name}`Lifecycle.Variant.real`.
`scripts/fv-check.sh` enforces both call sites and `.real`, and its `check_kernel_state` check rejects specified source patterns (`busy`, `pendingBash`, `steering`, and `followUp` field or reference patterns) outside kernel modules.
That source check is syntactic and does not expand type aliases (`FV-LEDGER.md:26`).
Three flags stay lock-free for readers (`Runtime.cancelled`, `Runtime.retrying`, `Runtime.retryAborted`), and each write to them is its own action in the Veil model (`FV-LEDGER.md`, D11).

*Safety theorems (`LeanPi/LifecycleTheorems.lean`).*
The following properties hold as Lean theorems over {name}`Lifecycle.lifecycleStep` `.real` (axioms pinned in `LeanPi/Verified.lean`):

* *Single flight (L1).* {name}`Lifecycle.real_runBegin_single` proves that if `running = true`, `.runBegin` returns `.alreadyRunning`. {name}`Lifecycle.real_start_single` proves that if `busy = true`, `.start` returns `.rejectedBusy`. Both refusals leave the kernel state unchanged.
* *Manual compaction exclusion (L2).* {name}`Lifecycle.real_exclusion` proves for every reachable kernel state that `¬ (s.busy = true ∧ s.manual = true)`. Threshold and overflow compaction belong to the active prompt and stay allowed. End notifications and RPC command responses can follow admission release once inner compaction starts (D17). For an RPC `prompt` with `streamingBehavior`, LeanPi rejects the prompt during any compaction, whereas Pi queues it during threshold or overflow compaction and rejects it during manual compaction or branch summary (D9).
* *Abort and interrupt (L3, L4).* {name}`Lifecycle.real_abort_stops_run` proves that `.abort` preserves both queues. If the kernel is busy, it sets `abortRequested = true`. Once set, the flag persists until the next `.start`. While it is set, `.settle` cannot continue, any settlement it emits reports `aborted = true`, and an admitted `.runBegin` starts cancelled. {name}`Lifecycle.real_interrupt_clears` proves that interactive `[.clear, .abort]` empties both queues and sets `cancelled = true`. Inside an active turn (`LeanPi/Agent.lean:220-227`), cancellation is read before separate steering and follow-up drains, so a reader abort between those steps can still precede a queued message emission (D2).
* *Queue conservation (L5).* {name}`Lifecycle.real_conservation` proves for every event sequence from any kernel state that accepted plus initial queued messages are a permutation of released plus remaining queued messages. Conservation stops at kernel handoff: if appending a handed-off message to the session fails, LeanPi drops it without requeuing (D29). Both LeanPi and Pi accept `steer` and `follow_up` while idle and queue them for a later prompt (D10), and L5 accounts for each occurrence until it is cleared or handed off.
* *Settlement order (L7).* {name}`Lifecycle.real_settled_once` proves that over every event sequence without `.abandon` (from `owed = 0`), `.started` and `.settled` effects strictly alternate ({name}`Lifecycle.Alternates`). In RPC, `.abandon` marks a failed acknowledgement write. Interactive prompt callbacks use `.abandon` on exit.
* *Bash records (L8).* {name}`Lifecycle.real_record_held` proves that when `.record r` reaches a busy kernel, it appends `r` after the records already held without flushing. {name}`Lifecycle.real_settled_after_flush` proves that in every reachable state, a settlement requires an empty held list except on the failed-write event `.fail a false`. On write failure, LeanPi restores the unwritten suffix and settles, whereas Pi retains the whole pending list and skips settlement (D5).
* *Continuation delivery and generation-checked compaction cleanup (R7, R8).* {name}`Lifecycle.real_continue_delivers` proves that every `.continue` effect delivers a non-empty message list in the same step (`d = false`, D6). {name}`Lifecycle.real_compactEnd_own` proves that `.compactEnd gen` does nothing when `gen ≠ s.compactGen` (D17).

*Failing property kept as in Pi (L6, R3).*
"A settlement reported as not aborted leaves both queues empty" fails on the production kernel when an error escapes the agent call while messages are queued (`FV-DECISIONS.md`, D4).
`LeanPi/LifecycleTraces.lean` pins this failure on {name}`Lifecycle.Variant.real`, including {name}`Lifecycle.Traces.steeringAcrossRuns`, where message 7 is queued during a failing run (`aborted = false`) and drained by the next run (D29).
For the variant {name}`Lifecycle.reportsQueued` (`failReportsQueued := true`), {name}`Lifecycle.reportsQueued_continuations` proves the property as a Lean theorem.

*Eventual RPC settlement (L9).*
`LeanPiSpec/Lifecycle.lean` checks liveness (`#temporal_check [settles] interpreted`) over two finite instances with no state constraints:

* Run 1 (`maxPrompts := 2`, `maxQueued := 1`, abort, throw, one retry): `60,318` product states.
* Run 2 (`maxPrompts := 1`, `maxQueued := 1`, one tool-call reply, one bash, `clear_queue`, `compact`): `87,993` product states.

Both pass under D14's assumptions: input stops (finite command budgets), finite tool-call replies and retries, a weakly fair returning provider, and weak fairness on every action except the reader's choice of next command.
A combined safety run (`maxPrompts := 2`, `maxQueued := 1`, `maxTurns := 1`, `maxBash := 1`, `maxCompacts := 1`, abort, clear, throw, retry) checks ordering, abort, bash flush, non-empty continuation, exclusion, and retry cancellation across `10,461,506` states (63-bit hash collision bound `< 6.0 × 10^-6`, D13).

# Transcript Pairing and Session Tree

Before each conversational provider request in {name}`Agent.runMessages`, LeanPi passes the prepared history through {name}`Transcript.closePending` (`LeanPi/Agent.lean:203-205`, `LeanPi/Transcript.lean`).
Compaction summarization builds a separate request and calls `model.stream` directly (`LeanPi/InteractiveCompaction.lean:78-85`).
Stage B made {name}`Transcript.closePending` pure (the caller passes the timestamp).
At the end of a supplied or prepared history, {name}`Transcript.closePending` inserts a synthetic error result ({name}`Transcript.missingResult`) for each call still pending from a finished assistant reply (T1, matching Pi, D19).
Normal crash resume already appends a user message that closes the old batch.

*Tool-call pairing (T1, T2).*
In `LeanPi/TranscriptTheorems.lean`, {name}`Transcript.openAfter` tracks open call ids across a message list, and {name}`Transcript.Paired` asserts `openAfter [] messages = some []`.
For every input history where every finished assistant message satisfies {name}`Transcript.DistinctCalls` (distinct full call ids within each finished reply):

* {name}`Transcript.closePending_paired` proves that `(closePending now messages).toList` satisfies {name}`Transcript.Paired`: every tool result answers an open call of the latest assistant message, every call of a finished assistant message receives one result before the next non-result message and before the end, and held system messages appear after the results.
* {name}`Transcript.closePending_kept` proves (unconditionally) that filtering out tool results leaves the exact input messages except tool results and unfinished assistant messages (`error`, `aborted`, `deferred`), in order.

Two Pi differences and preconditions are recorded:

* LeanPi drops unmatched tool results so pairing holds, whereas Pi keeps every tool result (`FV-DECISIONS.md`, D20).
* The pairing theorem assumes distinct full call ids in each finished reply, and pairing on the wire additionally requires distinct wire ids (D21). LeanPi validates neither condition. Because {name}`ToolCall.wireId` (`LeanPi/Types.lean:313`) takes the prefix before the first `|`, distinct ids `call_x|fc_1` and `call_x|fc_2` both serialize as `call_x` in LeanPi, whereas Pi's Chat Completions adapter preserves item-level uniqueness.

*Session tree and projection (T3, T4).*
In `LeanPi/Session.lean`, private `insert` checks that each entry has a unique non-empty `id` and that any `parentId` already exists in `byId`.
{name}`Session.insert_wellFormed` proves that from a well-formed state, a successful `insert` preserves {name}`Session.WellFormed` ({name}`Session.Ordered` plus exact `byId` lookup).
{name}`Session.activeEntries` walks parent links using fuel `session.entries.size + 1` instead of a `while` loop (D22).
{name}`Session.activeEntries_fuel` proves that for any well-formed session, extra fuel gives the same branch, and a build-time `#guard` checks agreement with the earlier `activeEntriesLoop` from every leaf of `tests/fixtures/session-v3.jsonl`.
For compaction projection, {name}`Session.projectEntries_split` proves that when `firstKeptEntryId` names an earlier active-branch entry, {name}`Session.projectEntries` returns the last compaction, then every {name}`Session.eligible` entry (not a system message and not an earlier compaction) from `firstKeptEntryId` up to the compaction, then every later entry.
{name}`Session.visibleEntries_split` proves that {name}`Session.visibleEntries` drops entries removed by a `context_edit` among those projected entries.
{name}`Session.projectEntries_noAnchor` proves that a self, missing, or off-branch anchor keeps only the compaction and later entries (before edits).
Converting visible entries to `Message` values in {name}`Session.projected` stays outside these theorems.

# Shared Lock Kernel

LeanPi guards `auth.json`, `settings.json`, and `trust.json` with Pi's directory locks (`<file>.lock`, made by `mkdir` and judged stale by modification time).
In `LeanPi/Lock.lean`, one pure client machine {name}`Lock.lockStep` drives all three files through two configurations:

* {name}`Lock.LockConfig.auth` (`auth.json`): 30 s stale threshold (`staleMs := 30000`), `renews := true`, `renewMs := 2000`, `renewBeforeCommit := true`, and `maxAttempts := none`. Acquisition retries use a caller-checked 30-second deadline (`LeanPi/Auth.lean:438,464-470`). Once the lock is held, LeanPi verifies its mtime before the action, at HTTP polls, and before `rename`. It touches the lock only when one of those checks sees that at least two seconds have elapsed since the saved clock sample (`LeanPi/Auth.lean:491-508`, `LeanPi/Lock.lean:161`, `DESIGN.md:27`).
* {name}`Lock.LockConfig.config` (`settings.json` and `trust.json`): 10 s stale threshold (`staleMs := 10000`), never renewed (`renews := false`), at most 10 `mkdir` attempts (`maxAttempts := some 10`). Config commits do not renew or recheck ownership (`FV-DECISIONS.md:419`).

The IO shells (`LeanPi/Auth.lean`, `LeanPi/Settings.lean`, and the HTTP poll in `LeanPi/OAuth.lean`) keep cancellation checks, sleep intervals, age arithmetic, and release error handling outside the kernel in spans pinned by `CITED_SPANS` (`FV-DECISIONS.md`, D27).

*`auth.json` lock (P5, K1).*
`LeanPiSpec/AuthLock.lean` and `LeanPiSpecSlow/AuthLockThreshold.lean` step LeanPi through {name}`Lock.lockStep` alongside hand-written models of Pi 1.5.2's `auth-storage.js` and `proper-lockfile` 4.1.2 (one operation per process, 1 s ticks, no state constraints).
Pi's startup reader (`piSync`) is active in every run (`LeanPiSpec/AuthLock.lean:212`):

* *Run 1 (Pi startup reader + Pi writer + Pi refresher, zero stall):* fails a Pi lock invariant. Pi's startup reader (`piSync`, 10 s stale) removes the lock of Pi's refresher (`piRefresher`, 15 s update timer) after 11 s, and the refresher then writes without the lock.
* *Run 2 (LeanPi refresher + Pi startup reader + Pi writer, zero stall):* every invariant holds (`100,096` states).
* *Run 3 (LeanPi refresher + Pi refresher + Pi startup reader, zero stall):* LeanPi's freshness invariant passes in `774,782` states, meaning LeanPi never commits after its lock was removed in an earlier tick. Separate checks find a lock violation and token reuse (`no_refresh_reuse`) after Pi's startup reader removes Pi's refresher lock.
* *Teeth mutants:* removing LeanPi's ownership check (`skipOwnershipCheck`) or pre-rename renewal (`noRenewBeforeCommit`) breaks freshness in Run 3. Removing `touch` (`noTouch`) still passes freshness (`877,641` states): touching keeps the lock alive rather than preventing a commit without ownership.
* *Stall thresholds (`LeanPiSpecSlow/AuthLockThreshold.lean`, LeanPi refresher + Pi startup reader + Pi writer):*
  * *8 ticks* of total stall by one process: every invariant holds (`5,487,352` states, collision bound `< 3 × 10^-6`, D13).
  * *9 ticks:* a lock invariant and a data invariant of LeanPi fail. Freshness still holds (`7,181,163` states).
  * *10 ticks:* LeanPi's freshness fails.

Rebinding the model to {name}`Lock.lockStep` kept every phase-1 verdict and the 8/9-tick bound unchanged (D24).
Because ticks are whole seconds, a real-time stall below 8 s can still fail: `DESIGN.md:27` notes that if a poll sees an mtime already 2.1 s old after a quick previous touch, a 7.95 s stall lets a starting Pi see an mtime past 10 s and call `rmdir` without checking again.
LeanPi accepts this bound (`DESIGN.md:27`).
The auth model also combines Pi's post-`mkdir` mtime probe (`utimes` then `stat`) into one action, assumes the probe runs, permits same-tick retries without Pi's retry limit, and omits four-process runs, partial in-place writes, absent `auth.json` at start, splice rejection, Pi's exit handler that removes held locks, and network drops after server token spend (`LeanPiSpec/AuthLock.lean:43-61,112-122`).

*`settings.json` and `trust.json` locks (K2–K7).*
`LeanPiSpec/ConfigLock.lean` models one write each by LeanPi (`Lock.lockStep` with `attempts := 2`, D25) and Pi 1.5.2 (`lockSync` from `proper-lockfile` 4.1.2, including the fresh sync-adapter mtime probe `utimes` then `stat`, D26, with no state constraints):

* *Zero stall, file present (`K2` settings, `K4` trust) and absent trust (`K5`):* every property holds (`122` states each). Disjoint current-schema settings updates survive and unrelated trust writes preserve `some false` distrust values.
* *Zero stall, absent `settings.json` (`K3`, `K6` — pinned failure in the zero-stall model with an initially absent settings file, D23):* fails `data_kept`. In the model of `settings-manager.js:156-170`, Pi checks `existsSync`, computes its update from no file before taking the lock, and later overwrites LeanPi's entry. Pi's trust writer locks before reading (`trust-manager.js:194-207`), and the `piLockFirst` model variant passes in `122` states.
* *Stall thresholds (`K7`, across settings present, trust present, and trust absent):*
  * *10 ticks* of total stall by one process: every property holds (`7,287` states in each of the three scenarios).
  * *11 ticks:* stale takeover breaks LeanPi's commit ownership (`lean_commit_owned`) and data preservation (`data_kept`, plus `distrust_kept` on trust scenarios) in all three scenarios.

Model limits for `K2`–`K7`: each 20 ms retry costs zero model ticks, whereas in reality a retry can carry an already-aged lock past 10 s (D25), and `ConfigLock.Write` publishes the whole file in one action, omitting partial in-place writes and a second writer interleaving mid-write after a stale takeover (D28).
The config model also omits the read-only config client (`Settings.readConfig`), a failing Pi mtime probe, and filesystem failures outside its listed cases (`LeanPiSpec/ConfigLock.lean:44-50`).
