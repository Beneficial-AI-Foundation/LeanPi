import VersoSlides
import LeanPi.AuditCanary
import LeanPi.Auth
import LeanPi.Guard
import LeanPi.Interactive
import LeanPi.Lifecycle
import LeanPi.LifecycleTheorems
import LeanPi.Lock
import LeanPi.PackageSource
import LeanPi.Session
import LeanPi.Settings
import LeanPi.Tools.Bash
import LeanPi.Transcript
import LeanPi.TranscriptTheorems
import LeanPi.Types

open VersoSlides
open LeanPi

#doc (Slides) "Formal Verification of LeanPi" =>

# Formal Verification of LeanPi

A plain-English map of what was checked about LeanPi (a Lean 4.35.0 port of Pi 1.5.2) at commit `6c405e4`.

* How strong each kind of evidence is
* Where every claim lives in the repository
* What failed, what changed, and where LeanPi follows or diverges from Pi
* What stays trusted and what is not covered

:::notes
LeanPi shares Pi 1.5.2's files: `auth.json`, `settings.json`, `trust.json`, JSONL sessions, and managed packages.
This deck summarizes the formal-verification manual in `docs/` and uses the same four evidence kinds and exact repository numbers.
:::

# Four Kinds of Evidence

:::table +colHeaders +stripedRows +border (cellGap := "0.35em 0.55em")
*
  * Kind
  * What it checks
  * Scope
*
  * *(a) Lean theorem*
  * Proof checked by Lean 4.35.0. Axioms pinned in `LeanPi/Verified.lean` (`propext`, `Classical.choice`, `Quot.sound`, or none).
  * Holds for every input, reachable state, or event sequence that its hypotheses quantify over.
*
  * *(b) Veil model check*
  * `#model_check` / `#temporal_check` (`interpreted`, `#guard_msgs`) on hand-written models with no state constraints.
  * Holds in the checked finite instances only. 63-bit hash collision bounds in `D13` (`< 6.0 × 10^-6` max).
*
  * *(c) Trusted assumption*
  * Stated environment, runtime, UI, or external-code property (`Std.Mutex`, atomic `mkdir`, fair scheduling `D14`).
  * Assumed, not proved.
*
  * *(d) Test*
  * `tests/run.sh` on macOS (builds and runs all five Lean test binaries, runs eight Python files with `mock.py` twice, race replays) and build-time `#guard`s.
  * Evidence about observed behaviour on fixtures, not a proof.
:::

:::notes
Explain the collision bound clearly: Veil truncates 64-bit hashes to 63 bits, giving probability at most `n(n-1)/2^64` under a uniform-hash assumption.
In `LeanPiSpec/Smoke.lean`, cvc5 SMT answers are replayed through the Lean kernel under `set_option veil.smt.trust false` (D15).
:::

# Binding Proofs to Production Code

Lean 4.35.0 does not prove properties directly over arbitrary `IO`.
LeanPi puts key decisions into pure functions, witness types, and pure kernels:

* *Six private-constructor witness types:* {name}`AuditCanary`, {name}`Guard.Permit`, {name}`Settings.ProjectAccess`, {name}`Auth.CheckedSplice`, {name}`Lifecycle.LifecycleState`, {name}`Lock.LockClient`.
* *Elaborated-term audit (`LeanPi.lean`):* `LeanPi.Audit.run` scans every `LeanPi.*` module and `Main`. For the four ordinary witnesses, it pins the allowed minters and generated constructor referrers. For the two kernel states, it permits constructor references in the kernel module and designated proof-module theorems and matchers, and checks callers outside those exceptions. It also bans `unsafe`, `implemented_by`, initializers, and non-standard axioms, and pins all 33 `@[extern]` signatures.
* *Source and ledger gate (`scripts/fv-check.sh`):* enforces 13 checks, `.real` kernel calls, reachability canaries, code-side mutants (`CheckMutants.lean`), and 35 `CITED_SPANS` checksums.

:::notes
Because private constructors alone can be forged via tactics or generated wrappers such as `mk._flat_ctor`, the audit inspects elaborated terms.
The Veil models call `lifecycleStep` and `lockStep` directly, while IO glue between kernel calls is tied to production by `CITED_SPANS` checksums, not by proof.
:::

# Phase 1: Trust, Guards, Auth Edits, and Package Paths

* *Project trust (P1):* {name}`Settings.projectInputs_untrusted` and {name}`Settings.mintAccess_untrusted` prove a false trust decision yields no {name}`Settings.ProjectAccess`, so no project settings reach `resolve` and no witness reaches project resource roots. Limit: startup reads `sessionDir` separately from `.pi/settings.json` (Pi parity). `AGENTS.md`/`CLAUDE.md` and Powerline `git` stay outside.
* *Tool guards (P2):* {name}`Guard.firstDenial_none` and {name}`Guard.checkGate_ok` prove the pure gate behind {name}`Guard.Permit` and {name}`Guard.authorizeCall`. Limit: model-issued calls only. RPC `bash` calls {name}`Tools.executeBash` directly.
* *`auth.json` byte-for-byte edits (P3):* {name}`Auth.checkSplice` and {name}`Auth.siblings_of_check` enforce exact sibling bytes (including `-0`, lone surrogates, whitespace, order, and BOM) via {name}`Auth.outsideTarget` and {name}`Compat.Json.parse`. Limit: ASCII providers only. `editEntry` is runtime-checked, not proved.
* *Package paths (P4):* {name}`PackageSource.parse_safe` proves valid path segments, allowed URL prefixes, and no `-`-leading refs or npm specs. Limit: text only. Symlinks on disk are outside.

:::notes
P1–P4 use Lean theorems or a proof-carrying runtime checker. P5 uses finite Veil instances.
On a splice rejection in P3, `auth.json` stays untouched and login or refresh writes a recovery file holding only the target entry.
:::

# Run Lifecycle Kernel (L1–L9)

Production updates {name}`Lifecycle.LifecycleState` only through {name}`Lifecycle.lifecycleStep` `.real` (`LeanPi/Lifecycle.lean`).

* *Lean theorems (`LeanPi/LifecycleTheorems.lean`):*
  * *L1* single flight: `running = true` refuses `runBegin`, `busy = true` refuses `start` ({name}`Lifecycle.real_runBegin_single`, {name}`Lifecycle.real_start_single`)
  * *L2* manual compaction exclusion ({name}`Lifecycle.real_exclusion`)
  * *L3 / L4* RPC abort ({name}`Lifecycle.real_abort_stops_run`) and interactive interrupt ({name}`Lifecycle.real_interrupt_clears`)
  * *L5* queue conservation up to handoff ({name}`Lifecycle.real_conservation`, `D29`)
  * *L7 / L8* RPC settlement order on traces from `owed = 0` without `.abandon` ({name}`Lifecycle.real_settled_once`) and bash hold-and-flush ({name}`Lifecycle.real_record_held`, {name}`Lifecycle.real_settled_after_flush`)
* *Veil liveness (L9, `LeanPiSpec/Lifecycle.lean`):* eventual RPC settlement passes two `#temporal_check` instances (`60,318` and `87,993` product states, assumptions in `D14`).
* *Failing on the production kernel (L6, kept as in Pi, `D4`):* an escaping prompt error settles `aborted = false` with messages still queued. Passing variant {name}`Lifecycle.reportsQueued` is proved by {name}`Lifecycle.reportsQueued_continuations`.

:::notes
In RPC, `.abandon` marks a failed acknowledgement write. Interactive prompt callbacks use `.abandon` on exit.
Combined safety run in `LeanPiSpec/Lifecycle.lean` explores `10,461,506` states (collision bound below `6.0 × 10^-6`, D13).
Three flags stay lock-free for readers (`Runtime.cancelled`, `Runtime.retrying`, `Runtime.retryAborted`, D11).
:::

# Candidate Races (R1–R8)

:::table +colHeaders +stripedRows +border (cellGap := "0.25em 0.45em")
*
  * Race
  * Found by
  * Outcome
  * Decision
*
  * *R1* Abort + queued follow-up
  * Review
  * Fixed as in Pi. If abort acquires the lifecycle mutex before settlement claims the follow-up, settlement leaves it queued ({name}`Lifecycle.real_abort_stops_run`, `7,354` states, `tests/rpc.py`).
  * `D2`
*
  * *R2* Failed settle after next start
  * Review
  * Fixed in LeanPi ({name}`Lifecycle.real_settled_once`, `42` states, no deterministic macOS replay). Pi prevents the same interleaving when no extension handles `agent_settled`.
  * `D3`
*
  * *R3* Escaping error leaves queue
  * Review
  * *Failing on the production kernel, kept as in Pi* (passing variant `175` states)
  * `D4`
*
  * *R4* Failed prompt skips bash flush
  * Review
  * Fixed on append success as in Pi (`50` states, diverges on write failure)
  * `D5`
*
  * *R5* Appends during RPC `compact`
  * Review
  * Refuted (commits on live session, {name}`Session.projectEntries_split`)
  * `D7`
*
  * *R6* Interactive compaction overwrite
  * Review
  * Refuted ({name}`Interactive.refusedWhileRunning` + kernel admission)
  * `D8`
*
  * *R7* `clear_queue` before drain
  * *Model*
  * Fixed as in Pi ({name}`Lifecycle.real_continue_delivers`, `326` states, no deterministic macOS replay)
  * `D6`
*
  * *R8* Late `compact` `finally`
  * *Model*
  * Fixed (generation check, diverges from concurrent Pi, `3,919` states, no deterministic macOS replay)
  * `D17`
:::

:::notes
For R1, LeanPi records the kernel abort before setting the external flag under the lifecycle mutex.
For R3, `LeanPiSpec/Lifecycle.lean` pins the `continuations` violation and the passing `failReportsQueued := true` run in `175` states. `LeanPi/LifecycleTraces.lean` pins concrete failing kernel traces under `Variant.real`.
For R4, LeanPi restores the unwritten suffix on append failure and still settles. The moved-file fixture checks LeanPi's settlement and later recovery of held records. D5 cites the Pi source that retains the whole list and skips settlement.
Two races (R7 and R8) were found by the Veil model itself rather than initial code review.
R2, R7, and R8 have no deterministic macOS replay because each window lies between two statements or kernel steps of an async task.
For every fixed race, `LeanPi/LifecycleTraces.lean` checks explicit kernel event sequences. `LeanPiSpec/Lifecycle.lean` pins the old variant's violation diagnostic and the number of states the passing run explores.
:::

# Transcript Pairing and Session Tree (T1–T4)

All four properties hold as Lean theorems or production-function fixes over `LeanPi/Transcript.lean` and `LeanPi/Session.lean`:

* *Trailing batch fix (T1, `D19`):* {name}`Transcript.closePending` is pure. At the end of a supplied or prepared history, {name}`Transcript.closePending` inserts a synthetic error result for each call still pending from a finished assistant reply (as in Pi).
* *Pairing (T2):* {name}`Transcript.closePending_paired` and {name}`Transcript.closePending_kept` prove that every result answers an open call, every finished call gets one result, held system messages follow results, and nothing except results and unfinished assistant messages is dropped.
  * Diverges from Pi: drops unmatched results (`D20`).
  * Unvalidated assumptions (`D21`): pairing assumes distinct full call ids in each finished reply, and wire pairing additionally requires distinct {name}`ToolCall.wireId` values.
* *Session tree (T3, `D22`):* from a well-formed session, a successful `insert` preserves unique non-empty ids, earlier parents, and exact id lookup ({name}`Session.insert_wellFormed`). For a well-formed session, adding fuel beyond `entries.size + 1` returns the same branch ({name}`Session.activeEntries_fuel`).
* *Projection (T4).* On a well-formed active branch, projection keeps the last compaction and all later entries. If `firstKeptEntryId` names an earlier entry on that branch, projection inserts the eligible entries from that anchor up to the compaction immediately after the compaction. `visibleEntries` then applies deletions from the projected `context_edit` entries.

:::notes
{name}`Session.projectEntries_split` gives the projection order when the anchor names an earlier entry on the active branch. For a missing, off-branch, or self anchor, {name}`Session.projectEntries_noAnchor` gives only the compaction and later entries before edits. {name}`Session.visibleEntries_split` accounts for deletions in the earlier-anchor case.
T4 also refutes R5 because bash records appended during RPC compaction are eligible entries between that earlier active-branch anchor and the compaction entry.
Converting visible entries to `Message` values in `Session.projected` stays outside T4.
:::

# Shared Lock Kernel: `auth.json`, `settings.json`, `trust.json`

One pure client {name}`Lock.lockStep` ({name}`Lock.LockConfig.auth`, {name}`Lock.LockConfig.config`) serves all three files (`P5`, `K1`–`K7`).

:::table +colHeaders +stripedRows +border (cellGap := "0.26em 0.45em")
*
  * File and spec
  * Zero stall
  * Stall threshold (model ticks)
  * Key caveats
*
  * *`auth.json`* (`P5`, `K1`, `AuthLock.lean`, `AuthLockThreshold.lean`)
  * Run 2 (LeanPi refresher + Pi startup reader + Pi writer) passes (`100,096` states). *Run 1 (Pi alone) fails* a Pi lock invariant. Run 3 (LeanPi refresher + Pi refresher + Pi startup reader): freshness passes (`774,782` states), while separate checks find a lock violation and token reuse after Pi's startup reader removes Pi's refresher lock.
  * *LeanPi refresher + Pi startup reader + Pi writer:* holds to *8 ticks* (`5,487,352` states). A lock invariant and a data invariant fail at *9* (freshness holds, `7,181,163` states). Freshness fails at *10* (`D24`).
  * Real-time stall under 8 s (for example 7.95 s after a 2.1 s mtime) can fail (`DESIGN.md:27`). Collision bound `< 3 × 10^-6` (`D13`).
*
  * *`settings.json`* (`K2`, `K3`, `K6`, `K7`, `ConfigLock.lean`)
  * Present (`K2`): passes (`122` states). *Absent (`K3`, `K6`): pinned model failure* — Pi can compute before locking and overwrite LeanPi's entry (`D23`, `piLockFirst` passes in `122` states).
  * Present (`K7`): holds to *10 ticks* (`7,287` states). Lock and data fail at *11*.
  * `attempts := 2` vs production 10. 20 ms retries cost zero ticks (`D25`). Atomic writes in model (`D28`). Config commits do not recheck ownership.
*
  * *`trust.json`* (`K4`, `K5`, `K7`, `ConfigLock.lean`)
  * Present (`K4`) and absent (`K5`): both pass (`122` states each, Pi locks before reading).
  * Present and absent (`K7`): hold to *10 ticks* (`7,287` states each). Lock and data/distrust fail at *11*.
  * Same zero-tick retry (`D25`), atomic-write (`D28`), and unmodelled-failure limits.
:::

:::notes
All threshold counts are exact from `FV-LEDGER.md` and the `#guard_msgs` pins in the spec files.
Teeth mutants in `AuthLock.lean` confirm that removing ownership verification (`skipOwnershipCheck`) or pre-rename renewal (`noRenewBeforeCommit`) breaks freshness in Run 3.
:::

# What Is Not Covered

* *Unverified components:* provider adapters and wire serialization (`LeanPi/Providers/*`, `ToolCall.wireId` collisions `D21`), the TUI and Powerline (`LeanPi/Tui/*`, `Interactive.lean` key loop), tool bodies beyond permits, extensions and fail-open `tool_result` hooks, subagent behaviour and specification, the OAuth server and PKCE flow, multi-process session files, and Pi 1.5.2 itself.
* *Environment and IO glue:* atomic `mkdir`, millisecond mtimes, POSIX `rename`, partial in-place writes (`FileIO.writeInPlace` and Pi `writeFileSync`, `D28`), and the IO glue between kernel calls (pinned by `CITED_SPANS` checksums, not by proof).
* *Trusted base:* Lean 4.35.0 kernel and compiler, three standard axioms, Veil's checkers (and cvc5 replayed through the Lean kernel in `Smoke.lean`, `D15`), 33 pinned `@[extern]` signatures and C shim, `Compat.Json.parse`, and `Std.Mutex`.
* *Recorded limits:* queue conservation (`L5`) ends at handoff (`D29`). `check_kernel_state` is syntactic and misses type aliases (`FV-LEDGER.md:26`). 63-bit hash collision bounds (`D13`). Finite budgets and fixed settings (`D14`). Whole ticks versus real time (`D24`, `D25`).

:::notes
Never overstate scope: theorems quantify over pure functions, reachable kernel states, or event traces under stated hypotheses, and Veil model checks cover named finite instances with explicit collision bounds.
:::

# Check It Yourself

Recorded wall times from `FV-LEDGER.md:90-102` (Linux aarch64, 8 cores: clean clone at `1e455b6` with Veil built / cached rerun through `cb99d10`):

:::table +colHeaders +stripedRows +border (cellGap := "0.3em 0.55em")
*
  * Command (from repo root)
  * What it checks
  * Recorded wall time
*
  * `lake build LeanPi`
  * All `LeanPi/*` + `Main`, `Verified.lean` pins, `Audit.run`
  * `59 s` / `16.4 s`
*
  * `sh scripts/fv-check.sh`
  * All 13 source, audit, ledger, SMT, mutant, `CITED_SPANS` checks
  * `2 s` (built) / `1.0 s`
*
  * `lake build LeanPiSpec`
  * `Smoke`, `Lifecycle`, `AuthLock`, `ConfigLock`
  * `969 s` / `380.2 s`
*
  * `lake build LeanPiSpecSlow`
  * `AuthLockThreshold` (8-, 9-, 10-tick bounds)
  * `6,323 s` (`4,195 s` module) / `2,496.2 s`
*
  * `LEANPI_LIVE=0 tests/run.sh`
  * macOS binary, builds and runs all 5 Lean test exes (4 direct + `leanpi-tests` via `mock.py`), 8 Python files (`mock.py` twice), race replays
  * macOS only (not timed in Linux audit)
:::

:::notes
To rebuild these docs and slides from `docs/` on macOS: run `lake build`, `lake exe leanpi-docs`, and `lake exe leanpi-slides`.
On Linux (without the C shim headers): run `lake build LeanPiDocs LeanPiSlides`, then `lake env lean --run LeanPiDocsMain.lean` and `lake env lean --run LeanPiSlidesMain.lean`.
:::
