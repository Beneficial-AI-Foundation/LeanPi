import VersoManual
import LeanPi.Auth
import LeanPi.Guard
import LeanPi.Interactive
import LeanPi.Lifecycle
import LeanPi.Lock
import LeanPi.PackageSource
import LeanPi.Session
import LeanPi.Settings
import LeanPi.Transcript
import LeanPi.Types

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open LeanPi

#doc (Manual) "What Is Not Covered" =>
%%%
tag := "not-covered"
%%%

Formal verification in this repository covers only the pure functions, witness boundaries, kernels, and finite models listed in {ref "claims"}[Claims Table].
The components, assumptions, and recorded limits below stay outside verification.

# Unverified Components and External Boundaries

* *Provider adapters and wire serialization.*
  `LeanPi/Providers/*` (Anthropic, OpenAI Chat, OpenAI Codex, HTTP streaming) and `LeanPi/Sse.lean` are not verified.
  Wire serialization after {name}`Transcript.closePending` is not proved.
  In particular, {name}`ToolCall.wireId` (`LeanPi/Types.lean:313`) strips everything from the first `|` onward, so distinct ids such as `call_x|fc_1` and `call_x|fc_2` collide on the wire without a runtime check (`FV-DECISIONS.md`, D21).

* *The terminal UI.*
  `LeanPi/Tui/*`, `LeanPi/Powerline.lean`, themes, and `LeanPi/Interactive.lean`'s key handling and event loop are not formally modelled (`FV-DECISIONS.md`, D8, D11).
  Refuting `R6` relies on checking {name}`Interactive.refusedWhileRunning` plus code review of cycle keys and menus (`CITED_SPANS`).
  Interactive mode's `Work.cancelled` and TUI flags (`running`, `compacting`, `cancelling`) stay outside the lifecycle kernel (D11).

* *Tool execution beyond guard permits.*
  {name}`Guard.Permit` checks only that a model-issued tool call passed {name}`Guard.authorizeCall`.
  What `read`, `write`, `edit`, `bash`, fuzzy edit matching, `resolvePath`, or extension tools do once permitted is not proved.
  RPC `bash` bypasses {name}`Guard.Permit` and calls `Tools.executeBash` directly (`scripts/fv-check.sh:63`).

* *Extensions and hooks.*
  Extension implementations and hook bodies are not verified (`LeanPi/Extension.lean`).
  `tool_result` hooks (`Extension.afterToolCall`) fail open, matching Pi.
  RPC `bash` does not run a `user_bash` hook.

* *Subagents.*
  Subagent behaviour and any subagent specification are not part of LeanPi at commit `6c405e4` and are outside this verification work.

* *The OAuth server and login flow.*
  PKCE generation, token exchange parsing, and the local HTTP callback server in `LeanPi/OAuth.lean` are not verified.
  Only the HTTP poll's lock renewal span (`LeanPi/OAuth.lean:125-158,172-178`) is pinned in `CITED_SPANS` for the `auth.json` lock model.

* *Filesystem and OS semantics.*
  The lock models assume atomic `mkdir`, millisecond modification times, and POSIX `rename` atomicity (`FV-LEDGER.md`).
  In-place writes to `settings.json` and `trust.json` call `FileIO.writeInPlace` (`c/shim.c:244-279`, using `ftruncate` then `write`), and Pi uses `writeFileSync`.
  Both can expose an empty or partial file on an I/O failure or to a lock-free reader, and the `ConfigLock` model omits those intermediate states (`DESIGN.md:24`, D28).
  `export_html` refuses the session file and symlinks to it, but not hard links or a path swapped before the write (`DESIGN.md:28`).

* *Multi-process session files.*
  `LeanPi/Session.lean` theorems cover in-memory {name}`Session.State` operations only.
  Concurrent edits to one session file across processes and external in-place restores of an open session file (`DESIGN.md:25`) are not modelled.

* *Pi itself.*
  Pi 1.5.2 and `proper-lockfile` 4.1.2 are read by hand, cited by line, and modelled by hand (`FV-LEDGER.md:114`).
  Upstream Pi faults pinned by the models (`auth.json` Run 1 sync/async conflict, and `settings.json` absent-file pre-lock write in `K3`/`K6`, D23) remain in Pi.

* *IO glue between kernel calls.*
  The Lean code between calls to {name}`Lifecycle.lifecycleStep` and {name}`Lock.lockStep` (thread control flow, mutex acquisition order, filesystem calls, emissions) is not proved equivalent to the Veil models.
  `scripts/fv-check.sh` (`CITED_SPANS`) pins those 35 spans by `cksum` checksum so edits force a manual re-read of the model.

# Trusted Computing Base

* *Lean 4.35.0.* The Lean kernel, elaborator, compiler, and standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
* *Veil and cvc5.* Veil's interpreted explicit-state checker and its Lean-verified temporal checker (`FV-LEDGER.md:107-109`). In `LeanPiSpec/Smoke.lean`, cvc5's six SMT answers are replayed through the Lean kernel (`set_option veil.smt.trust false`, D15), and `scripts/CheckSmtTrust.lean` rejects `#check_invariants` without an enclosing unscoped `false` setting.
* *Foreign functions and C shim.* The 33 pinned `@[extern]` signatures (`LeanPi.lean:176-209`) across 10 `EXTERN_FILES` and their C implementations in `c/shim.c`, `c/tui.c`, and `c/frontmatter.c`.
* *JSON compatibility backport and scanner.* `LeanPi/Compat/Json.lean` (rejecting duplicate keys and positive exponents above `100,000` on Lean 4.35.0, `LeanPi/Compat/Json.lean:11-13,34-45`) and {name}`Auth.scanObject` / {name}`Auth.rawMembers`, plus `partial` `Json.compress`.
* *Runtime synchronization primitives.* `Std.Mutex` mutual exclusion and atomic reads of `IO.Ref` and single-store lock-free flags (D8, D11, D18).

# Recorded Limits in the Ledger and Decisions

Several narrow limits are explicitly documented in `FV-LEDGER.md`, `FV-DECISIONS.md`, and `DESIGN.md`:

* *Queue conservation ends at handoff (`L5`, `D29`).*
  If appending a drained or continuation message to the session fails after {name}`Lifecycle.lifecycleStep` hands it over, LeanPi drops it without requeuing.
  `L5` also makes no claim about which run consumes a message left queued after an escaping error (`L6`).

* *Syntactic kernel-state check (`FV-LEDGER.md:26`).*
  `check_kernel_state` in `scripts/fv-check.sh:462-477` matches field and reference patterns (`busy`, `pendingBash`, `steering`, `followUp`) syntactically and does not expand Lean type aliases.

* *63-bit fingerprint collision bounds (`D13`).*
  Every `#model_check` and `#temporal_check` verdict uses Veil's 63-bit state hash with collision bounds up to `< 6.0 × 10^-6` (largest lifecycle run), `< 3 × 10^-6` (`auth.json` threshold runs), and `< 10^-7` (other runs).

* *Finite lifecycle model scope (`D14`, `LeanPiSpec/Lifecycle.lean:60-67`).*
  `LeanPiSpec/Lifecycle.lean` keeps queue modes at `oneAtATime`, keeps the session, retry, and auto-compaction settings fixed, and budgets at most one retry per run.
  It omits retry delays, threshold and overflow compaction, `Terminal.interrupted`, output and session-file write failures (except the abstract escaping prompt failure), preflight failures, and extension commands.

* *Whole-second model ticks versus real time (`D24`, `D25`, `DESIGN.md:27`).*
  `AuthLockThreshold` holds to 8 whole ticks and fails at 9, but in real time a stall under 8 s (for example 7.95 s after a 2.1 s mtime) can cross Pi's 10 s cutoff.
  In `ConfigLock` (`K7`, holds to 10 ticks, fails at 11), each 20 ms retry costs zero model ticks, whereas a real 20 ms retry can push an already-aged lock over 10 s.
  `ConfigLock` also uses `attempts := 2` rather than production's 10 (D25), and both lock models omit specific filesystem and probe failure modes (`LeanPiSpec/AuthLock.lean:43-61,112-122`, `LeanPiSpec/ConfigLock.lean:44-50`).

* *Known Pi differences and ungated paths.*
  For an RPC `prompt` with `streamingBehavior`, LeanPi rejects the prompt during any compaction, whereas Pi queues it during threshold or overflow compaction and rejects it during manual compaction or branch summary (D9).
  LeanPi drops unmatched tool results rather than keeping them (D20), leaves `sessionDir` and `AGENTS.md`/`CLAUDE.md` outside `ProjectAccess` (`LeanPi/Settings.lean:279,294-296`, `LeanPi/Prompt.lean:6-24,53`), lets `Auth.storeOAuth` create `{}` before taking the lock (`FV-LEDGER.md:82`), and leaves `PackageSource.parse_safe` blind to symlinks on disk (`LeanPi/PackageSource.lean:178`).
