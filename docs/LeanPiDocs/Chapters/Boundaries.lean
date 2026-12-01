import Verso
import VersoManual
import VersoBlueprint
import LeanPiDocs.Code

open Verso.Genre
open Verso.Genre.Manual
open Informal
open LeanPiDocs

#doc (Manual) "Trusted assumptions, unverified code, pinned failures, and running the checks" =>

Every formal result in this book holds under explicit assumptions and stops at a documented boundary.
This chapter gathers the build-time axiom and forgery pins, the trusted computing base, the modules that remain unverified, the pinned failing properties, and the commands to run each check on `main`.

# Build-time axiom and forgery pins

`Main.lean` imports `LeanPi.Verified`, so every build of the `leanpi` binary checks two things at elaboration time: each listed production result uses only its pinned subset of Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and outside each defining module, anonymous construction (`⟨...⟩`) fails for all six audited types, `Nonempty` synthesis fails for `Guard.Permit`, `Settings.ProjectAccess`, and `Auth.CheckedSplice`, and record-update syntax (`{ s with ... }`) fails for `LifecycleState` and `LockClient`.

::::definition "verified_axiom_pins" (uses := "thm_parse_safe, thm_first_denial_none, thm_check_gate_ok")
:::LeanPiDocs.rangePair "LeanPi.Verified sample (canary, parser, guard)" (path := "LeanPi/Verified.lean") (startLine := 29) (endLine := 56) (hash := "94d731b7ff3b3d5b")
This opening sample from `LeanPi/Verified.lean` pins `#guard_msgs in #print axioms` and negative forgery checks for `AuditCanary`, `PackageSource`, and `Guard`.
Later sections of the same file pin the listed production results in `Settings`, `Auth`, `LifecycleTheorems`, `TranscriptTheorems`, and `Session`, plus `Nonempty` failure checks for `Settings.ProjectAccess` and `Auth.CheckedSplice`.
:::
::::

::::definition "verified_kernel_forgery" (uses := "lifecycle_state, lock_client")
:::LeanPiDocs.rangePair "Kernel state forgery pins" (path := "LeanPi/Verified.lean") (startLine := 194) (endLine := 206) (hash := "40a7f5f38012974d")
The same build-time tests reject anonymous construction (`⟨...⟩`) and structure-update syntax (`{ s with ... }`) on `LifecycleState` and `LockClient` outside their kernel modules.
:::
::::

Production theorems (local gates, L1-L5, L7, L8, T2-T4, R7, and R8) are pinned with `#print axioms` in `LeanPi/Verified.lean`.
The ledger's finite `#model_check` and `#temporal_check` runs in `LeanPiSpec/` and `LeanPiSpecSlow/` are pinned by `#guard_msgs` diagnostic checks, and trace replays use direct `#guard` assertions.

# What stays trusted

1. *Proof checker and axioms.* Lean 4.35.0's kernel and compiler and the three standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
   `cvc5` is not in the trusted base for `LeanPiSpec/Smoke.lean` because `set_option veil.smt.trust false` (enforced by `scripts/CheckSmtTrust.lean`, D15) replays every solver answer as a Lean kernel proof.
2. *Model checkers.* Veil's interpreted explicit-state safety checker (with 63-bit state fingerprints; assuming uniform fingerprints, the collision probability is at most $`n(n-1)/2^{64}`, below $`6.0 \times 10^{-6}` on the 10.46M-state RPC run and below $`3 \times 10^{-6}` on the two largest auth threshold runs, D13) and Veil's temporal checker (backed by `Lasso`, storing exact product states in a map and set).
3. *Foreign code and runtime primitives.* The 33 pinned Lean `@[extern]` declaration signatures (backed by C functions in `c/shim.c`, `c/tui.c`, and `c/frontmatter.c`), `Std.Mutex`, and `Compat.Json.parse`.
4. *Hand-modelled glue and external code.* The 35 reviewed source spans (`CITED_SPANS`, covering `IO` glue, one C span, and one pure interactive guard) are read by hand and checksum-pinned in `scripts/fv-check.sh`.
   Pi 1.5.2 (`@earendil-works/pi-coding-agent`, `pi-agent-core`, `pi-ai`) and `proper-lockfile` 4.1.2 are transcribed into the Veil models by hand from JavaScript source.
5. *Environment and scheduler assumptions.* Atomic `mkdir` and `rename`; millisecond modification times; whole-second model ticks compared with continuous real time (a 7.95-second real-time stall after a 2.1-second mtime can cross Pi's 10-second cutoff, `DESIGN.md:27`); finite stall budgets (10 ticks for config locks, 8 ticks for auth locks) and zero-tick retries (D25); atomic publication of config writes in the model (D28); distinct full and `ToolCall.wireId` call IDs within one assistant reply (D21); fair scheduling and returning providers for L9 (D14); and reviewed interactive key handling for R6 (D8).
   No lock liveness proof exists.

# Unverified code and known parity limits

The following runtime code is tested (`LEANPI_LIVE=0 tests/run.sh`, `python3 -I tests/rpc.py --oracle`) and reviewed, not formally verified:

- Provider HTTP and SSE streaming (`LeanPi/Providers/*`, `LeanPi/Sse.lean`, `LeanPi/Curl.lean`) and the OAuth PKCE callback server (`LeanPi/OAuth.lean`).
- The terminal UI, Powerline footer, and interactive key loop (`LeanPi/Tui/*`, `LeanPi/Powerline.lean`, `LeanPi/Interactive.lean` beyond `refusedWhileRunning`).
- Tool bodies after a `Guard.Permit` is granted (`LeanPi/Tools/*`), and RPC's direct user `bash` command calling `Tools.executeBash` without a `Permit`.
- Project trust carve-outs: `.pi/settings.json`'s `sessionDir`, locking an existing `.pi/settings.json` during `readConfig`, `AGENTS.md`/`CLAUDE.md` in `Prompt.context`, and Powerline `git` status.
- Pre-lock `{}` creation of an absent `auth.json` (`ensureAuthFile` in `storeOAuth`), on-disk symlinks in package paths, and hard links or last-moment path swaps in `export_html`.
- In-place truncation writes on files, `settings.json`, and `trust.json` (a write failure after `ftruncate` can leave a partial file, `DESIGN.md:24`), undetected external in-place restores of an open session file (`DESIGN.md:25`), multi-process concurrent edits to a session file, and dropped queued messages if a session append throws after kernel handoff (D29).

# Pinned failures

Several ledger rows and model checks fail on purpose and remain pinned in source by `#guard` or `#guard_msgs` so behavior changes fail the build:

- *L6 / R3 (run lifecycle, kept to match Pi's escaping-error path).* When an error escapes the agent call to the session while messages are queued and no abort arrived, and flushes and settlement output succeed, both Pi and LeanPi settle with `aborted = false` and leave those messages queued (`LeanPi/LifecycleTraces.lean:207, 215-217`, `LeanPiSpec/Lifecycle.lean:967-975`).
- *K3 / K6 (`settings.json` absent at start, upstream Pi behavior).* Pi computes its first settings write before acquiring `settings.json.lock`, overwriting a concurrent LeanPi write at zero stall (`LeanPiSpec/ConfigLock.lean:488-501`).
- *K1 (`auth.json` with Pi's refresher, upstream Pi behavior).* In Pi alone at zero stall, a starting Pi removes Pi's refresher lock at 11 s before Pi's 15 s update (`LeanPiSpec/AuthLock.lean:773-778`).
  In mixed Run 3 at zero stall, two counterexamples begin with Pi's refresher losing its lock: Pi's unchecked release removes LeanPi's lock in one (`lean_*`), and both refreshers spend the same token in the other (`no_refresh_reuse`; `LeanPiSpec/AuthLock.lean:824-837`).
- *Stall-threshold boundaries.* Config locks fail by stale takeover at 11 ticks (K7, `LeanPiSpec/ConfigLock.lean:620-688`), and finite `auth.json` checks fail lock and data invariants at 9 ticks and freshness at 10 ticks (`LeanPiSpecSlow/AuthLockThreshold.lean:674-703`).

# Running the checks

From the repository root (wall times recorded in `FV-LEDGER.md` on 8-core Linux aarch64; "clean" means a clean checkout with Veil dependencies already built, and "cached" means a rerun with existing caches where the fast and slow spec builds overlapped):

1. Build all production modules and run the constructor audit (`LeanPi.Audit.run`) and `LeanPi.Verified` axiom and forgery checks:
   `lake build LeanPi` (59 s clean; 16.4 s cached).
2. Run the source, ledger, mutant, SMT-trust, and `CITED_SPANS` checksum gate:
   `sh scripts/fv-check.sh` (2 s with `LeanPi` built).
3. Build the fast Veil specifications (`Smoke`, `LockModel`, `Lifecycle`, `ConfigLock`, `AuthLock`):
   `lake build LeanPiSpec` (969 s clean; 380 s cached).
4. Build the slow `AuthLockThreshold` 8/9/10-tick finite checks:
   `lake build LeanPiSpecSlow` (6,323 s clean; 2,496 s cached).
5. Run the offline macOS test suite and optional Pi RPC oracle comparison:
   `LEANPI_LIVE=0 tests/run.sh` and `python3 -I tests/rpc.py --oracle`.
6. Build this manual and slides from `docs/`:
   `lake build`, `lake exe vbp build`, `lake env lean --run LeanPiSlidesMain.lean` (or `lake exe leanpi-slides` on macOS), and `python3 scripts/export-public.py --destination _out/site/public --slides _out/slides`.
