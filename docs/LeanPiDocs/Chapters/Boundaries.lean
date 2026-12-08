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

The default `LeanPiVerification` target imports `PROOF.LeanPiProofs.Code.Verified` and checks two things at elaboration time: each listed production result uses only its pinned subset of Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and outside each defining module, anonymous construction (`⟨...⟩`) fails for all six audited types, `Nonempty` synthesis fails for `Guard.Permit`, `Settings.ProjectAccess`, and `Auth.CheckedSplice`, and record-update syntax (`{ s with ... }`) fails for `LifecycleState` and `LockClient`.

::::definition "verified_axiom_pins" (uses := "thm_parse_safe, thm_first_denial_none, thm_check_gate_ok")
:::LeanPiDocs.rangePair "PROOF.LeanPiProofs.Code.Verified sample (canary, parser, guard)" (path := "SRC/LEAN/PROOF/LeanPiProofs/Code/Verified.lean") (startLine := 30) (endLine := 57) (hash := "94d731b7ff3b3d5b")
This opening sample from `SRC/LEAN/PROOF/LeanPiProofs/Code/Verified.lean` pins `#guard_msgs in #print axioms` and negative forgery checks for `AuditCanary`, `PackageSource`, and `Guard`.
Later sections of the same file pin the listed production results in `Settings`, `Auth`, `LifecycleTheorems`, `TranscriptTheorems`, `Session`, and `LockTheorems` (K8), plus `Nonempty` failure checks for `Settings.ProjectAccess` and `Auth.CheckedSplice`.
:::
::::

::::definition "verified_kernel_forgery" (uses := "lifecycle_state, lock_client")
:::LeanPiDocs.rangePair "Kernel state forgery pins" (path := "SRC/LEAN/PROOF/LeanPiProofs/Code/Verified.lean") (startLine := 221) (endLine := 233) (hash := "40a7f5f38012974d")
The same build-time tests reject anonymous construction (`⟨...⟩`) and structure-update syntax (`{ s with ... }`) on `LifecycleState` and `LockClient` outside their kernel modules.
:::
::::

Theorems about production code (local gates, L1-L5, L7, L8, T2-T4, R7, R8, and K8) are pinned with `#print axioms` in `SRC/LEAN/PROOF/LeanPiProofs/Code/Verified.lean`.
The kernel-bound multi-process lock theorems (K9-K11) pin `#print axioms` in `SRC/LEAN/PROOF/LeanPiProofs/Models/ConfigLockKernel.lean`, `SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockRefines.lean`, and `SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockKernel.lean`.
The ledger's finite `#model_check` and `#temporal_check` runs in `SRC/LEAN/SPEC/LeanPiSpec/` are pinned by `#guard_msgs` diagnostic checks, and trace replays use direct `#guard` assertions (with stage D's 25 tagged checks checksum-pinned in `STAGE_D_PINS`, D42).

# What stays trusted

1. *Proof checker and axioms.* Lean 4.35.0's kernel and compiler and the three standard axioms `propext`, `Classical.choice`, and `Quot.sound`, pinned per theorem in `SRC/LEAN/PROOF/LeanPiProofs/Code/Verified.lean` and for K9-K11 in `SRC/LEAN/PROOF/LeanPiProofs/Models/ConfigLockKernel.lean`, `SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockKernel.lean`, and `SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockRefines.lean`.
   K9 and K10 also rest on `#check_invariants` with `set_option veil.smt.trust false`, which replays each `cvc5` answer as a kernel-checked Lean proof.
   Nine `Tick` verification conditions are proved by hand (two in `ConfigLockAll`, seven in `AuthLockAll`, D32, D38).
   `SRC/LEAN/PROOF/LeanPiProofs/Audit/CheckSmtTrust.lean` enforces `veil.smt.trust false` and rejects weakening `veil.synthesizer.trust` or `veil.violationIsError` (D15, D37).
   As in the finite checks, the Pi and filesystem steps of K9-K11 are modelled by hand.
2. *Model checkers.* Veil's interpreted explicit-state safety checker (with 63-bit state fingerprints; assuming uniform fingerprints, the collision probability is at most $`n(n-1)/2^{64}`, below $`6.0 \times 10^{-6}` on the 10.46M-state RPC run and below $`3 \times 10^{-6}` on the two largest auth threshold runs, D13) and Veil's temporal checker (whose verdicts Veil proves correct in Lean, backed by `Lasso` storing exact product states).
   Each checker result covers only its stated finite instance.
   TLC cross-checks the 31 settings and trust runs ({LeanPiDocs.sourceLink "tla/ConfigLock.tla"}[tla/ConfigLock.tla], {LeanPiDocs.sourceLink "scripts/tlc-check.sh"}[scripts/tlc-check.sh], D40).
   No formal claim depends on it.
3. *Binding and foreign code.* Production changes kernel state only through `lifecycleStep .real` and `lockStep .real`, enforced by `LeanPi.Audit.run` and `scripts/fv-check.sh`.
   The 33 pinned Lean `@[extern]` declaration signatures (backed by `SRC/LEAN/c/shim.c`, `SRC/LEAN/c/tui.c`, and `SRC/LEAN/c/frontmatter.c`), `Std.Mutex`, and `Compat.Json.parse` stay trusted.
   The 35 reviewed source spans (`CITED_SPANS`, covering thread control flow and filesystem glue between kernel calls, one C span, and one interactive guard) are read by hand and checksum-pinned in `scripts/fv-check.sh`, so an edit fails the check until the model is re-read.
4. *External Pi code.* Pi 1.5.2 (`@earendil-works/pi-coding-agent`, `pi-agent-core`, `pi-ai`) and `proper-lockfile` 4.1.2 are read and cited by line, and modelled by hand.
5. *Environment and scheduler assumptions.* The lock models assume atomic `mkdir` and `rename`, millisecond modification times, and whole-second model ticks compared with continuous real time (a 7.95-second real-time stall after a 2.1-second mtime can cross Pi's 10-second cutoff, `DESIGN.md:27`).
   Stalls stay within per-run budgets for K1-K7 and per-hold and per-stat-window budgets for K9-K11 (`MaxPause + MaxGap ≤ 10` for K9, `MaxPause + MaxGap ≤ 8` for K10, D30), with zero-tick retries (D25) and atomic publication of config writes (D28).
   K9 assumes each writer updates one fixed key disjoint from the other writers' keys and from the starting entries (`trust-manager.js:194-207` `setMany` deletes every key for a path before writing, so a decision for a starting entry's path is outside the model).
   K10 assumes `auth.json` exists at the start with both entries, cold Pi adapters, Pi writers writing only provider B, rotated refresh tokens, publication before unlock, and Pi starting its next operation after its update timer finishes (D38).
   K11 assumes ghost lock generations stand for directory identity and Pi starts its next operation after its update timer finishes (D39).
   Other stages assume distinct full and `ToolCall.wireId` call IDs within one assistant reply (D21), fair scheduling and returning providers for L9 (D14), and reviewed interactive key handling for R6 (D8).
   No lock liveness proof exists.

# Unverified code and known parity limits

The following runtime code is tested (`LEANPI_LIVE=0 tests/run.sh`, `python3 -I tests/rpc.py --oracle`) and reviewed, not formally verified:

- Provider HTTP and SSE streaming (`LeanPi/Providers/*`, `SRC/LEAN/CODE/LeanPi/Sse.lean`, `SRC/LEAN/CODE/LeanPi/Curl.lean`) and the OAuth PKCE callback server (`SRC/LEAN/CODE/LeanPi/OAuth.lean`).
- The terminal UI, Powerline footer, and interactive key loop (`LeanPi/Tui/*`, `SRC/LEAN/CODE/LeanPi/Powerline.lean`, `SRC/LEAN/CODE/LeanPi/Interactive.lean` beyond `refusedWhileRunning`).
- Tool bodies after a `Guard.Permit` is granted (`SRC/LEAN/CODE/LeanPi/Tools/`), and RPC's direct user `bash` command calling `Tools.executeBash` without a `Permit`.
- Project trust carve-outs: `.pi/settings.json`'s `sessionDir`, locking an existing `.pi/settings.json` during `readConfig`, `AGENTS.md`/`CLAUDE.md` in `Prompt.context`, and Powerline `git` status.
- Pre-lock `{}` creation of an absent `auth.json` (`ensureAuthFile` in `storeOAuth`), on-disk symlinks in package paths, and hard links or last-moment path swaps in `export_html`.
- In-place truncation writes on files, `settings.json`, and `trust.json` (a write failure after `ftruncate` can leave a partial file, `DESIGN.md:24`), undetected external in-place restores of an open session file (`DESIGN.md:25`), multi-process concurrent edits to a session file, and dropped queued messages if a session append throws after kernel handoff (D29).

# Pinned failures

Several ledger rows and model checks fail on purpose and remain pinned in source by `#guard` or `#guard_msgs` so behavior changes fail the build:

- *L6 / R3 (run lifecycle, kept to match Pi's escaping-error path).* When an error escapes the agent call to the session while messages are queued and no abort arrived, and flushes and settlement output succeed, both Pi and LeanPi settle with `aborted = false` and leave those messages queued (`SRC/LEAN/PROOF/LeanPiProofs/Code/LifecycleTraces.lean:207, 215-217`, `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/Lifecycle.lean:967-975`).
- *K3 / K6 (`settings.json` absent at start, upstream Pi behavior).* Pi computes its first settings write before acquiring `settings.json.lock`, overwriting a concurrent LeanPi write at zero stall (`SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLock.lean:488-501`).
- *K1 and K11 (`auth.json` with Pi's refresher, upstream Pi behavior).* In Pi alone at zero stall, a starting Pi removes Pi's refresher lock at 11 s before Pi's 15 s update (`SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/AuthLock.lean:773-778`).
  In mixed Run 3 at zero stall, two counterexamples begin with Pi's refresher losing its lock: Pi's unchecked release removes LeanPi's lock in one (`lean_*`), and both refreshers spend the same token in the other (`no_refresh_reuse`; `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/AuthLock.lean:824-837`).
  In the multi-process system (K11, D39), LeanPi's ownership and freshness both fail at zero stall in two schedules, each with a starting Pi: two LeanPi refreshers and one Pi refresher, or one LeanPi refresher and two Pi refreshers (`SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockKernel.lean:2216-2219`), because Pi's unchecked release removes LeanPi's lock and LeanPi then records or touches another process's new lock (`contBroken`).
- *Stall-threshold and stat-window boundaries.* Config locks fail by stale takeover at 11 ticks (K7, `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLock.lean:620-688`; K9 hold and stat-window replays at 11 ticks, `SRC/LEAN/PROOF/LeanPiProofs/Models/ConfigLockKernel.lean:788-814`). Finite `auth.json` checks fail lock and data invariants at 9 ticks and freshness at 10 ticks (`SRC/LEAN/SPEC/LeanPiSpec/SECONDARY_SPECS/Slow/AuthLockThreshold.lean:674-703`), and the multi-process `auth.json` system replays ownership and freshness failure at 9 ticks late (`SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockKernel.lean:2220-2222`) and ownership failure across an 11-tick stat window (`SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockRefines.lean:952-953`).

# Running the checks

From the repository root (stage D clean-clone wall times recorded in `FV-LEDGER.md` on 8-core Linux aarch64 at `5cc4388`, with Veil packages already built):

1. Build all production modules and run the constructor audit (`LeanPi.Audit.run`) and `PROOF.LeanPiProofs.Code.Verified` axiom and forgery checks:
   `(cd SRC/LEAN && lake build LeanPiVerification)` (23 s).
2. Run the source, ledger (32 rows), mutant, SMT-trust, `CITED_SPANS` (35 spans), and `STAGE_D_PINS` (25 stage-D checks) gate:
   `sh scripts/fv-check.sh` (3 s).
3. Build the Veil specifications and kernel-refinement proofs (`Smoke`, `LockModel`, `Lifecycle`, `ConfigLock`, `ConfigLockTen`, `ConfigLockAll`, `ConfigLockKernel`, `AuthLock`, `AuthLockAll`, `AuthLockKernel`, `AuthLockRefines`):
   `(cd SRC/LEAN && lake build LeanPiSpec LeanPiProofs)` (923 s; `AuthLockAll` takes 886 s).
4. Build the slow `AuthLockThreshold` 8/9/10-tick finite checks:
   `(cd SRC/LEAN && lake build LeanPiSpecSlow)` (1,983 s; `AuthLockThreshold` takes 1,981 s).
5. Run the optional TLC cross-check over all 31 settings and trust runs (needs Java and `tla2tools.jar`, D36, D40):
   `JAVA=/path/to/java TLA2TOOLS=/path/to/tla2tools.jar sh scripts/tlc-check.sh` (20 s).
6. Run the offline macOS test suite and optional Pi RPC oracle comparison:
   `LEANPI_LIVE=0 tests/run.sh` and `python3 -I tests/rpc.py --oracle`.
7. From `docs/`, run `git rev-parse HEAD > source-revision` to pin source links to the checkout. Then run
   `lake build LeanPiDocs LeanPiSlides`, `lake exe vbp build`, and `lake env lean --run LeanPiSlidesMain.lean`.
   From the repository root, export the site with `python3 docs/scripts/export-public.py --destination _site --slides docs/_out/slides`.
