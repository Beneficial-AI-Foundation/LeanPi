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
This chapter gathers the build-time axiom and forgery pins, the trusted computing base, the modules that remain unverified, the pinned failing properties, and the commands to run each check.

# Build-time axiom and forgery pins

`Main.lean` imports `LeanPi.Verified`, so every build of the `leanpi` binary checks two things at elaboration time: each listed production result uses only its pinned subset of Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and outside each defining module, anonymous construction (`⟨...⟩`) fails for all six audited types, `Nonempty` synthesis fails for `Guard.Permit`, `Settings.ProjectAccess`, and `Auth.CheckedSplice`, and record-update syntax (`{ s with ... }`) fails for `LifecycleState` and `LockClient`.

::::definition "verified_axiom_pins" (uses := "audit_canary_mint, thm_parse_safe, thm_first_denial_none, thm_check_gate_ok")
:::LeanPiDocs.sourcePair "LeanPi.Verified sample (canary, parser, guard)" (path := "LeanPi/Verified.lean") (startLine := 30) (endLine := 58) (hash := "24e6cca6b1a930a3")
This opening sample from `LeanPi/Verified.lean` pins `#guard_msgs in #print axioms` and negative forgery checks for `AuditCanary`, `PackageSource`, and `Guard`.
Later sections of the same file pin the listed production results in `Settings`, `Auth`, `LifecycleTheorems`, `TranscriptTheorems`, `Session`, and `LockTheorems`, plus `Nonempty` failure checks for `Settings.ProjectAccess` and `Auth.CheckedSplice`.
:::
::::

::::definition "verified_kernel_forgery" (uses := "lifecycle_state, lock_client")
:::LeanPiDocs.sourcePair "Kernel state forgery pins" (path := "LeanPi/Verified.lean") (startLine := 221) (endLine := 234) (hash := "effe33c29f970da5")
The same build-time tests reject anonymous construction (`⟨...⟩`) and structure-update syntax (`{ s with ... }`) on `LifecycleState` and `LockClient` outside their kernel modules.
:::
::::

Where axiom pins live depends on the kind of check:

- Production theorems (P1 through P4, L1 through L8, T2 through T4, R7, R8, K8) are pinned in `LeanPi/Verified.lean`.
- Unbounded lock theorems (`ConfigLockAll.reachable_invariants`, `ConfigLockKernel.safe_production`, `AuthLockAll.reachable_invariants`, `AuthLockKernel.safe_production`) are pinned in their respective `LeanPiSpec/` files to `[propext, Classical.choice, Quot.sound]`, while `AuthLockKernel.fresh_of_conditions_production` (K11) is pinned in `LeanPiSpec/AuthLockKernel.lean` to `[propext, Quot.sound]`.
- Finite `#model_check` and `#temporal_check` runs are pinned by `#guard_msgs` diagnostic checks, and trace replays use direct `#guard` assertions, with no per-theorem `#print axioms` command.

# What stays trusted

1. *Proof checker and axioms.* Lean 4.35.0's kernel and compiler and the three standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
   `cvc5` is not in the trusted base for K9 and K10 because `set_option veil.smt.trust false` (enforced by `scripts/CheckSmtTrust.lean`) replays every solver answer as a Lean kernel proof.
2. *Model checkers.* Veil's interpreted explicit-state safety checker (with 63-bit state fingerprints; assuming uniform fingerprints, the collision probability is at most $`n(n-1)/2^{64}`, below $`6.0 \times 10^{-6}` on the 10.46M-state RPC run and below $`3 \times 10^{-6}` on the two largest auth threshold runs, D13) and Veil's temporal checker (backed by `Lasso`, storing exact product states in a map and set).
   TLC is an independent cross-check for `tla/ConfigLock.tla`, not part of any theorem's trusted base.
3. *Foreign code and runtime primitives.* The 33 pinned Lean `@[extern]` declaration signatures (backed by C functions in `c/shim.c`, `c/tui.c`, and `c/frontmatter.c`), `Std.Mutex`, and `Compat.Json.parse`.
4. *Hand-modelled glue and external code.* The 35 reviewed source spans (`CITED_SPANS`, covering `IO` glue, one C span, and one pure interactive guard) are read by hand and checksum-pinned in `scripts/fv-check.sh`.
   Pi 1.5.2 (`@earendil-works/pi-coding-agent`, `pi-agent-core`, `pi-ai`) and `proper-lockfile` 4.1.2 are transcribed into the Veil and TLA+ models by hand from JavaScript source.
5. *Environment and scheduler assumptions.* Atomic `mkdir` and `rename`; millisecond modification times; whole-second model ticks compared with continuous real time (a 7.95-second real-time stall after a 2.1-second mtime can cross Pi's 10-second cutoff, `DESIGN.md:27`); per-hold stall bounds (`MaxPause ≤ 10` for config locks, `MaxPause ≤ 8` for auth locks); publication of a successful OAuth refresh before unlock (D38); distinct full and `ToolCall.wireId` call IDs within one assistant reply (D21); fair scheduling and returning providers for L9 (D14); and reviewed interactive key handling for R6 (D8).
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
- *K3 / K6 (`settings.json` absent at start, upstream Pi behavior).* Pi computes its first settings write before acquiring `settings.json.lock`, overwriting a concurrent LeanPi write at zero stall (`LeanPiSpec/ConfigLock.lean:488-501`, `LeanPiSpec/ConfigLockKernel.lean:1089-1098`).
- *P5 / K1 (`auth.json` with Pi's refresher, upstream Pi behavior).* In Pi alone at zero stall, a starting Pi removes Pi's refresher lock at 11 s before Pi's 15 s update (`LeanPiSpec/AuthLock.lean:773-778`).
  In mixed Run 3 at zero stall, two counterexamples begin with Pi's refresher losing its lock: Pi's unchecked release removes LeanPi's lock in one (`lean_*`), and both refreshers spend the same token in the other (`no_refresh_reuse`; `LeanPiSpec/AuthLock.lean:824-837`).
- *K11 (`auth.json` with multiple refreshers).* Four-process concrete replays (`twoLean`, `twoRefreshers`) break LeanPi ownership and freshness at zero stall next to Pi's refresher because `proper-lockfile` calls unchecked `rmdir`, and `nineTicks` breaks them at 9 late ticks without Pi's refresher (`LeanPiSpec/AuthLockKernel.lean:2640-2672`).
- *Stall-threshold boundaries.* Config locks fail by stale takeover at 11 ticks (K7, `LeanPiSpec/ConfigLock.lean:620-688`), and finite `auth.json` checks fail lock and data invariants at 9 ticks and freshness at 10 ticks (`LeanPiSpecSlow/AuthLockThreshold.lean:674-703`).

# Running the checks

From the repository root:

1. Build all production modules and run the constructor audit (`LeanPi.Audit.run`) and `LeanPi.Verified` axiom/forgery checks:
   `lake build LeanPi` (recorded clean-clone stage D Linux aarch64 wall time at `b723732`: 25 s).
2. Run the source, ledger, mutant, SMT-trust, and `CITED_SPANS` checksum gate:
   `sh scripts/fv-check.sh` (4 s with `LeanPi` built).
3. Build the fast Veil specifications (`Smoke`, `Lifecycle`, `ConfigLock`, `ConfigLockTen`, `AuthLock`, `ConfigLockAll`, `ConfigLockKernel`, `AuthLockAll`, `AuthLockKernel`, `AuthLockRefines`):
   `lake build LeanPiSpec` (722 s, of which `AuthLockAll` took 691 s).
4. Build the slow `AuthLockThreshold` 8/9/10-tick finite checks:
   `lake build LeanPiSpecSlow` (2,025 s).
5. Run the standalone TLC cross-check over all 31 settings and trust configurations (requires Java on `PATH` or an absolute `JAVA` path, plus an absolute `TLA2TOOLS` path because the script invokes Java from a scratch directory):
   `JAVA=/path/to/java TLA2TOOLS=/abs/path/to/tla2tools.jar sh scripts/tlc-check.sh` (21 s).
6. Run the offline macOS test suite and optional Pi RPC oracle comparison:
   `LEANPI_LIVE=0 tests/run.sh` and `python3 -I tests/rpc.py --oracle`.
7. Build this manual and slides from `docs/`:
   `lake build`, `lake exe vbp build`, `lake env lean --run LeanPiSlidesMain.lean` (or `lake exe leanpi-slides` on macOS), and `python3 scripts/export-public.py --destination _out/site/public --slides _out/slides`.
