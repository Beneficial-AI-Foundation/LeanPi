import VersoManual

open Verso.Genre Manual

#doc (Manual) "Check It Yourself" =>
%%%
tag := "check-yourself"
%%%

Follow these steps from the repository root to re-run every build-time audit, specification check, and test suite.
Recorded wall times come directly from `FV-LEDGER.md:90-102` (measured in a Linux aarch64 8-core sandbox: first from a clean clone at `1e455b6` with Veil packages already built, and second in a cached review rerun through `cb99d10`).

# Verification Commands (Repository Root)

1. Build all production modules, axiom and forgery pins (`LeanPi/Verified.lean`), and the elaborated-term constructor audit (`LeanPi.lean`):
   ```
   lake build LeanPi
   ```
   Recorded wall time: *59 s* (clean clone, Veil built) or *16.4 s* (cached rerun).

2. Run all 13 source, audit, ledger, SMT-trust, mutant, and `CITED_SPANS` checks:
   ```
   sh scripts/fv-check.sh
   ```
   Recorded wall time: *2 s* (with `LeanPi` already built) or *1.0 s* (source audit on the cached rerun).
   `scripts/fv-check.sh` invokes `lake build LeanPi`, checks `FORBIDDEN_WORDS`, `EXTERN_FILES`, `WITNESSES`, `CALL_SITE_LIMITS`, `PROJECT_DIR_LITERALS`, root imports, `SPEC_FORBIDDEN` plus `scripts/CheckSmtTrust.lean`, no Veil imports in `LeanPi/`, `check_kernel_state`, `KERNEL_CALLS` (`.real`), every ledger row part plus `scripts/CheckMutants.lean`, and every `CITED_SPANS` checksum.

3. Build the fast Veil specifications (`Smoke`, `Lifecycle`, `AuthLock`, `ConfigLock`):
   ```
   lake build LeanPiSpec
   ```
   Recorded wall time: *969 s* (clean clone, Veil built) or *380.2 s* (cached rerun overlapped with the slow build).
   Rebuilding only the final sync-probe change took *48.4 s*.
   In the working tree, the three main spec modules alone took about *5 min 45 s* (`AuthLock`), *4 min* (`Lifecycle`), and *45 s* (`ConfigLock`).

4. If you want to re-run the `auth.json` stall-threshold checks (`8`, `9`, and `10` ticks in `LeanPiSpecSlow/AuthLockThreshold.lean`), build the slow specification library:
   ```
   lake build LeanPiSpecSlow
   ```
   Recorded wall time: *6,323 s* (clean clone, of which `AuthLockThreshold` took *4,195 s*) or *2,496.2 s* (cached rerun overlapped with `LeanPiSpec`).

5. On Apple Silicon macOS with Homebrew `libyaml` and the macOS 26 SDK installed (`README.md`), run the executable test suite and race replays:
   ```
   LEANPI_LIVE=0 tests/run.sh
   ```
   `tests/run.sh` builds `leanpi` and five Lean test binaries, runs `sh scripts/fv-check.sh`, runs four of those Lean test binaries (`leanpi-tui-tests`, `leanpi-agent-tests`, `leanpi-oauth-tests`, `leanpi-resource-tests`), and runs eight Python test files (`datasafety.py`, `mock.py` plain and `--interactive`, `oauth.py`, `tui.py`, `rpc.py`, `packages.py`, `extensions.py`, `powerline.py`).
   The Linux sandbox audit did not run the macOS link or `tests/run.sh` (`FV-LEDGER.md:120`), so no wall time is listed for it in `FV-LEDGER.md`.

# Building These Docs and Slides (`docs/`)

These docs and slides live in the separate Lake project in `docs/` (toolchain `leanprover/lean4:v4.35.0`).

1. Enter `docs/` and compile the documentation library, the slides library, and both HTML generators:
   ```
   cd docs
   lake build
   ```

2. Generate the multi-page and single-page documentation HTML (written to `docs/_out/docs/html-multi/` and `docs/_out/docs/html-single/`):
   ```
   lake exe leanpi-docs
   ```

3. Generate the offline `reveal.js` slides (written to `docs/_out/slides/index.html`):
   ```
   lake exe leanpi-slides
   ```

4. Serve either output directory over local HTTP to view hover tooltips and slides cleanly in a browser:
   ```
   python3 -m http.server -d _out/docs/html-multi
   python3 -m http.server -d _out/slides
   ```
