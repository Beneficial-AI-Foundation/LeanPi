import VersoManual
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
import LeanPi.Transcript
import LeanPi.TranscriptTheorems

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open LeanPi

#doc (Manual) "What \"Verified\" Means Here" =>
%%%
tag := "evidence"
%%%

LeanPi is a Lean 4.35.0 port of the Pi 1.5.2 coding agent (`@earendil-works/pi-coding-agent`, `@earendil-works/pi-agent-core`, and `@earendil-works/pi-ai`).
It reads and writes Pi's files, including `auth.json`, `settings.json`, `trust.json`, JSONL sessions, and managed packages (`README.md`, `DESIGN.md`).
Formal verification in this repository checks specific safety, concurrency, and data-preservation properties of LeanPi's core logic at commit `6c405e4`.

This document uses four kinds of evidence.
Every claim in this manual and in the accompanying slides states which kind of evidence supports it, where the check lives, what remains trusted, and where the claim stops.

# The Four Kinds of Evidence

* *(a) Lean theorem.*
  A mathematical proof checked by the Lean 4.35.0 kernel about a production function or a pure kernel step function that LeanPi calls.
  `LeanPi/Verified.lean` pins the axioms of each verified theorem and checker with `#guard_msgs in #print axioms`, allowing only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) or no axioms at all.
  A Lean theorem holds for every input or every event sequence that its statement quantifies over.
  It does not prove properties of IO code outside that pure function or kernel.

* *(b) Veil model check.*
  An explicit-state search (`#model_check interpreted`) or temporal liveness check (`#temporal_check ... interpreted`) of a hand-written Veil transition system over named finite instances, with expected outcomes pinned by `#guard_msgs`.
  Every model-check verdict in `FV-LEDGER.md` names its finite instance, states that no state constraints are imposed (finite budgets bound each run), and gives the exact explored state count.
  Veil truncates 64-bit state hashes to 63-bit fingerprints.
  Under a uniform-hash assumption (`FV-DECISIONS.md`, D13), a run that stores `n` states has a fingerprint collision with probability at most `n(n - 1) / 2^64`:
  * below `6.0 × 10^-6` for the largest lifecycle run (`10,461,506` states),
  * below `3 × 10^-6` for the two `auth.json` lock threshold runs (`5,487,352` and `7,181,163` states),
  * below `10^-7` for all other runs (at most `877,641` states).
  A fingerprint collision could hide an unexplored state, so a passing Veil run is a finite check with that collision bound, not a proof.
  For `#temporal_check`, Veil proves its temporal checker sound in Lean (`FV-LEDGER.md`).
  The model calls LeanPi's real kernel step functions ({name}`Lifecycle.lifecycleStep` or {name}`Lock.lockStep`), while the surrounding thread control flow, filesystem calls, and Pi's behaviour are modelled by hand.
  Those hand-written LeanPi spans are tied to production only by line ranges whose `cksum` checksums `scripts/fv-check.sh` (`CITED_SPANS`) pins, not by proof.
  One smoke specification (`LeanPiSpec/Smoke.lean`) also runs `#check_invariants` with cvc5 under `set_option veil.smt.trust false` (D15), so Veil replays each of cvc5's six answers as a proof checked by the Lean kernel.

* *(c) Trusted assumption.*
  A property of the environment, runtime, unmodelled UI or IO code, or external software that proofs and model checks rely on without verifying.
  Examples include `Std.Mutex` mutual exclusion, atomic `mkdir`, millisecond modification times, POSIX `rename` atomicity, a working RPC output channel, fair thread scheduling for liveness (D14), distinct tool-call ids within one assistant reply (D21), and the terminal UI's key handling (D8).

* *(d) Test.*
  Executable tests run by `tests/run.sh` on macOS (building five Lean test binaries, running four of them, and running eight Python suites including race replays in `tests/rpc.py`) and build-time `#guard` checks in Lean modules.
  Tests give evidence about observed behaviour on specific inputs and fixtures, not a proof over all inputs.

# How Formal Checks Bind to Production Code

Lean 4.35.0 does not prove properties directly over arbitrary `IO` code.
LeanPi therefore puts critical decisions into pure functions, witness types, and pure state-machine kernels, then enforces the boundary at build time (`FV-LEDGER.md`, `LeanPi.lean`, `scripts/fv-check.sh`).

Four binding kinds appear across the verification work:

* *Production function.*
  The theorem quantifies directly over the pure function that production calls, such as {name}`PackageSource.parse`, {name}`Transcript.closePending`, or {name}`Session.projectEntries`.

* *Kernel.*
  Production stores shared state inside a witness structure with a `private` constructor and changes it only through a single pure step function passed `.real`: {name}`Lifecycle.lifecycleStep` for {name}`Lifecycle.LifecycleState` (in `LeanPi/Agent.lean`) and {name}`Lock.lockStep` for {name}`Lock.LockClient` (in `LeanPi/Auth.lean` and `LeanPi/Settings.lean`).
  Theorems quantify over all event sequences of the step function, and Veil models call that same step function directly (`FV-DECISIONS.md`, D1).

* *Witness and constructor audit.*
  A witness type carries evidence that a check passed: {name}`AuditCanary`, {name}`Guard.Permit`, {name}`Settings.ProjectAccess`, {name}`Auth.CheckedSplice`, {name}`Lifecycle.LifecycleState`, and {name}`Lock.LockClient`.
  Because Lean's `private` keyword alone does not block forgery through tactics, generated wrappers, `opaque`, or `@[extern]` declarations, `lake build LeanPi` runs `LeanPi.Audit.run` (`LeanPi.lean`) over elaborated terms in every `LeanPi.*` module and `Main`.
  It checks that only exact pinned minters construct each witness (with kernel modules and theorem-module theorems and matchers allowed to destructure kernel states, D16).
  It rejects `unsafe`, `implemented_by`, initializers, and non-standard postulates (including `sorryAx`), and it pins every unfolded `@[extern]` signature (33 entries in `LeanPi.lean:176-209`).
  `LeanPi/Verified.lean` adds negative forgery tests (`#guard_msgs`) and `#print axioms` pins, and `Main` imports `LeanPi/Verified.lean` so every `leanpi` build runs them.

* *Model.*
  A hand-written Veil model follows Pi 1.5.2 (`proper-lockfile` 4.1.2) by cited line ranges and follows LeanPi's IO glue by cited spans pinned in `CITED_SPANS` (`scripts/fv-check.sh`).

# The Verification Ledger Discipline

`FV-LEDGER.md` lists every stage A, B, and C property and candidate race (`L1`–`L9`, `R1`–`R8`, `T1`–`T4`, `K1`–`K7`).
`scripts/fv-check.sh` reads `FV-LEDGER.md` and fails unless every enforced row has build-time `-- ledger: <row> <part>` checks in `LeanPi/` or `LeanPiSpec*/`:

* a *verdict* pin (pinned `#print axioms` for a theorem, or `#guard_msgs`-pinned `#model_check` or `#temporal_check` for a checker),
* a *failing* trace and *passing* variant for rows that fail on production, or a *failing* trace of the old behaviour and a passing *verdict* for fixed races,
* a *canary* showing that the states the property talks about are reachable,
* a *mutant* checking that a named code-side variant breaks the property (parsed by `scripts/CheckMutants.lean`),
* a decisions entry (`D1`–`D29` in `FV-DECISIONS.md`) for every failing, fixed, or refuted row.

# Checked References in These Docs

This documentation lives in a separate Lake project in `docs/` that depends on the root `LeanPi` package by path (`".."`).
Declaration references into `LeanPi/` (such as {name}`Lifecycle.real_exclusion` and {name}`Lock.lockStep`) are resolved and checked at build time by Verso's `{name}` role.
`docs/` never imports `LeanPiSpec` or `LeanPiSpecSlow`, so building these docs does not compile Veil.
Specification modules and checker runs are cited by repository path.
