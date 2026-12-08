import VersoManual
import VersoBlueprint
import LeanPiDocs.Code
import LeanPiDocs.Diagrams

open Verso.Genre
open Verso.Genre.Manual
open LeanPiDocs

#doc (Manual) "What LeanPi is, and why Lean" =>

A language model takes a message history and tool definitions and returns one assistant reply.
LeanPi is the local harness around that call: it builds the system prompt, streams replies over HTTP, reads files, runs shell commands, saves sessions, refreshes OAuth tokens, and sends tool results back until the model stops calling tools.

LeanPi is a Lean 4.35.0 port of the Pi coding agent, version 1.5.2.
It is an AI-built work in progress, and `DESIGN.md` and Chapter 8 list the parity gaps that remain.
LeanPi provides four built-in tools (`read`, `write`, `edit`, and `bash`) and connects to OpenAI Codex over OAuth PKCE, Anthropic, and OpenAI-compatible chat APIs through `libcurl` and server-sent events.
You can run it as a full-screen terminal UI, as a print or JSON command (`-p`, `text`, or `json`), or as a JSON-over-stdio RPC server (`rpc`), alongside `--login`, `--logout`, `--update`, and package commands.
The documented binary build targets Apple Silicon macOS with Homebrew `libyaml` and the macOS 26 SDK; Linux aarch64 is used for Lean compilation and Veil spec builds.

LeanPi reads and writes Pi's agent directory, `~/.pi/agent` (or `PI_CODING_AGENT_DIR` when set).
Both programs share `auth.json` credentials, `settings.json` preferences, `trust.json` repository decisions, managed packages, and `.jsonl` session trees on disk.
A session started in Pi appears in LeanPi's `/resume` menu, and both programs can run at the same time against the same files.

:::LeanPiDocs.turnLoopDiagram
:::

# Why Lean, and why Veil

LeanPi exists to build a coding-agent harness that deserves more trust because its critical parts are formally verified.
Writing the harness in Lean puts the program and its proofs in one language.
The pure functions compiled into the `leanpi` binary are the same definitions that Lean's kernel proves theorems about at build time, so there is no separate model of those functions to keep in sync with the code.

The riskiest parts of a harness are concurrent: threads inside one process, and LeanPi and Pi processes sharing files and locks on disk.
Concurrency bugs live in interleavings that ordinary tests rarely hit.
Veil (`verse-lab/veil`) is a Lean 4 framework for writing concurrent protocols as transition systems in the style of TLA+ and checking them inside Lean.
Veil checks finite instances by explicit-state model checking and temporal liveness search.
With `veil.smt.trust false`, it also checks invariants over all instances by sending verification conditions to an SMT solver (`cvc5`) and replaying each solver answer as a Lean proof.
Because Veil runs in Lean, a Veil model calls LeanPi's production step functions (`lifecycleStep` and `lockStep`) directly (D1), rather than a hand copy in another language.

In LeanPi on `main`, Veil checks two concurrent areas plus a setup test:

- *RPC run-lifecycle threads.* `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/Lifecycle.lean` models the RPC reader, prompt worker, manual compaction, and bash tasks around `LeanPi.Lifecycle.lifecycleStep`. Veil's `#model_check interpreted` searches bounded schedules for safety violations, and `#temporal_check` checks eventual prompt settlement under weak fairness.
- *Shared file locks with Pi.* Finite models (`SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLock.lean`, `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLockTen.lean`, `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/AuthLock.lean`, and `SRC/LEAN/SPEC/LeanPiSpec/SECONDARY_SPECS/Slow/AuthLockThreshold.lean`) step LeanPi through `LeanPi.Lock.lockStep` alongside hand-transcribed Pi 1.5.2 processes. Inductive models (`SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLockAll.lean` with `SRC/LEAN/PROOF/LeanPiProofs/Models/ConfigLockKernel.lean`, and `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/AuthLockAll.lean` with `SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockKernel.lean` and `SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockRefines.lean`) prove lock properties for any finite number of processes using `#check_invariants` (`veil.smt.trust false`) and refinement to `lockStep .real`.
- *Setup check.* `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/Smoke.lean` checks a small two-action mutex with both `#model_check interpreted` and `#check_invariants` (`veil.smt.trust false`, D15).

## Is there a TLA+ model?

Yes, for the settings and trust lock model.
{LeanPiDocs.sourceLink "tla/ConfigLock.tla"}[tla/ConfigLock.tla] restates `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLock.lean` by hand for TLC.
{LeanPiDocs.sourceLink "scripts/tlc-check.sh"}[scripts/tlc-check.sh] parses every pinned `#model_check` run in `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLock.lean` and `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLockTen.lean` with {LeanPiDocs.sourceLink "SRC/LEAN/PROOF/LeanPiProofs/Audit/ReadModelChecks.lean"}[SRC/LEAN/PROOF/LeanPiProofs/Audit/ReadModelChecks.lean] (31 runs in total).
It then runs TLC with the same constants and compares the verdicts.
For the nine runs with no violation, the script also checks that TLC explores the same number of distinct states.
For failing runs, the property check goes one way, and failing state counts are not compared.
Because Veil stops at its first violating state, a property that only TLC would violate in an unreached state is not detected.
The cross-check requires Java and TLC (D36) and is not part of `scripts/fv-check.sh` (D40).

# What is proved, what is checked, and where proofs stop

A coding agent spends most of its time in `IO`: sockets, child processes, terminal escape sequences, and file descriptors.
LeanPi isolates its critical checks and shared state into pure functions, private-constructor witness types, and two pure state-machine kernels (`Lifecycle.lifecycleStep` and `Lock.lockStep`).
A build-time audit over elaborated Lean terms (`LeanPi.Audit.run`) limits witness and kernel-state construction to listed minters, and `scripts/fv-check.sh` checks 35 reviewed source spans (`CITED_SPANS`) and 25 stage-D checks (`STAGE_D_PINS`, D42) by `cksum`.

Two ledger files at the repository root track this work and appear by code throughout this manual:

- `FV-LEDGER.md` holds 32 rows across stages A through D, one per verified property or candidate race, enforced by `scripts/fv-check.sh`. Prefixes group the rows by area: `L1`-`L9` are run-lifecycle properties, `R1`-`R8` are candidate concurrency races, `T1`-`T4` are transcript pairing and session tree properties, `K1`-`K7` are finite shared file-lock checks, and `K8`-`K11` are lock kernel gates and multi-process lock results. Earlier single-call gates (`Guard`, `Settings`, `PackageSource`, `Auth`) are pinned directly in `SRC/LEAN/PROOF/LeanPiProofs/Code/Verified.lean`.
- `FV-DECISIONS.md` records design decisions (`D1`-`D42` on `main`).

On `main`, the verification work produces two kinds of formal evidence:

1. *Lean theorems proved without a bound on input, trace length, or process count*, under stated hypotheses. Single-process and lifecycle theorems cover tool-call permits (`Guard`), untrusted project isolation (`Settings`), package source parsing (`PackageSource`), byte-exact `auth.json` splices (`Auth`), transcript tool-call pairing (`Transcript`, T1-T2), session tree well-formedness and compaction projection (`Session`, T3-T4), and seven run-lifecycle properties (`Lifecycle`, L1-L5, L7-L8, R7, R8, plus L6 on an alternative variant). Lock theorems cover six lock kernel gates (`LockTheorems`, K8), `settings.json` and `trust.json` lock safety for any finite number of writers (`ConfigLockAll` and `ConfigLockKernel`, K9), `auth.json` lock safety without Pi's refresher for any finite number of processes (`AuthLockAll` and `AuthLockRefines`, K10), and conditional `auth.json` freshness for any mix of roles and stalls (`AuthLockKernel`, K11).
2. *Finite-state model checks* over bounded thread and process schedules in Veil. These check up to 10,461,506 states on RPC lifecycle safety, 60,318 and 87,993 product states on eventual RPC settlement (L9), up to 7,287 states (two attempts) and 28,047 states (ten attempts, `ConfigLockTen`, D41) on `settings.json` and `trust.json` locks (K2-K7), and up to 7,181,163 states on `auth.json` lock stall bounds (K1). The RPC model caught two lifecycle races (R7 and R8), and TLC cross-checks the 31 settings and trust runs (D40).

Formal verification stops at those pure boundaries.
Provider HTTP and SSE clients, C shims (`SRC/LEAN/c/*.c`), the terminal UI and Powerline footer, tool bodies after a `Permit` is granted, RPC's direct user `bash` path, and the OAuth callback server rely on tests and review.
The lock models transcribe Pi 1.5.2 and `proper-lockfile` 4.1.2 from their JavaScript source by hand.
Several failing properties stay pinned on purpose, including L6/R3 (an escaping prompt error leaving queued messages for the next run, matching Pi), K3/K6 (Pi computing its write before locking an absent `settings.json`), and Pi's `auth.json` refresher lock loss in K1 and K11 (where LeanPi's ownership and freshness fail at zero stall next to Pi's refresher, D39).

# How to read this manual

Chapters 2 through 8 pair plain-English specifications with live Lean code extracted from the repository checkout.
SubVerso highlights the code boxes in the book with hover tooltips for tokens that have type, signature, or docstring information.
The three file-lock boxes that quote `AuthLockKernel` and `AuthLockRefines` show the checked source text without hovers: building their hovers needs about 27 GB of memory, more than the machine that publishes the book has.
Every explicit line-range excerpt is verified against the repository file by a 64-bit FNV-1a checksum at build time, so the published build fails when a source edit is not reflected in the excerpt.

If you do not read Lean every day, four conventions cover almost every box in this book:

- `Option α` holds either `none` (absent) or `some x` (present with value `x`).
- `Except ε α` holds either `.error e` (a failure carrying `e`) or `.ok x` (a result `x`).
- `Bool` (`true` or `false`) is a runtime boolean computed by code. `Prop` is a logical statement (`∧` for and, `∨` for or, `¬` for not, `∀` for every, `∃` for some, `→` for implies, `↔` for if and only if) proved at compile time.
- A *definition* box shows a type or function next to its plain-English meaning. A *theorem* box shows a Lean theorem statement or a finite checker result. Lean's kernel checks every theorem proof when its source module is built, and any `Proof` block summarizes the argument.

Chapter 2 shows how pure functions, private-constructor witnesses, state-machine kernels, and the build-time audit attach proofs to the compiled binary.
Chapters 3 and 4 cover single-process invariants: local safety gates first, then transcript tool-call pairing and session tree projection.
Concurrency starts in Chapter 5 with the pure run-lifecycle kernel, followed in Chapter 6 by Veil's RPC thread model and race findings.
Chapter 7 covers shared file locks with Pi (`lockStep`, finite checks K1-K7, unbounded theorems K8-K11, and the TLC cross-check).
Chapter 8 lists the trusted base, unverified code, pinned failures, and commands to reproduce every check.
