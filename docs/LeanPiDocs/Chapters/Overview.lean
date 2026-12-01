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
Veil (`verse-lab/veil`) is a Lean 4 framework for writing concurrent protocols as transition systems in the style of TLA+ and checking them inside Lean (a standalone TLA+ cross-check of the lock models with TLC is in review in [PR #26](https://github.com/Beneficial-AI-Foundation/LeanPi/pull/26)).
Veil checks finite instances by explicit-state model checking and temporal liveness search, and it checks invariants over all instances by sending verification conditions to an SMT solver (`cvc5`) and replaying each solver answer as a Lean proof.
Because Veil runs in Lean, a Veil model calls LeanPi's production step functions (`lifecycleStep` and `lockStep`) directly (D1), rather than a hand copy in another language.

In LeanPi on `main`, Veil checks two concurrent areas plus a setup test:

- *RPC run-lifecycle threads.* `LeanPiSpec/Lifecycle.lean` models the RPC reader, prompt worker, manual compaction, and bash tasks around `LeanPi.Lifecycle.lifecycleStep`. Veil's `#model_check interpreted` searches bounded schedules for safety violations, and `#temporal_check` checks eventual prompt settlement under weak fairness.
- *Shared file locks with Pi.* `LeanPiSpec/ConfigLock.lean`, `LeanPiSpec/AuthLock.lean`, and `LeanPiSpecSlow/AuthLockThreshold.lean` step LeanPi's process through `LeanPi.Lock.lockStep` alongside hand-transcribed Pi 1.5.2 processes.
- *Setup check.* `LeanPiSpec/Smoke.lean` checks a small two-action mutex with both `#model_check interpreted` and `#check_invariants` (`veil.smt.trust false`, D15). Proofs for any number of lock processes are in review in PRs #24 through #26 and are not part of this book.

# What is proved, what is checked, and where proofs stop

A coding agent spends most of its time in `IO`: sockets, child processes, terminal escape sequences, and file descriptors.
LeanPi isolates its critical checks and shared state into pure functions, private-constructor witness types, and two pure state-machine kernels (`Lifecycle.lifecycleStep` and `Lock.lockStep`).
A build-time audit over elaborated Lean terms (`LeanPi.Audit.run`) limits witness and kernel-state construction to listed minters, and `scripts/fv-check.sh` checks 35 reviewed source spans by `cksum`.

Two ledger files at the repository root track this work and appear by code throughout this manual:

- `FV-LEDGER.md` holds one row per verified property or candidate race, enforced by `scripts/fv-check.sh`. Prefixes group the rows by area: `L1`-`L9` are run-lifecycle properties, `R1`-`R8` are candidate concurrency races, `T1`-`T4` are transcript pairing and session tree properties, and `K1`-`K7` are shared file-lock checks. Earlier single-call gates (`Guard`, `Settings`, `PackageSource`, `Auth`) are pinned directly in `LeanPi/Verified.lean`.
- `FV-DECISIONS.md` records design decisions (`D1`-`D29` on `main`), stating for each question the default chosen, the evidence from LeanPi and Pi 1.5.2, and the change that flips it.

On `main`, the verification work produces two kinds of formal evidence:

1. *Lean theorems proved without a bound on input or trace length*, under stated hypotheses. These cover tool-call permits (`Guard`), untrusted project isolation (`Settings`), package source parsing (`PackageSource`), byte-exact `auth.json` splices (`Auth`), transcript tool-call pairing (`Transcript`, T1-T2), session tree well-formedness and compaction projection (`Session`, T3-T4), and seven run-lifecycle properties (`Lifecycle`, L1-L5, L7-L8, R7, R8, plus L6 on an alternative variant).
2. *Finite-state model checks* over bounded thread and process schedules in Veil. These check up to 10,461,506 states on RPC lifecycle safety, 60,318 and 87,993 product states on eventual RPC settlement (L9), up to 7,287 states on `settings.json` and `trust.json` locks (K2-K7), and up to 7,181,163 states on `auth.json` lock stall bounds (K1). The RPC model caught two lifecycle races (R7 and R8).

Formal verification stops at those pure boundaries.
Provider HTTP and SSE clients, C shims (`c/*.c`), the terminal UI and Powerline footer, tool bodies after a `Permit` is granted, RPC's direct user `bash` path, and the OAuth callback server rely on tests and review.
The lock models transcribe Pi 1.5.2 and `proper-lockfile` 4.1.2 from their JavaScript source by hand.
Several failing properties stay pinned on purpose, including L6/R3 (an escaping prompt error leaving queued messages for the next run, matching Pi), K3/K6 (Pi computing its write before locking an absent `settings.json`), and Pi's `auth.json` refresher lock loss in K1.

# How to read this manual

Each chapter pairs plain-English specifications with live Lean code extracted from commit `55d63c96e4e0ab67b0a783becbc02b803719c0f4`.
Every code box in the book is syntax-highlighted by SubVerso with live hover tooltips: move your pointer over any identifier, operator, or Veil keyword to see its type, signature, or docstring.
Every slice is also verified against the repository file by a 64-bit FNV-1a checksum at build time, so an unreflected source edit fails the build.

If you do not read Lean every day, four conventions cover almost every box in this book:

- `Option α` holds either `none` (absent) or `some x` (present with value `x`).
- `Except ε α` holds either `.error e` (a failure carrying `e`) or `.ok x` (a result `x`).
- `Bool` (`true` or `false`) is a runtime boolean computed by code. `Prop` is a logical statement (`∧` for and, `∨` for or, `¬` for not, `∀` for every, `∃` for some, `→` for implies, `↔` for if and only if) proved at compile time.
- A *definition* box shows a type or function alongside its English meaning. A *theorem* box shows the statement (`signature`) on the right; Lean's kernel checks its proof at build time, and any `Proof` block below summarizes the argument.

Chapter 2 shows how pure functions, private-constructor witnesses, state-machine kernels, and the build-time audit attach proofs to the compiled binary.
Chapters 3 and 4 cover single-process invariants: local safety gates first, then transcript tool-call pairing and session tree projection.
Concurrency starts in Chapter 5 with the pure run-lifecycle kernel, followed in Chapter 6 by Veil's RPC thread model and race findings.
Chapter 7 covers shared file locks with Pi (`lockStep` and finite checks K1-K7).
Chapter 8 lists the trusted base, unverified code, pinned failures, and commands to reproduce every check.
