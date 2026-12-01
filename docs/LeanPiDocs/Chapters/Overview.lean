import VersoManual
import VersoBlueprint
import LeanPiDocs.Code
import LeanPiDocs.Diagrams

open Verso.Genre
open Verso.Genre.Manual
open LeanPiDocs

#doc (Manual) "What LeanPi is, and why Lean" =>

A language model takes a list of messages and tool definitions and returns one assistant reply.
It cannot read a file, run a shell command, save a conversation, or refresh an OAuth token on its own.
A coding-agent harness is the local program that runs that loop around the model.
It builds the system prompt, streams the model's reply over HTTP, runs the requested tools, appends each message and tool result to a session file, and sends the updated history back until the model stops calling tools.

LeanPi is a Lean 4.35.0 port of the Pi coding agent, version 1.5.2.
It provides four built-in tools (`read`, `write`, `edit`, and `bash`) and connects to OpenAI Codex over OAuth PKCE, Anthropic, and OpenAI-compatible chat APIs via `libcurl` and server-sent events.
You can run it as a full-screen terminal UI, as a print or JSON command (`-p` / `text` / `json`), or as a JSON-over-stdio RPC server (`rpc`), alongside separate `--login`, `--logout`, `--update`, and package commands.
The documented binary build targets Apple Silicon macOS with Homebrew `libyaml` and the macOS 26 SDK; Linux aarch64 is recorded for Lean compilation, Veil spec builds, and TLC cross-checks.

LeanPi reads and writes Pi's agent directory, `~/.pi/agent` (or `PI_CODING_AGENT_DIR` when set).
Both programs share `auth.json` credentials, `settings.json` preferences, `trust.json` repository decisions, managed packages, and `.jsonl` session trees on disk.
A session started in Pi appears in LeanPi's `/resume` menu, and both programs can run at the same time against the same files.

:::LeanPiDocs.turnLoopDiagram
:::

# Why Lean, and why Veil

The repository does not state why Lean 4 was first chosen to port Pi; its initial design notes specified plain Lean 4.35 with no Mathlib and no proofs.
Once the harness is written in Lean, the programming language and the proof checker are the same system.
When an engineer verifies a C, Rust, or TypeScript program in a separate specification language, human review must check that the specification matches the code.
In LeanPi, a pure decision function compiled into the `leanpi` binary is the same definition that Lean's kernel proves theorems about at build time.

The repository also does not state why Veil (`verse-lab/veil`) was chosen over other model checkers or transition-system tools.
Veil is a Lean 4 framework for writing transition systems, running explicit-state and temporal model checks, and checking inductive invariants with an SMT solver.
In LeanPi, Veil enters in two distinct ways:

- *Finite-state exploration of concurrent glue.* `LeanPiSpec/Lifecycle.lean` models the RPC reader, worker, compaction, and bash threads around `LeanPi.Lifecycle.lifecycleStep`, and `LeanPiSpec/ConfigLock.lean`, `ConfigLockTen.lean`, `AuthLock.lean`, and `LeanPiSpecSlow/AuthLockThreshold.lean` model fixed mixes of LeanPi processes calling `LeanPi.Lock.lockStep` through shared wrappers alongside hand-transcribed Pi processes.
  Veil's `#model_check interpreted` searches bounded schedules for safety violations, and `#temporal_check` checks eventual prompt settlement under weak fairness.
- *Unbounded-process inductive invariants.* `LeanPiSpec/ConfigLockAll.lean` and `LeanPiSpec/AuthLockAll.lean` state lock protocols over an arbitrary inhabited process type.
  Veil sends verification conditions to `cvc5` with `veil.smt.trust false`, so every solver answer is reconstructed and checked by Lean's own kernel, alongside nine hand-written `prove_veil_invariant_goal` proofs.
  Separate Lean refinement proofs then transfer those invariants to concrete systems whose LeanPi processes step `Lock.lockStep .real`.

# Does TLA+ enter the picture?

No TLA+ model was ported into Lean or Veil.
The repository contains one standalone TLA+ specification, `tla/ConfigLock.tla`, written by hand from the finite `LeanPiSpec/ConfigLock.lean` model and checked outside Lean with TLC (`scripts/tlc-check.sh`).
TLC runs an independent search with its own state representation and hashing.
It re-runs all 31 finite `settings.json` and `trust.json` checks (30 in `ConfigLock` and 1 in `ConfigLockTen`), matching every passing distinct-state count (`122`, `7,287`, and `28,047`) and confirming every Veil-named violation.
No TLC model exists for the RPC lifecycle, `auth.json`, or the unbounded-process lock proofs.

# What is proved, what is checked, and where proofs stop

A coding agent spends most of its execution in `IO`: sockets, child processes, terminal escape sequences, and file descriptors.
LeanPi keeps its formal work on three verified shapes: pure functions, private-constructor witness types, and two pure state-machine kernels (`Lifecycle.lifecycleStep` and `Lock.lockStep`).
A build-time audit over elaborated Lean terms (`LeanPi.Audit.run`) restricts witness construction to listed minters and kernel-state construction to the defining kernel modules, and `scripts/fv-check.sh` pins 35 reviewed source spans by `cksum`.

The verification work produces two kinds of formal evidence:

1. *Lean theorems proved without a bound on input or trace length*, under stated hypotheses.
   These cover tool-call permits (`Guard`), untrusted project isolation (`Settings`), package source parsing (`PackageSource`), byte-exact `auth.json` splices (`Auth`), transcript tool-call pairing (`Transcript`), session tree well-formedness and compaction projection (`Session`), seven run-lifecycle properties (`Lifecycle`), six local lock-client gates (`Lock`), and conditional or hypothesis-bounded `N`-process lock safety (`ConfigLockKernel`, `AuthLockRefines`, `AuthLockKernel`).
2. *Finite-state model checks* over bounded thread and process schedules in Veil, cross-checked by TLC for the finite settings and trust runs.
   These checked up to 10,461,506 states on RPC lifecycle safety, 60,318 and 87,993 product states on eventual RPC settlement, and up to 7,181,163 states on finite `auth.json` stall bounds.
   The RPC model caught two lifecycle races (`R7` and `R8`).

Formal verification stops at those pure boundaries.
Provider HTTP and SSE clients, C shims (`c/*.c`), the terminal UI and Powerline footer, tool bodies after a `Permit` is granted, RPC's direct user `bash` path, and the OAuth callback server are covered by tests, not proofs.
The lock models transcribe Pi 1.5.2 and `proper-lockfile` 4.1.2 from their JavaScript source by hand.
Several failing properties stay pinned on purpose, including `L6` (an escaping prompt error leaving queued messages for the next run, matching Pi), `K3`/`K6` (Pi computing its write before locking an absent `settings.json`), and `K11` (`auth.json` lock loss at zero stall next to Pi's OAuth refresher).

# How to read this manual

Each chapter pairs plain-English specifications with the exact Lean declarations pulled from the repository at commit `b0579f758e121cb7902bb003b3a5c172a2d653f1`.
Boxes for `LeanPi.*` modules extract live syntax-highlighted code with type hovers directly from the compiled Lean modules.
Boxes for Veil specs, private helpers, `#guard` pins, `tla/ConfigLock.tla`, and `scripts/tlc-check.sh` slice the exact repository lines checked by a 64-bit FNV-1a hash at elaboration and revalidated against the repository file on every `vbp build`, so an unreflected edit to any sliced range fails the build.

Chapter 2 explains how pure functions, private-constructor witnesses, kernels, and the elaborated-term audit attach proofs to the compiled binary.
Chapters 3 and 4 cover single-process invariants: local safety gates first, then transcript tool-call pairing and session tree projection.
Concurrency starts in Chapter 5 with the pure run-lifecycle kernel, followed in Chapter 6 by Veil's RPC thread model and race findings.
Chapter 7 covers shared file locks with Pi, the standalone TLA+/TLC cross-check, and the `N`-process refinement proofs (including open modelling issues flagged in review).
Chapter 8 lists the trusted base, unverified code, pinned failures, and commands to reproduce every check.
