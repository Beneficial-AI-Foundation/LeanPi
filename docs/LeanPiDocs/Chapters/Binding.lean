import VersoManual
import VersoBlueprint
import CODE.LeanPi.Guard
import LeanPiDocs.Code
import LeanPiDocs.Diagrams

open Verso.Genre
open Verso.Genre.Manual
open Informal
open LeanPiDocs

#doc (Manual) "How proofs attach to an IO program" =>

Most of LeanPi runs in `IO`: reading terminal bytes, streaming HTTP responses through `libcurl`, spawning `bash` child processes, and writing files in `~/.pi/agent`.
LeanPi isolates security checks and shared state into pure functions, witness types, and state-machine kernels.
Lean's kernel checks theorems on those pure definitions, while a build-time term audit stops `IO` callers from bypassing them; arbitrary `IO` code and C shims stay unverified.

# Three shapes of verified code

1. *Pure decision and transformation functions.*
   Functions such as `PackageSource.parse`, `Transcript.closePending`, `Session.insert`, `Session.projectEntries`, the `Id` specialization of `Guard.firstDenial`, `Guard.checkGate`, and `Settings.projectInputs` have no `IO` effects.
   Production `IO` code calls the exact Lean function that the theorems are proved about.
2. *Private-constructor witness types.*
   Types such as `Guard.Permit`, `Settings.ProjectAccess`, and `Auth.CheckedSplice` mark their constructor `private`.
   Downstream operations require a value of the witness type as an argument, and only the module's authorized gate function constructs one.
3. *Pure state-machine kernels.*
   Shared concurrent state (`Lifecycle.LifecycleState` and `Lock.LockClient`) sits behind a private constructor, stored inside a `Std.Mutex` or `IO.Ref`.
   The `IO` shell sends an event to `lifecycleStep .real` or `lockStep .real`, saves the returned next state, and runs the returned effect.
   Lean theorems and Veil models call those same step functions directly.

:::LeanPiDocs.bindingDiagram
:::

# A real example: `Guard.Permit`

Before looking at the build audit, consider how tool-call authorization works in `SRC/LEAN/CODE/LeanPi/Guard.lean`.
When a language model asks to run a tool such as `bash` or `write`, LeanPi must check five conditions (truncation, abort before guards, known tool name, extension guards, and abort after guards) before running the tool body.

:::LeanPiDocs.pair LeanPi.Guard.Permit -docstrings -comments
`Permit call` is a zero-field structure indexed by a specific `ToolCall`, with a `private` constructor `mk`.
Every built-in tool runner in `SRC/LEAN/CODE/LeanPi/Tools.lean` and every extension tool `invoke` function requires a `Permit call` argument.
Only `Guard.authorizeCall` is allowed to construct one.
Because `Permit` has zero fields, it adds no runtime overhead.
Lean's type checker requires a `Permit call`, and the build-time audit restricts its construction to `authorizeCall`.
:::

Chapter 3 shows `checkGate`, `firstDenial`, and `authorizeCall` in full.
The same pattern guards untrusted repository settings (`Settings.ProjectAccess`), byte-exact `auth.json` edits (`Auth.CheckedSplice`), and the two concurrent kernel states (`LifecycleState` and `LockClient`).

# The build-time audit and source checks

Marking a constructor `private` stops other modules from writing `Permit.mk` in source text, yet Lean still allows indirect ways to build a value of a type without naming its constructor: `unsafe` code (such as `unsafeCast`), `@[implemented_by]` substitutions, custom axioms (including `sorryAx`), foreign `@[extern]` functions, or compiler-generated wrappers.

To close those paths, `(cd SRC/LEAN && lake build LeanPiVerification)` elaborates `SRC/LEAN/PROOF/LeanPiProofs/Audit/ConstructorAudit.lean`, which imports `CODE.LeanPi` and thereby sees every implementation module and runs the metaprogram `LeanPi.Audit.run` over the elaborated environment (`Main` never imports `SRC/LEAN/PROOF/LeanPiProofs/Audit/ConstructorAudit.lean`, so the `Lean` elaborator stays out of the compiled `leanpi` binary).
The audit guarantees four things across all six audited types (`Guard.Permit`, `Settings.ProjectAccess`, `Auth.CheckedSplice`, `Lifecycle.LifecycleState`, `Lock.LockClient`, and `AuditCanary`):

- *Constructor control.* Only the listed minter functions, the pinned compiler-generated declarations, and (for kernel states, D16) the defining kernel module plus theorems and matchers in its proof module may refer to the private constructor or its constructor-like wrappers.
- *Foreign signature pinning.* Every `@[extern]` declaration must be `opaque`, cannot mention a witness type in its unfolded type or reachable inductive fields, and must match one of the 33 reviewed signatures in `Audit.foreign`.
- *No escape hatches.* No scanned declaration may use `isUnsafe`, `@[implemented_by]`, initializers, or any axiom outside Lean's three standard axioms (`propext`, `Classical.choice`, and `Quot.sound`).
- *Self-test.* The audit is itself tested by a dummy witness type, `AuditCanary`, which only `AuditCanary.mint` may construct, so a forged one must fail the build.

Two further build checks back up the term audit:

- *Axiom and forgery pins (`SRC/LEAN/PROOF/LeanPiProofs/Code/Verified.lean`).*
  The default `LeanPiVerification` target imports `PROOF.LeanPiProofs.Code.Verified` and checks `#guard_msgs in #print axioms` on the listed production theorems and checkers (confirming each uses only its exact subset of `[propext, Classical.choice, Quot.sound]`).
  It also runs negative elaboration tests confirming that anonymous constructors (`⟨...⟩`), `Nonempty` synthesis, and record-update syntax (`{ s with ... }`) fail outside the defining modules.
- *Source and span checks (`scripts/fv-check.sh`).*
  This script checks for forbidden words (`sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `csimp`), restricts `@[extern]` to 10 listed files, enforces call-site allow-lists (including `.real` kernel calls), verifies `veil.smt.trust false` and rejects weakening options (`veil.synthesizer.trust`, `veil.violationIsError`, D37) in `SRC/LEAN/SPEC/LeanPiSpec/` and `SRC/LEAN/PROOF/LeanPiProofs/Models/`, checks all 32 `FV-LEDGER.md` rows (stages A through D) and their mutation controls, pins stage D's 25 tagged checks by checksum (`STAGE_D_PINS`, D42), and compares 35 reviewed `IO` glue spans (`CITED_SPANS`) against pinned `cksum` values.
  When a cited span changes, `fv-check.sh` fails until the span is reviewed and re-pinned; that flags edits, and does not prove that the `IO` code matches a hand-written model.
