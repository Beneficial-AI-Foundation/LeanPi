import VersoManual
import VersoBlueprint
import LeanPi.AuditCanary
import LeanPiDocs.Code
import LeanPiDocs.Diagrams

open Verso.Genre
open Verso.Genre.Manual
open Informal
open LeanPiDocs

#doc (Manual) "How proofs attach to an IO program" =>

Most of LeanPi runs in `IO`: reading terminal bytes, streaming HTTP responses through `libcurl`, spawning `bash` child processes, and writing files in `~/.pi/agent`.
Formal verification in LeanPi does not prove properties of arbitrary `IO` code or C shims.
Instead, the codebase isolates critical checks and shared state into three shapes that Lean's kernel can reason about, and uses a build-time audit over elaborated terms to stop `IO` callers from bypassing them.

# Three shapes of verified code

1. *Pure decision and transformation functions.*
   Functions such as `PackageSource.parse`, `Transcript.closePending`, `Session.insert`, `Session.projectEntries`, `Guard.firstDenial`, `Guard.checkGate`, and `Settings.projectInputs` have no `IO` effects.
   Production `IO` code calls the exact Lean function that the theorems are proved about.
2. *Private-constructor witness types.*
   Types such as `Guard.Permit`, `Settings.ProjectAccess`, and `Auth.CheckedSplice` mark their constructor `private`.
   Downstream operations require a value of the witness type as an argument, and only the module's authorized gate function constructs one.
3. *Pure state-machine kernels.*
   Shared concurrent state (`Lifecycle.LifecycleState` and `Lock.LockClient`) also sits behind a private constructor, stored inside a `Std.Mutex` or `IO.Ref`.
   The `IO` shell sends an event to `lifecycleStep .real` or `lockStep .real`, saves the returned next state, and performs the returned effect.
   Lean theorems and finite Veil models call the same step function, while the unbounded-process lock models prove simulation from a concrete Lean system that steps `lockStep .real`.

:::LeanPiDocs.bindingDiagram
:::

# Why a private constructor is not enough

Marking a structure constructor `private` stops other modules from writing the constructor name in source text, yet Lean still offers indirect ways to build a value without naming `mk`:

- the `constructor` tactic or anonymous constructor syntax inside the defining module;
- compiler-generated wrappers such as `mk._flat_ctor`;
- an `opaque` declaration or `@[extern]` foreign function whose type returns or embeds the witness, or returns an unconstrained type parameter such as `IO α`;
- `unsafe` definitions (for example `unsafeCast`), `@[implemented_by]` substitutions, initializers, or `sorryAx` and custom axioms.

Because syntax checks alone miss those paths, `LeanPi.lean` runs a metaprogram over the elaborated Lean environment at build time.
`Main` never imports `LeanPi.lean`, so the `Lean` elaborator stays out of the compiled `leanpi` binary.
Instead, `lake build LeanPi` imports `Main` alongside every `LeanPi.*` module and executes `#eval LeanPi.Audit.run`.

# The permanent audit canary

To keep the constructor audit under continuous test even if individual feature witnesses change, `LeanPi/AuditCanary.lean` defines a zero-field witness type whose sole purpose is to give the audit a fixed target.

::::definition "audit_canary" (lean := "LeanPi.AuditCanary")
:::LeanPiDocs.pair LeanPi.AuditCanary -docstrings -comments
`AuditCanary` is a zero-field structure with a private constructor `mk`.
No runtime code needs a value of `AuditCanary`; it exists so that `LeanPi.Audit.run` always monitors at least one private constructor.
:::
::::

::::definition "audit_canary_mint" (lean := "LeanPi.AuditCanary.mint") (uses := "audit_canary")
:::LeanPiDocs.pair LeanPi.AuditCanary.mint -docstrings -comments
`AuditCanary.mint` is the single constant allowed to construct an `AuditCanary`.
Its `#print axioms` pin in `LeanPi/Verified.lean` is empty (`[]`), and `LeanPi/Verified.lean` checks with `#guard_msgs` that `⟨⟩` fails outside `LeanPi/AuditCanary.lean`.
:::
::::

# The elaborated-term constructor audit

`LeanPi.Audit.Witness` records what each audited type allows, and `LeanPi.Audit.witnesses` lists all six witness and kernel-state types in the codebase.

::::definition "audit_witness"
:::LeanPiDocs.sourcePair "LeanPi.Audit.Witness" (path := "LeanPi.lean") (startLine := 124) (endLine := 129) (hash := "925ffdd56327c6ce")
A `Witness` entry names the inductive type (`type`), the exact list of constants allowed to mint values (`minters`), and the compiler-generated constants permitted to mention its constructor (`generated`).
For a kernel state, `kernel` names the module whose constants may refer to the constructor, and `proofs` names the theorem module whose theorems and matchers may destructure it.
:::
::::

::::definition "audit_witnesses" (uses := "audit_witness, audit_canary, audit_canary_mint")
:::LeanPiDocs.sourcePair "LeanPi.Audit.witnesses" (path := "LeanPi.lean") (startLine := 132) (endLine := 175) (hash := "5dc15f26b1a3683d")
`witnesses` enumerates all six audited types in LeanPi: `AuditCanary`, `Guard.Permit`, `Settings.ProjectAccess`, `Auth.CheckedSplice`, `Lifecycle.LifecycleState`, and `Lock.LockClient`.
The four witness entries pin their authorized minters and compiler-generated helper names verbatim.
The two kernel-state entries list their minters, leave `generated` empty, and exempt their kernel modules and proof theorems or matchers.
:::
::::

::::definition "audit_run" (uses := "audit_witnesses")
:::LeanPiDocs.sourcePair "LeanPi.Audit.run" (path := "LeanPi.lean") (startLine := 305) (endLine := 363) (hash := "c832fbd7be6cf7fc")
`Audit.run` inspects every constant in the elaborated environment defined outside `Init`, `Std`, `Lean`, and `Lake` (private constants and `opaque` bodies included) and requires `Main` to be imported.
For every entry in `witnesses`, it computes the transitive closure of constructor-like constants (the constructor and any non-minter constant that returns the witness and refers to a constructor-like constant) and requires the referring constants outside `inKernel` to match the entries of `minters ++ generated` outside `inKernel`.
It rejects any scanned axiom or `opaque` whose unfolded type (and, for `@[extern]` declarations, reachable inductive fields) mentions a witness.
It requires every `@[extern]` declaration to be `opaque` and match the 33 pinned unfolded signatures in `Audit.foreign`.
It also rejects `@[implemented_by]`, initializers, `isUnsafe`, and any scanned constant that references an axiom outside `propext`, `Classical.choice`, and `Quot.sound`.
:::
::::

# Axiom pins and source-level checks

Two further build checks close the gap between the term audit and the files on disk:

- *Binary axiom and forgery pins (`LeanPi/Verified.lean`).*
  `Main.lean` imports `LeanPi.Verified`, so every `lake build` of the `leanpi` executable checks `#guard_msgs in #print axioms` on the listed production results (restricting each to its exact subset of `[propext, Classical.choice, Quot.sound]`).
  It also runs negative elaboration tests confirming that anonymous constructors fail outside the defining module for all six audited types, `Nonempty` fails for `Guard.Permit`, `Settings.ProjectAccess`, and `Auth.CheckedSplice`, and record-update syntax fails for `LifecycleState` and `LockClient`.
- *Source and span checks (`scripts/fv-check.sh`).*
  The verification gate checks for forbidden words (`sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, `csimp`), restricts `@[extern]` to 10 listed files, enforces call-site allow-lists (for example `authorizeCall`, `projectInputs`, `closePending`, `lifecycleStep`, `lockStep`) and `.real` kernel calls, forbids `sorry`, `admit`, `maxDepth`, and `trusted` in `LeanPiSpec*/`, checks `veil.smt.trust false`, verifies ledger tags and mutation controls, and compares 35 reviewed source spans (`CITED_SPANS`) against pinned `cksum` values.
  When a cited span changes, `fv-check.sh` fails until the span is re-pinned after review.
  That check flags edits to those spans, and does not prove that the code matches the hand-written model.
