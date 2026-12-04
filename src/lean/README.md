# Lean source layout

- `Code/` contains the executable and its Lean modules. The lock and run lifecycle kernels
  and the private constructors for checked values stay with the code that uses them. Some
  results also stay beside private definitions where the proof needs access to them.
- `Specs/` contains the transition systems, their properties and the bounded runs that
  check specific schedules. The Veil files keep their generated state, properties, and
  checker commands together so the commands run in the same model context.
- `Proofs/Code/` contains the proofs and replay checks for the executable's Lean code.
  `Proofs/Models/` contains the refinement arguments and replays that tie the abstract
  file-lock models to the production kernel. `Proofs/Audit/` contains the Lean parsers
  that the shell audits invoke.
- `Tests/` contains the Lean entry points built by `tests/run.sh`. The C sources are in
  `src/c/`. The manual and slides remain in their separate Lake package under `docs/`,
  and the independent TLC model and its driver retain the `tla/` and `scripts/` paths.

The `Main` module imports `Proofs.Code.Verified` so an executable build still checks the
axiom pins and constructor forgery cases. The `LeanPi` root module imports the code and
its proofs for the full constructor audit. Run `lake build LeanPi` or
`sh scripts/fv-check.sh` to run that audit. Veil is only needed for the model checks and
proofs, which build with `lake build LeanPiSpec` and `lake build LeanPiSpecSlow`.

## Reading the specifications

- **Local gates.** Theorems in `Code/LeanPi/Guard.lean`, `Settings.lean`, `PackageSource.lean`,
  and `Auth.lean` cover the tool permission check, the project trust check, the package-source
  parser, and preservation of other providers' data when updating the credentials file.
- **Prompts and session history.** `Proofs/Code/LifecycleTheorems.lean` describes which prompt
  and compaction operations the kernel admits, where queued messages go, and in what order
  a prompt starts and settles. `Specs/SecondarySpecs/Models/Lifecycle.lean` checks additional schedules in
  a finite model of the RPC threads. `Proofs/Code/TranscriptTheorems.lean` and
  `Code/LeanPi/Session.lean` cover tool-result pairing and which entries a session supplies
  as conversation history.
- **File locks.** `Proofs/Code/LockTheorems.lean` spells out what each lock client must check
  before acting. `ConfigLock*.lean` and `AuthLock*.lean` in `Specs/SecondarySpecs/Models/`
  describe interacting clients. Their results distinguish finite checked schedules from proofs for any number
  of processes, with separate bounds for delays and explicit assumptions about Pi.

[The verification ledger](../../FV-LEDGER.md) records each property's result, the evidence
behind it, and the assumptions that connect it to the executable.

## Primary and secondary specifications

`Specs/SpecsForHumans/` contains the properties exposed for review. Each `PRIMARY SPEC`
comment describes either a Lean proposition with an existing proof or a model predicate
with pinned finite runs. The modules under `Proofs/Claims/` check that the propositions have the
same types as their existing proofs. For a finite check, the primary declaration aliases
its original Veil predicate and the ledger records which concrete instances were run.

`Specs/SecondarySpecs/` contains the reusable state, step, and history definitions. The Veil
models still keep their generated state, properties, and checker commands in the same model
context. Refinement proofs and concrete replays remain under `Proofs/Models/`. The source
audit imports the runtime predicates directly so it continues to inspect every dependency
of the implementation proofs.

[Specification dependencies](Specs/DEPENDENCIES.md) shows which auxiliary declarations enter
each primary statement or proof. The project generates it from Lean's elaborated constant
references and the evidence names in `Specs/claim-evidence.tsv`.

Security covers tool permissions, project trust, and package source checks. Stability covers
prompt admission, stopping, settlement, and queue accounting. Correctness covers conversation
history, tool results, credentials, and file-lock outcomes under their stated assumptions.
The catalog has no verified privacy specification.
