# Lean source layout

- `Code/` contains the executable and its Lean modules. The lock kernel, the run-lifecycle
  kernel, and the private constructors for checked values sit beside the code that uses them.
  Some theorems also sit beside private definitions so their proofs can access those
  definitions.
- `Specs/` contains the human-facing specifications, reusable specification definitions,
  transition systems, and bounded model checks. Each Veil file (Veil is the Lean model-checking
  and transition-system framework used here) keeps its generated state, properties, and checker
  commands in one module so the commands run in the same model context.
- `Proofs/Code/` contains the proofs and concrete trace checks for LeanPi's executable Lean
  code. `Proofs/Models/` contains schedule replays and proofs that, under the stated
  assumptions, reachable states of the models that call LeanPi's production lock kernel map to
  reachable states of the abstract lock models. `Proofs/Claims/` checks that
  each proved primary specification matches the type of its proof. `Proofs/Audit/` contains the
  Lean helper scripts for the shell audits and the script that generates
  `Specs/DEPENDENCIES.md`.
- `Tests/` contains the Lean test entry points built by `tests/run.sh`. The C sources are in
  `src/c/`. The manual and slides are in a separate Lake package under `docs/`, and the
  independent TLC (TLA+ model checker) model and its driver use the `tla/` and `scripts/`
  paths.

The `Main` module imports `Proofs.Code.Verified`, so building the executable checks the listed
axiom dependencies and specific attempts to construct protected values from another module.
Building the `LeanPi` root module runs the constructor audit over the imported project
declarations. For
that audit, run `lake build LeanPi` or `sh scripts/fv-check.sh`. Veil is needed only for the
model checks and model proofs. Build them with `lake build LeanPiSpec` and
`lake build LeanPiSpecSlow`.

## Reading the specifications

- For local gates, theorems in `Code/LeanPi/Guard.lean`, `Settings.lean`, `PackageSource.lean`,
  and `Auth.lean` cover the pure tool-permission decision check, the project-trust checks, the
  package-source parser, and the key check used to keep other providers' entries unchanged
  during a credentials update.
- For prompt runs and session history, `Proofs/Code/LifecycleTheorems.lean` proves which prompt
  and compaction operations the run kernel admits, how the kernel tracks queued messages, and
  in what order a prompt starts and settles. `Specs/SecondarySpecs/Models/Lifecycle.lean`
  checks more schedules in a finite model of the RPC threads.
  `Proofs/Code/TranscriptTheorems.lean` and `Code/LeanPi/Session.lean` cover tool-result
  pairing and which entries a session supplies as conversation history.
- For file locks, `Proofs/Code/LockTheorems.lean` proves what the lock client checks before
  issuing action, commit, release, or stale-removal instructions. `ConfigLock*.lean` and
  `AuthLock*.lean` in `Specs/SecondarySpecs/Models/` model interacting Pi and LeanPi clients.
  Their results separate finite checked schedules from proofs for any finite number of
  processes, with explicit stall limits and explicit assumptions about Pi.

[The verification ledger](../../FV-LEDGER.md) records the result of each property, the
evidence behind it, and the assumptions that link it to the executable.

## Primary and secondary specifications

`Specs/SpecsForHumans/` holds the properties exposed for human review. Each `PRIMARY SPEC`
comment describes either a Lean theorem statement with a proof or a model property checked on
pinned finite runs. The modules under `Proofs/Claims/` verify that each proved primary
statement has the exact same type as its proof. For a finite check, the primary declaration
aliases its Veil property, and the verification ledger records which concrete instances ran.

`Specs/SecondarySpecs/` holds the reusable state, step, and history definitions, the supporting
session specification, and the Veil models with their bounded runs. Each Veil model keeps its
generated state, properties, and checker commands in the same module. Refinement proofs and
concrete replays live under `Proofs/Models/`. The constructor audit in the `LeanPi` root module
imports the runtime predicates directly so it inspects every dependency of the implementation
proofs.

[Specification dependencies](Specs/DEPENDENCIES.md) lists which supporting declarations enter
each primary statement or proof. `Proofs/Audit/SpecDependencies.lean` generates that table from
the compiled references Lean records for each declaration and the evidence list in
`Specs/claim-evidence.tsv`.

Security covers tool permissions, project trust, and package source checks. Stability covers
prompt admission, stopping, settlement, and queue accounting. Correctness covers conversation
history, tool results, credentials, and file-lock outcomes under their stated assumptions.
The catalog has no verified privacy specification.
