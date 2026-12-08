# Lean source layout

Run Lake from `SRC/LEAN`. Lean module names follow their paths from this directory.
The layout does not change declaration namespaces.

| Path | Contents |
| --- | --- |
| `CODE/LeanPi/` | The CLI and its implementation, including the lock and run-lifecycle kernels. |
| `SPEC/LeanPiSpec/` | Statements, supporting definitions, and Veil models. |
| `PROOF/LeanPiProofs/` | Code proofs, model refinements, spec proofs, and audits. |
| `Tests/`, `testdata/` | Named test executables and their fixtures. |
| `c/` | The C sources Lake links into the executable. |

`CODE/App.lean` is the executable root. It imports `CODE.LeanPi.Main`, which defines
`main`. Build the CLI and its verification target with `lake build`. The latter runs
the constructor audit and checks the pinned axiom dependencies and forgery examples.
It also checks that the entry file imports only the audited `main` module.
The CLI imports the code layer. Its executable target requires the axiom and forgery
checks before linking.

Implementation proofs stay beside their code when they need private declarations or
the implementation depends on them. Veil files keep the generated state, properties, and
checker commands together so the checks run in the same model context.

## Reading the specifications

- `SPECS_FOR_HUMANS/` groups the primary specs by security, privacy, stability, and
  correctness. Each category README also records the scope of any finite model checks.
- `Definitions/` contains the predicates and models used in statements.
- `SECONDARY_SPECS/` contains supporting specifications and the slow authentication checks.
- `PROOF/LeanPiProofs/Claims/` names the theorem for each catalog spec. `Code/` and
  `Models/` within the proof layer contain the original proofs.

The [verification ledger](../../FV-LEDGER.md) records each property's evidence and
assumptions. The [dependency graph](SPEC/DEPENDENCIES.md) shows which proofs use other
catalog proofs. The [evidence table](SPEC/LeanPiSpec/EVIDENCE.md) also links to the finite
checker runs and the supporting definitions.

After building `LeanPiSpec`, regenerate the graph with
`lake env lean --run ../TOOLS/SpecGraph.lean` and the evidence table with
`lake run spec-dependencies`. From the checkout root, regenerate the catalog with
`python3 SRC/TOOLS/export-specs.py`.
