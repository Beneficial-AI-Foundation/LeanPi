# LeanPi repository conventions

- Build the app from `SRC/LEAN`. A module `A.B` lives at `SRC/LEAN/A/B.lean`.
  Use Lake's defaults for `srcDir`, `buildDir` and `leanLibDir`. CODE imports neither
  SPEC nor PROOF. SPEC imports CODE and supporting SPEC definitions. Keep executable
  implementation and proofs it needs in CODE.
- Keep the executable root a one-line import outside all libraries. The default
  targets must import together and expose one `main`. Build tests, model checks and
  extra programs through their named targets.
- State every catalog guarantee as a `def … : Prop` in the `Specs` namespace, with a
  `PRIMARY SPEC` or `SECONDARY SPEC` docstring. Add one same-basename theorem in
  `LeanPiProofs` whose type is the spec. Preserve the original theorem when wrapping
  it. State the hypotheses in the English description.
- Put statements used only as proof dependencies in
  `SPEC/LeanPiSpec/SECONDARY_SPECS/`, and shared definitions in
  `SPEC/LeanPiSpec/Definitions/`. A root of the proof graph is primary. A used
  spec can be primary when its category README explains the promotion. Start the
  bullet with the full Lean spec name in backticks, then give the reason. Keep
  primary specs in `SPEC/LeanPiSpec/SPECS_FOR_HUMANS/`. List the categories in
  the order Security, Privacy, Stability, Correctness.
- Give each category a README with its guarantees, open obligations and assumptions.
  Keep finite model checks and test-only claims in those notes, with their bounds.
- When a spec or proof changes, build `LeanPiSpec` and regenerate
  the graph with `lake env lean --run ../TOOLS/SpecGraph.lean` from `SRC/LEAN`.
  Regenerate the root CSV with `python3 SRC/TOOLS/export-specs.py` from the checkout
  root. Use columns `Folder`, `Topic`, `Specification description`, and `Lean name`
  in that order. Each primary row uses the first docstring paragraph and the full proof name.
- Preserve the theorem statements, proof and model checks, and source bindings in
  `FV-LEDGER.md`. Use `scripts/fv-check.sh` for the FV audit. Keep proofs free of
  `sorry` and `admit`. Use only Lean's standard axioms `propext`, `Classical.choice`
  and `Quot.sound`. Keep solver proof reconstruction enabled.
- Release recipes must build offline using pinned inputs. Record source revisions
  and native build inputs with the release recipe when it is added.
