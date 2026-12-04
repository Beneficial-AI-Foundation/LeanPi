import Lean
import Proofs.Claims.Primary
import Proofs.Claims.Models
import Specs.SpecsForHumans.BoundedPromptRuns
import Specs.SpecsForHumans.BoundedSettingsLocks
import Specs.SpecsForHumans.BoundedCredentialsLocks

open Lean

private def moduleName (env : Environment) (decl : Name) : String :=
  ((env.getModuleIdxFor? decl).bind fun idx => env.header.moduleNames[idx.toNat]?).getD .anonymous
    |>.toString

private def references (info : ConstantInfo) : NameSet :=
  info.type.getUsedConstantsAsSet ++
    ((info.value? (allowOpaque := true)).map Expr.getUsedConstantsAsSet).getD {}

private def formatNames (names : List Name) : String :=
  if names.isEmpty then "None" else
    String.intercalate ", " ((names.map Name.toString).mergeSort.map fun name => s!"`{name}`")

/-! Run from the repository root with `lake lean src/lean/Proofs/Audit/SpecDependencies.lean`.
The graph uses constants in the compiled statements and in the evidence types and proofs.
Model-check entries link to the declared predicates whose concrete runs the model pins. -/
run_cmd do
  let env ← getEnv
  let rows ← IO.FS.readFile "src/lean/Specs/claim-evidence.tsv"
  let pairs ← rows.splitOn "\n" |>.filter (!·.isEmpty) |>.mapM fun row => do
    let [spec, evidence] := row.splitOn "\t" | throwError "invalid spec evidence row: {row}"
    return (spec.toName, evidence.toName)
  let evidenceNames : NameSet := .ofList (pairs.map Prod.snd)
  let isPrimary (name : Name) := (moduleName env name).startsWith "Specs.SpecsForHumans."
  let primary := pairs.filter (fun pair => isPrimary pair.1)
  let mut output := ["# Specification dependencies", "",
    "Each row links a specification to its existing theorem or model predicate. The dependencies are",
    "the secondary specifications named directly by the compiled declaration, plus other listed",
    "statements used directly in the corresponding proof. The model modules keep the reachable",
    "state definitions, assumptions, and concrete check runs together.", "",
    "| Role | Specification | Evidence | Dependencies |", "| --- | --- | --- | --- |"]
  for (spec, evidence) in primary ++ pairs.filter (fun pair => !isPrimary pair.1) do
    let some specInfo := env.find? spec | throwError "missing specification: {spec}"
    let some evidenceInfo := env.find? evidence | throwError "missing evidence: {evidence}"
    let used := references specInfo ++ references evidenceInfo
    if isPrimary spec then
      for (other, otherEvidence) in primary do
        if spec != other && (used.contains other || used.contains otherEvidence) then
          throwError "primary specification {spec} uses {other}"
    let dependencies := used.toList.filter fun name =>
      name != spec && name != evidence &&
        ((moduleName env name).startsWith "Specs.SecondarySpecs." || evidenceNames.contains name)
    let role := if isPrimary spec then "Primary" else "Secondary"
    output := output ++ [s!"| {role} | `{spec}` | `{evidence}` | {formatNames dependencies} |"]
  IO.FS.writeFile "src/lean/Specs/DEPENDENCIES.md" (String.intercalate "\n" output ++ "\n")
