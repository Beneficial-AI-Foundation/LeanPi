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

private def isCodePredicate (env : Environment) (name : Name) : Bool :=
  (moduleName env name).startsWith "LeanPi." &&
    (env.find? name).any fun
      | .defnInfo info => info.type.getForallBody.isProp
      | .inductInfo info => info.type.getForallBody.isProp
      | _ => false

private def formatNames (names : List Name) : String :=
  if names.isEmpty then "None" else
    String.intercalate ", " ((names.map Name.toString).mergeSort.map fun name => s!"`{name}`")

/-! Run from the repository root with `lake lean src/lean/Proofs/Audit/SpecDependencies.lean`.
The graph uses constants in the compiled statements and in the evidence types and proofs.
The optional third column of `claim-evidence.tsv` links model predicates to specific check runs. -/
run_cmd do
  let env ← getEnv
  let rows ← IO.FS.readFile "src/lean/Specs/claim-evidence.tsv"
  let entries ← rows.splitOn "\n" |>.filter (!·.isEmpty) |>.mapM fun row =>
    match row.splitOn "\t" with
    | [spec, evidence] => pure (spec.toName, evidence.toName, "")
    | [spec, evidence, checks] => pure (spec.toName, evidence.toName, checks)
    | _ => throwError "invalid spec evidence row: {row}"
  let specByEvidence := entries.foldl (fun (map : NameMap Name) (spec, evidence, _) =>
    map.insert evidence spec) {}
  let isPrimary (name : Name) := (moduleName env name).startsWith "Specs.SpecsForHumans."
  let primary := entries.filter (fun entry => isPrimary entry.1)
  let mut output := ["# Specification dependencies", "",
    "Each row links a specification to its existing theorem or model predicate. The dependencies",
    "include directly referenced secondary specifications and predicates kept beside the implementation.",
    "When the proof uses another listed theorem, the row names that theorem’s specification.",
    "The model modules keep the state definitions, assumptions, and concrete check runs together.", "",
    "| Role | Specification | Evidence | Dependencies |", "| --- | --- | --- | --- |"]
  for (spec, evidence, checks) in primary ++ entries.filter (fun entry => !isPrimary entry.1) do
    let some specInfo := env.find? spec | throwError "missing specification: {spec}"
    let some evidenceInfo := env.find? evidence | throwError "missing evidence: {evidence}"
    let used := references specInfo ++ references evidenceInfo
    for (other, otherEvidence, _) in primary do
      if spec != other && (used.contains other || used.contains otherEvidence) then
        throwError "specification {spec} uses primary specification {other}"
    let dependencies := used.toList.filter fun name =>
      name != spec && name != evidence &&
        ((moduleName env name).startsWith "Specs.SecondarySpecs." || isCodePredicate env name ||
          specByEvidence.contains name)
    let specifications := dependencies.map fun name => (specByEvidence.find? name).getD name
    let evidenceText := if checks.isEmpty then s!"`{evidence}`" else s!"`{evidence}` ({checks})"
    let role := if isPrimary spec then "Primary" else "Secondary"
    output := output ++ [s!"| {role} | `{spec}` | {evidenceText} | {formatNames specifications.eraseDups} |"]
  IO.FS.writeFile "src/lean/Specs/DEPENDENCIES.md" (String.intercalate "\n" output ++ "\n")
