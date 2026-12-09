import Lean
import PROOF.LeanPiProofs.Claims.Primary
import PROOF.LeanPiProofs.Claims.Models
import SPEC.LeanPiSpec.Definitions.CheckedModels.BoundedPromptRuns
import SPEC.LeanPiSpec.Definitions.CheckedModels.BoundedSettingsLocks
import SPEC.LeanPiSpec.Definitions.CheckedModels.BoundedCredentialsLocks

open Lean

private def moduleName (env : Environment) (decl : Name) : String :=
  ((env.getModuleIdxFor? decl).bind fun idx => env.header.moduleNames[idx.toNat]?).getD .anonymous
    |>.toString

private def references (info : ConstantInfo) : NameSet :=
  info.type.getUsedConstantsAsSet ++
    ((info.value? (allowOpaque := true)).map Expr.getUsedConstantsAsSet).getD {}

private def throughProofs (env : Environment) (initial : NameSet) : NameSet := Id.run do
  let mut used := initial
  let mut pending := initial.toList
  while let helper :: rest := pending do
    pending := rest
    let some info := env.find? helper | continue
    let owner := moduleName env helper
    let dependencies :=
      if owner.startsWith "PROOF.LeanPiProofs." then references info
      else if owner.startsWith "CODE.LeanPi." && info.isTheorem then info.type.getUsedConstantsAsSet
      else {}
    for dependency in dependencies.toList do
      unless used.contains dependency do
        used := used.insert dependency
        pending := dependency :: pending
  return used

private def isPredicate (env : Environment) (name : Name) : Bool :=
  (env.find? name).any fun
    | .defnInfo info => info.type.getForallBody.isProp
    | .inductInfo info => info.type.getForallBody.isProp
    | _ => false

private def formatNames (names : List Name) : String :=
  if names.isEmpty then "None" else
    String.intercalate ", " ((names.map Name.toString).mergeSort.map fun name => s!"`{name}`")

private def specKey (name : Name) : String :=
  (name.replacePrefix `Specs .anonymous).toString

private def graphUses (graph : Json) (source target : Name) : Except String Bool := do
  let mut seen : Std.HashSet String := {}
  let mut pending := [specKey source]
  while let name :: rest := pending do
    pending := rest
    if name == specKey target then return true
    if seen.contains name then continue
    seen := seen.insert name
    let node ← graph.getObjVal? name
    let dependencies ← node.getObjValAs? (List String) "uses"
    pending := dependencies ++ pending
  return false

/-! Run `lake run spec-dependencies` from `SRC/LEAN` after regenerating the proof graph.
The evidence table uses the graph's classification. It also reads constants from compiled
statements and from the evidence types and proofs.
The optional third column of `claim-evidence.tsv` links model predicates to specific check runs. -/
run_cmd do
  let env ← getEnv
  let rows ← IO.FS.readFile "SRC/LEAN/SPEC/LeanPiSpec/claim-evidence.tsv"
  let graph ← ofExcept (Json.parse (← IO.FS.readFile "SRC/LEAN/SPEC/dependencies.json"))
  let graphEntry (name : Name) := graph.getObjVal? (specKey name)
  let isPrimary (name : Name) := (moduleName env name).startsWith "SPEC.LeanPiSpec.SPECS_FOR_HUMANS."
  let rawEntries ← rows.splitOn "\n" |>.filter (!·.isEmpty) |>.mapM fun row =>
    match row.splitOn "\t" with
    | [spec, evidence] => pure (spec.toName, evidence.toName, "")
    | [spec, evidence, checks] => pure (spec.toName, evidence.toName, checks)
    | _ => throwError "invalid spec evidence row: {row}"
  let entries ← rawEntries.mapM fun (spec, evidence, checks) => do
    let role ← if checks.isEmpty then do
      let node ← ofExcept (graphEntry spec)
      let classification ← ofExcept (node.getObjValAs? String "class")
      let promoted ← ofExcept (node.getObjValAs? Bool "promoted")
      let mod ← ofExcept (node.getObjValAs? String "module")
      let expected := if isPrimary spec then "PRIMARY" else "SECONDARY"
      unless classification == expected && mod == moduleName env spec do
        throwError "regenerate the proof graph for {spec}"
      pure <| if classification == "SECONDARY" then "Secondary"
        else if promoted then "Primary (promoted)" else "Primary"
    else pure "Checked model"
    return (spec, evidence, checks, role)
  let specByEvidence := entries.foldl (fun (map : NameMap Name) (spec, evidence, _, _) =>
    map.insert evidence spec) {}
  let primary := entries.filter (fun entry => isPrimary entry.1)
  let mut output := ["# Specification evidence", "",
    "Each row links a specification to its existing theorem or model predicate. The dependencies",
    "include secondary definitions used directly by the claim or its evidence. They also include",
    "secondary predicates and theorems used by proof helpers, and predicates kept beside the code.",
    "For theorem helpers beside the code, the graph includes the predicates in their statements.",
    "When the proof uses another listed theorem, the row names that theorem’s specification.",
    "The model modules keep the state definitions, assumptions, and concrete check runs together.", "",
    "| Role | Specification | Evidence | Dependencies |", "| --- | --- | --- | --- |"]
  for (spec, evidence, checks, role) in primary ++ entries.filter (fun entry => !isPrimary entry.1) do
    let some specInfo := env.find? spec | throwError "missing specification: {spec}"
    let some evidenceInfo := env.find? evidence | throwError "missing evidence: {evidence}"
    let direct := references specInfo ++ references evidenceInfo
    let used := throughProofs env direct
    for (other, otherEvidence, _, otherRole) in primary do
      if spec != other && (used.contains other || used.contains otherEvidence) then
        let allowed ← if otherRole == "Primary (promoted)" && (graphEntry spec).isOk then
          ofExcept (graphUses graph spec other)
        else pure false
        unless allowed do
          throwError "specification {spec} uses primary specification {other}"
    let dependencies := used.toList.filter fun name =>
      let owner := moduleName env name
      let secondary := (owner.startsWith "SPEC.LeanPiSpec.SECONDARY_SPECS." ||
        owner.startsWith "SPEC.LeanPiSpec.Definitions.") &&
        (direct.contains name || isPredicate env name || (env.find? name).any ConstantInfo.isTheorem)
      name != spec && name != evidence &&
        (secondary || (owner.startsWith "CODE.LeanPi." && isPredicate env name) || specByEvidence.contains name)
    let specifications := dependencies.map fun name => (specByEvidence.find? name).getD name
    let evidenceText := if checks.isEmpty then s!"`{evidence}`" else s!"`{evidence}` ({checks})"
    output := output ++ [s!"| {role} | `{spec}` | {evidenceText} | {formatNames specifications.eraseDups} |"]
  IO.FS.writeFile "SRC/LEAN/SPEC/LeanPiSpec/EVIDENCE.md" (String.intercalate "\n" output ++ "\n")
