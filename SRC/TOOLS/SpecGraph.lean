import Lean

open Lean

/-!
Run from `SRC/LEAN` after building `LeanPiSpec`.

    lake env lean --run ../TOOLS/SpecGraph.lean

An edge points from a spec to another spec whose proof it uses. The walk follows theorem
bodies through implementation and proof helpers. Statements, definitions and external library
proofs do not extend the walk. An original theorem counts as the proof of its wrapper's spec.

A spec with no incoming edge must be primary. A used spec can also be primary if its category
README has a bullet with its full Lean name and the reason. Both kinds must match the
docstring marker and module folder.
-/

private def specNamespace : Name := `Specs
private def proofNamespace : Name := `LeanPiProofs
private def primaryModule : Name := `SPEC.LeanPiSpec.SPECS_FOR_HUMANS
private def secondaryModule : Name := `SPEC.LeanPiSpec.SECONDARY_SPECS
private def categories : List Name := [`Security, `Privacy, `Stability, `Correctness]

private def moduleOf (env : Environment) (name : Name) : Option Name := do
  let index ← env.getModuleIdxFor? name
  env.header.moduleNames[index.toNat]?

private def projectDeclaration (env : Environment) (name : Name) : Bool :=
  (moduleOf env name).any fun mod => [`CODE, `SPEC, `PROOF].any (·.isPrefixOf mod)

private def proofTerm? (env : Environment) (name : Name) : Option Expr :=
  match env.find? name with
  | some (.thmInfo info) => some info.value
  | _ => none

private def sameProofType (env : Environment) (proof original : Name) : IO Bool := do
  let check : MetaM Bool := do
    let wrapper ← Meta.mkConstWithFreshMVarLevels proof
    let forwarded ← Meta.mkConstWithFreshMVarLevels original
    Meta.isDefEq (← Meta.inferType wrapper) (← Meta.inferType forwarded)
  let (same, _, _) ← check.toIO { fileName := "SpecGraph.lean", fileMap := default } { env }
  return same

/-- Recognize a theorem forwarded directly under binders and casts. Conjunction components
and applications with computed arguments are proof dependencies. -/
private partial def wrappedTheorem (term : Expr) (bound : Nat := 0) : Option Name :=
  match term.consumeMData with
  | .lam _ _ body _ => wrappedTheorem body (bound + 1)
  | term =>
    let args := term.getAppArgs
    if term.isAppOfArity ``id 2 then
      wrappedTheorem args[1]! bound
    else if term.isAppOfArity ``Eq.mp 4 || term.isAppOfArity ``Eq.mpr 4 then
      wrappedTheorem args[3]! bound
    else
      match term.getAppFn.consumeMData with
      | .const name _ =>
        let forwarded := (List.range bound).reverse.map Expr.bvar
        if args.toList.map Expr.consumeMData == forwarded then some name else none
      | _ => none

private def sortedNames (names : Array Name) : Array Name :=
  names.qsort (·.toString < ·.toString)

private def usedSpecs (env : Environment) (owners : Std.HashMap Name Name) (spec proof : Name) :
    Array Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut used : Std.HashSet Name := {}
  let mut pending := ((proofTerm? env proof).map (·.getUsedConstants.toList)).getD []
  while let name :: rest := pending do
    pending := rest
    if seen.contains name || !projectDeclaration env name then continue
    seen := seen.insert name
    if let some owner := owners[name]? then
      if owner != spec then
        used := used.insert owner
        continue
    if let some term := proofTerm? env name then
      pending := term.getUsedConstants.toList ++ pending
  return sortedNames used.toArray

private def shortName (name : Name) : String :=
  (name.replacePrefix specNamespace .anonymous).toString

private def namesJson (names : Array Name) (format : Name → String) : Json :=
  Json.arr (names.map (Json.str ∘ format))

private def namesCell (names : Array Name) (format : Name → String) : String :=
  if names.isEmpty then "—" else ", ".intercalate (names.toList.map fun name => s!"`{format name}`")

private def firstParagraph (lines : List String) : String :=
  let blank (line : String) := line.trimAscii.isEmpty
  let paragraph := "\n".intercalate ((lines.dropWhile blank).takeWhile (!blank ·))
  " ".toSlice.intercalate ((paragraph.split Char.isWhitespace).filter (!·.isEmpty) |>.toList)

private def hasPromotionReason (readme : String) (spec : Name) : Bool :=
  let bulletStart := s!"- `{spec}` "
  (readme.splitOn "\n").any fun line =>
    (line.trimAscii.dropPrefix? bulletStart).any fun reason => !reason.trimAscii.isEmpty

/-- The CSV exporter checks the same FNV-1a hash against the current source bytes. -/
private def sourceHash (mod : Name) : IO String := do
  let file := mod.toString.replace "." "/" ++ ".lean"
  let mut checksum : UInt64 := 0xcbf29ce484222325
  for byte in (← IO.FS.readBinFile file) do
    checksum := (checksum ^^^ byte.toUInt64) * 0x100000001b3
  return toString checksum

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `SPEC.LeanPiSpec }, { module := `PROOF.LeanPiProofs }] {} 0
  let mut specs : Array Name := #[]
  let mut proofs : Std.HashMap Name Name := {}
  let mut problems : Array String := #[]
  for (name, info) in env.constants.toList do
    match info with
    | .defnInfo defn =>
      if specNamespace.isPrefixOf name && defn.type.isProp && projectDeclaration env name then
        specs := specs.push name
    | .thmInfo thm =>
      if let .const spec _ := thm.type.consumeMData then
        if specNamespace.isPrefixOf spec && proofNamespace.isPrefixOf name &&
            (moduleOf env name).any ((`PROOF.LeanPiProofs).isPrefixOf ·) then
          if name.getString! != spec.getString! then
            problems := problems.push s!"{name} must have the same basename as {spec}"
          if let some prior := proofs[spec]? then
            problems := problems.push s!"{spec} has two proof theorems, {prior} and {name}"
          proofs := proofs.insert spec name
    | _ => pure ()
  specs := sortedNames specs
  if specs.isEmpty then
    problems := problems.push "No imported spec definitions"

  let mut owners : Std.HashMap Name Name := {}
  let mut proofNames : Std.HashSet Name := {}
  for (spec, proof) in proofs do
    owners := owners.insert proof spec
    proofNames := proofNames.insert proof
  let mut wraps : Std.HashMap Name Name := {}
  for spec in specs do
    let some proof := proofs[spec]? |
      problems := problems.push s!"{spec} has no proof theorem"
      continue
    let some name := (proofTerm? env proof).bind (wrappedTheorem ·) | continue
    if proofNames.contains name || !projectDeclaration env name || (proofTerm? env name).isNone ||
        !(← sameProofType env proof name) then
      continue
    if let some owner := owners[name]? then
      problems := problems.push s!"{name} is the proof of both {owner} and {spec}"
    owners := owners.insert name spec
    wraps := wraps.insert spec name

  let mut uses : Std.HashMap Name (Array Name) := {}
  for spec in specs do
    if let some proof := proofs[spec]? then
      uses := uses.insert spec (usedSpecs env owners spec proof)
  let usedBy (spec : Name) := specs.filter fun other => (uses.getD other #[]).contains spec
  let mut entries : Array String := #[]
  let mut rows : Array String := #[]
  let mut primary := 0
  let mut promoted : Array Name := #[]
  let mut sourceHashes : Std.HashMap Name String := {}
  for spec in specs do
    let mod := (moduleOf env spec).getD .anonymous
    let doc := ((← findSimpleDocString? env spec).getD "").trimAscii.toString.splitOn "\n"
    let marker := doc.head!.trimAscii.toString
    let description := firstParagraph doc.tail!
    if description.isEmpty then
      problems := problems.push s!"{spec} needs a description below its marker"
    let range := declRangeExt.find? (level := .server) env spec <|>
      declRangeExt.find? (level := .exported) env spec
    let some range := range |
      problems := problems.push s!"{spec} has no compiled declaration position"
      continue
    let position := range.selectionRange.pos
    let checksum ← match sourceHashes[mod]? with
      | some checksum => pure checksum
      | none => sourceHash mod
    sourceHashes := sourceHashes.insert mod checksum
    let isPrimary := marker == "PRIMARY SPEC"
    let hasUsers := !(usedBy spec).isEmpty
    if isPrimary then
      primary := primary + 1
      match categories.find? (fun category => (primaryModule ++ category).isPrefixOf mod) with
      | none =>
        problems := problems.push s!"{spec} is primary but is outside the category folders ({mod})"
      | some category =>
        if hasUsers then
          let readme : System.FilePath :=
            "SPEC/LeanPiSpec/SPECS_FOR_HUMANS" / category.toString / "README.md"
          let notes ← if ← readme.pathExists then IO.FS.readFile readme else pure ""
          unless hasPromotionReason notes spec do
            problems := problems.push s!"{spec} needs a promotion reason in {readme}"
          promoted := promoted.push spec
    else if marker == "SECONDARY SPEC" then
      unless secondaryModule.isPrefixOf mod do
        problems := problems.push s!"{spec} is secondary but is outside {secondaryModule} ({mod})"
      unless hasUsers do
        problems := problems.push s!"{spec} has no incoming edge and must be primary"
    else
      problems := problems.push s!"{spec} needs a PRIMARY SPEC or SECONDARY SPEC docstring"
    let classification := if isPrimary then "PRIMARY" else "SECONDARY"
    let outgoing := uses.getD spec #[]
    let incoming := usedBy spec
    let wrapped := (wraps[spec]?).toList.toArray
    let entry := Json.mkObj [
      ("class", toJson classification), ("promoted", toJson (isPrimary && hasUsers)),
      ("module", toJson mod.toString), ("description", toJson description),
      ("line", toJson position.line), ("column", toJson position.column),
      ("source_hash", toJson checksum),
      ("proof", toJson ((proofs[spec]?).map Name.toString |>.getD "")),
      ("wraps", namesJson wrapped Name.toString),
      ("uses", namesJson outgoing shortName), ("used_by", namesJson incoming shortName)]
    entries := entries.push s!"  {(toJson (shortName spec)).compress}: {entry.compress}"
    let label := if isPrimary && hasUsers then "PRIMARY (promoted)" else classification
    rows := rows.push s!"| `{shortName spec}` | {label} | {namesCell outgoing shortName} | {namesCell incoming shortName} | {namesCell wrapped Name.toString} |"

  for problem in problems do
    IO.eprintln s!"SpecGraph: {problem}"
  unless problems.isEmpty do return 1
  let counts := s!"{specs.size} specs, {primary} primary ({promoted.size} promoted), {specs.size - primary} secondary."
  IO.FS.writeFile "SPEC/dependencies.json" ("{\n" ++ ",\n".intercalate entries.toList ++ "\n}\n")
  IO.FS.writeFile "SPEC/DEPENDENCIES.md" <|
    "# Spec dependencies\n\n" ++
    "Generated from the elaborated proofs by `SRC/TOOLS/SpecGraph.lean`. An edge points from\n" ++
    "a spec to a spec whose proof it uses. Root specs are primary. A used spec is primary only\n" ++
    "if its category README explains the promotion.\n\n" ++ counts ++ "\n\n" ++
    "| Spec | Class | Uses | Used by | Wraps |\n| --- | --- | --- | --- | --- |\n" ++
    "\n".intercalate rows.toList ++ "\n"
  IO.println counts
  for spec in promoted do
    IO.println s!"Promoted `{shortName spec}`, used by {namesCell (usedBy spec) shortName}"
  return 0
