import Veil.Frontend.DSL.Module.Syntax

open Lean Parser

-- fv-check supplies one "file line row identifier" per mutant tag. Parse just the
-- command after that tag, including Veil's scoped checker syntax in spec files.
run_cmd do
  let baseEnv ← getEnv
  activateScoped `Veil
  let specEnv ← getEnv
  let some tags ← IO.getEnv "FV_MUTANT_TAGS" | return
  for tag in tags.splitOn "\n" do
    if tag.isEmpty then continue
    let [file, line, row, ident] := tag.splitOn " " | throwError "invalid mutant tag: {tag}"
    let some n := line.toNat? | throwError "invalid line in mutant tag: {tag}"
    let input := mkInputContext (← IO.FS.readFile file) file
    let env := if (file.startsWith "SRC/LEAN/SPEC/LeanPiSpec/" || file.startsWith "SRC/LEAN/PROOF/LeanPiProofs/Models/") then specEnv else baseEnv
    let (cmd, _, messages) := parseCommand input { env, options := {} }
      { pos := input.fileMap.lineStart (n + 1) } {}
    let guard := if cmd.isOfKind ``guardMsgsCmd then cmd.getArgs.back! else cmd
    let isGuard := guard.isOfKind ``Command.guardCmd || guard.isOfKind ``Veil.modelCheck ||
      guard.isOfKind ``Veil.livenessCheck
    unless !messages.hasErrors && isGuard &&
        (guard.find? fun stx => stx.isIdent && ident.toName.isSuffixOf stx.getId).isSome do
      logError m!"{file}:{line}: the '{row} mutant' command does not use {ident}"
