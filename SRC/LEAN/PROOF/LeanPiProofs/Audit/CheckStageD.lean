import Veil.Frontend.DSL.Module.Syntax

open Lean Parser

-- fv-check supplies one "file line row part" per registered stage-D tag, in file and line
-- order, and a directory. For the n-th tag this writes file n: the source from the end of the
-- previous registered tag's command in the same file (or from the tag, for the first) through
-- the end of the command after the tag, as Lean's parser delimits it. The command must be a
-- guard, a message pin or a checker run, and no command may span the tag: a pin is a
-- standalone command. Parsing does not elaborate, so no specification is built.
run_cmd do
  let baseEnv ← getEnv
  activateScoped `Veil
  let veilEnv ← getEnv
  let some tags ← IO.getEnv "FV_STAGE_D_TAGS" | throwError "missing FV_STAGE_D_TAGS"
  let some out ← IO.getEnv "FV_STAGE_D_OUT" | throwError "missing FV_STAGE_D_OUT"
  let mut index := 0
  let mut file := ""
  let mut source := ""
  let mut input : InputContext := mkInputContext "" ""
  let mut spans : Array (String.Pos.Raw × String.Pos.Raw × Syntax) := #[]
  let mut previous : Option String.Pos.Raw := none
  for tag in tags.splitOn "\n" do
    if tag.isEmpty then continue
    index := index + 1
    let [tagFile, line, row, part] := tag.splitOn " " | throwError "invalid stage-D tag: {tag}"
    let some n := line.toNat? | throwError "invalid line in stage-D tag: {tag}"
    if tagFile != file then
      -- Parse the whole file once, recording each command's source span.
      file := tagFile
      source ← IO.FS.readFile file
      input := mkInputContext source file
      let (_, start, messages) ← parseHeader input
      if messages.hasErrors then throwError "{file}: invalid header"
      let mut state := start
      let mut env := if (file.startsWith "SRC/LEAN/SPEC/LeanPiSpec/" || file.startsWith "SRC/LEAN/PROOF/LeanPiProofs/Models/") then veilEnv else baseEnv
      spans := #[]
      repeat
        let (cmd, next, errors) := parseCommand input { env, options := {} } state {}
        if errors.hasErrors then
          for msg in errors.toList do
            logError m!"{file}:{msg.pos.line}: {← msg.data.toString}"
          break
        if isTerminalCommand cmd then break
        state := next
        if let (some b, some e) := (cmd.getPos?, cmd.getTailPos?) then
          spans := spans.push (b, e, cmd)
        if cmd.isOfKind ``Veil.moduleDeclaration then env := veilEnv
      previous := none
    let tagStart := input.fileMap.lineStart n
    let tagEnd := input.fileMap.lineStart (n + 1)
    if spans.any fun (b, e, _) => b < tagStart && tagStart < e then
      logError m!"{file}:{n}: the '{row} {part}' tag is inside another command; a stage-D check must be a standalone command"
      continue
    let some (_, e, cmd) := spans.find? fun (b, _, _) => tagEnd ≤ b
      | logError m!"{file}:{n}: no command follows the '{row} {part}' tag"; continue
    let check := cmd.isOfKind ``Command.guardCmd || cmd.isOfKind ``guardMsgsCmd ||
      cmd.isOfKind ``Veil.modelCheck
    unless check do
      logError m!"{file}:{n}: the '{row} {part}' tag must precede a #guard, #guard_msgs or #model_check command"
      continue
    let text := String.Pos.Raw.extract source (previous.getD tagStart) e
    IO.FS.writeFile (out ++ "/" ++ toString index) text
    previous := some e
