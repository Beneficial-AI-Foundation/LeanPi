import Veil.Frontend.DSL.Module.Syntax

open Lean Parser

-- The tokens of a command, without comments, strings' contents as code, or layout.
private partial def tokens : Syntax → Array String
  | .atom _ v => #[v]
  | .ident _ _ n _ => #[n.toString]
  | .node _ _ args => args.foldl (fun acc a => acc ++ tokens a) #[]
  | .missing => #[]

-- tlc-check supplies the Veil files. For each live `#model_check`, as Lean's parser reads the
-- file, print one tab-separated line: "RUN", the file, the line of its pinned message, the
-- message, and the run's tokens; or "ERR", the file, the line and the reason when the run has
-- no pinned message. Comments and string literals are not commands, so a run inside either is
-- not printed. Parsing does not elaborate, so no specification is built.
run_cmd do
  let baseEnv ← getEnv
  activateScoped `Veil
  let veilEnv ← getEnv
  let some files ← IO.getEnv "FV_VEIL_FILES" | throwError "missing FV_VEIL_FILES"
  for file in files.splitOn " " do
    if file.isEmpty then continue
    let source ← IO.FS.readFile file
    let input := mkInputContext source file
    let (_, start, messages) ← parseHeader input
    if messages.hasErrors then throwError "{file}: invalid header"
    let mut state := start
    let mut env := baseEnv
    repeat
      let (cmd, next, errors) := parseCommand input { env, options := {} } state {}
      if errors.hasErrors then
        for msg in errors.toList do
          IO.println s!"ERR\t{file}\t{msg.pos.line}\t{← msg.data.toString}"
        break
      if isTerminalCommand cmd then break
      state := next
      if cmd.isOfKind ``Veil.moduleDeclaration then env := veilEnv
      let line (stx : Syntax) := (input.fileMap.toPosition (stx.getPos?.getD 0)).line
      if cmd.isOfKind ``Veil.modelCheck then
        IO.println s!"ERR\t{file}\t{line cmd}\tthe #model_check has no pinned message"
      else if cmd.isOfKind ``guardMsgsCmd then
        let inner := cmd.getArgs.back!
        if (inner.find? (·.isOfKind ``Veil.modelCheck)).isSome then
          let doc := cmd[0]
          match doc.getPos?, doc.getTailPos?, inner.isOfKind ``Veil.modelCheck with
          | some b, some e, true =>
            let message := String.Pos.Raw.extract source b e
            IO.println s!"RUN\t{file}\t{line cmd}\t{message}\t{" ".intercalate (tokens inner).toList}"
          | _, _, _ =>
            IO.println s!"ERR\t{file}\t{line cmd}\tthe #guard_msgs has no message or does not wrap the #model_check directly"
