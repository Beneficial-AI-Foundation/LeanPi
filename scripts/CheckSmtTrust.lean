import Veil

open Lean Parser

private def isSetOption (cmd : Syntax) : Bool :=
  cmd.isOfKind ``Command.set_option || cmd.isOfKind ``Term.set_option ||
    cmd.isOfKind ``Tactic.set_option

private def trustSetting (cmd : Syntax) : Option Bool := do
  guard <| isSetOption cmd
  guard <| cmd[1].getId == `veil.smt.trust
  return !cmd[3].isToken "false"

-- Other options that weaken a check: the invariant synthesizer taking solver answers on trust,
-- and a failed verification condition reported as information instead of an error.
private def weakening (cmd : Syntax) : Option String := do
  guard <| isSetOption cmd
  let name := cmd[1].getId
  if name == `veil.synthesizer.trust && !cmd[3].isToken "false" then
    return "a specification may not let the synthesizer trust the SMT solver"
  if name == `veil.violationIsError && !cmd[3].isToken "true" then
    return "a specification may not report failed checks as information"
  none

-- A scope command has at most one identifier. Lean opens or closes one scope per
-- name component, and one scope for an unnamed section or end.
private def scopeDepth (cmd : Syntax) : Nat :=
  (cmd.find? (·.isIdent)).map (·.getId.getNumParts) |>.getD 1

-- Parse without elaborating the specifications or invoking their checkers.
run_cmd do
  let baseEnv ← getEnv
  activateScoped `Veil
  let veilEnv ← getEnv
  let some files ← IO.getEnv "FV_SPEC_FILES" | throwError "missing FV_SPEC_FILES"
  for file in files.splitOn "\n" do
    if file.isEmpty then continue
    let input := mkInputContext (← IO.FS.readFile file) file
    let (_, start, messages) ← parseHeader input
    let mut state := start
    let mut env := baseEnv
    let mut checked := false
    let mut scopes := []
    if messages.hasErrors then throwError "{file}: invalid header"
    repeat
      let (cmd, next, errors) := parseCommand input { env, options := {} } state {}
      if errors.hasErrors then
        for msg in errors.toList do logError m!"{file}:{msg.pos.line}: {← msg.data.toString}"
        break
      if isTerminalCommand cmd then break
      state := next
      let line := (input.fileMap.toPosition (cmd.getPos?.getD start.pos)).line
      if (cmd.find? fun stx => trustSetting stx == some true).isSome then
        logError m!"{file}:{line}: a specification may not trust the SMT solver"
      if let some stx := cmd.find? fun stx => (weakening stx).isSome then
        logError m!"{file}:{line}: {(weakening stx).getD ""}"
      if trustSetting cmd == some false then checked := true
      if (cmd.find? (·.isOfKind ``Veil.checkInvariants)).isSome && !checked then
        logError m!"{file}:{line}: #check_invariants requires set_option veil.smt.trust false"
      if cmd.isOfKind ``Command.section || cmd.isOfKind ``Command.namespace ||
          cmd.isOfKind ``Veil.moduleDeclaration then
        scopes := List.replicate (scopeDepth cmd) (env, checked) ++ scopes
        if cmd.isOfKind ``Veil.moduleDeclaration then env := veilEnv
      if cmd.isOfKind ``Command.end then
        for _ in [:scopeDepth cmd] do
          let (outer, previous) :: rest := scopes | break
          env := outer
          checked := previous
          scopes := rest
