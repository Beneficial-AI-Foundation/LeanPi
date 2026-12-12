import CODE.LeanPi.Compat

namespace LeanPi.Terminal

inductive Key where
  | up | down | left | right | escape
  | control (code : UInt8)
  | char (value : Char)
  | sequence (value : String)
  deriving BEq, Repr

@[extern "leanpi_terminal_catch_signals"] private opaque catchSignals : Unit → IO Unit
@[extern "leanpi_terminal_restore_signals"] private opaque restoreSignals : Unit → IO Unit
@[extern "leanpi_terminal_interrupted"] private opaque signalPending : Unit → BaseIO Bool
@[extern "leanpi_terminal_exit_code"] private opaque signalExitCode : Unit → BaseIO UInt32
@[extern "leanpi_terminal_save"] private opaque saveTerminal : Unit → IO Unit
@[extern "leanpi_terminal_restore"] private opaque restoreTerminal : Unit → IO Unit

def interrupted : BaseIO Bool := signalPending ()

def exitCode : BaseIO UInt32 := signalExitCode ()

def withSignals (action : IO α) : IO α := do
  catchSignals ()
  try action finally restoreSignals ()

@[extern "leanpi_terminal_read_byte"] private opaque readByte (timeoutMs : UInt32) : IO UInt32

private def stty (args : Array String) : IO String := do
  let child ← IO.Process.spawn {
    cmd := (if System.Platform.isOSX then "/bin/stty" else "/usr/bin/stty"), args, stdin := .inherit, stdout := .piped, stderr := .null
    inheritEnv := false
  }
  let output ← child.stdout.readToEnd
  if (← child.wait) != 0 then throw (IO.userError "stty failed")
  return output.trimAscii.toString

/-- Return (columns, rows) when stdin is a terminal with a known size. -/
def size : IO (Option (Nat × Nat)) := do
  if !(← (← IO.getStdin).isTty) then return none
  let [rows, columns] := (← stty #["size"]).splitOn " " | return none
  let some rows := rows.toNat? | return none
  let some columns := columns.toNat? | return none
  return if rows == 0 || columns == 0 then none else some (columns, rows)

private def escapeKey (pending : IO.Ref (Option UInt8)) : IO Key := do
  let introducer ← readByte 35
  unless introducer == 91 || introducer == 79 do
    if introducer < 256 then pending.set (some introducer.toUInt8)
    return .escape
  let mut bytes := ByteArray.empty.push introducer.toUInt8
  for _ in [:16] do
    let byte ← readByte 35
    if byte >= 256 then break
    if byte < 32 then
      pending.set (some byte.toUInt8)
      break
    bytes := bytes.push byte.toUInt8
    if byte >= 64 then
      return match byte with
        | 65 => .up
        | 66 => .down
        | 67 => .right
        | 68 => .left
        | _ => .sequence (String.fromUTF8Lossy bytes)
  return .sequence (String.fromUTF8Lossy bytes)

private def decodeKey (first : UInt8) (pending : IO.Ref (Option UInt8)) : IO Key := do
  if first == 27 then return ← escapeKey pending
  if first < 32 || first == 127 then return .control first
  let mut bytes := ByteArray.empty.push first
  let continuationCount :=
    if first >= 0xc2 && first <= 0xdf then 1
    else if first >= 0xe0 && first <= 0xef then 2
    else if first >= 0xf0 && first <= 0xf4 then 3
    else 0
  for _ in [:continuationCount] do
    let byte ← readByte 50
    if byte >= 256 then break
    if byte < 0x80 || byte > 0xbf then
      pending.set (some byte.toUInt8)
      break
    bytes := bytes.push byte.toUInt8
  return .char ((String.fromUTF8Lossy bytes).toList.headD (Char.ofNat 0xfffd))

private def readKeys (emit : Key → IO Unit) : IO Unit := do
  let pending ← IO.mkRef none
  while !(← IO.checkCanceled) do
    let byte ← match ← pending.swap none with
      | some byte => pure byte.toUInt32
      | none => readByte 25
    if byte == 257 then return
    if byte < 256 then emit (← decodeKey byte.toUInt8 pending)

/-- Scope the signal handlers and raw mode around an action. Only a terminal gets a key reader. -/
def withKeys (emit : Key → IO Unit) (action : IO α) : IO α := withSignals do
  if !(← (← IO.getStdin).isTty) then return ← action
  saveTerminal ()
  try
    let _ ← stty #["raw", "-echo", "opost"]
    let keys ← IO.asTask (readKeys emit) .dedicated
    try action
    finally
      IO.cancel keys
      IO.ofExcept (← IO.wait keys)
  finally restoreTerminal ()

end LeanPi.Terminal
