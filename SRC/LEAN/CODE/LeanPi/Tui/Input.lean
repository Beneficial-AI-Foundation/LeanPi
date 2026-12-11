import CODE.LeanPi.Compat
import CODE.LeanPi.Tui.Renderer

namespace LeanPi.Tui
namespace Input

open Renderer (esc)

inductive Key where
  | press (name : String) (text : String := "")
  | paste (text : String)
  | kitty
  | eof
  deriving Inhabited, Repr, BEq

@[extern "leanpi_terminal_catch_signals"] private opaque catchSignals : Unit → IO Unit
@[extern "leanpi_terminal_restore_signals"] private opaque restoreSignals : Unit → IO Unit
@[extern "leanpi_terminal_save"] private opaque saveTerminal : Unit → IO Unit
@[extern "leanpi_terminal_restore"] private opaque restoreTerminal : Unit → IO Unit
@[extern "leanpi_terminal_read_byte"] private opaque readByte (timeout : UInt32) : IO UInt32
@[extern "leanpi_tui_watch_resize"] private opaque watchResize : Unit → IO Unit
@[extern "leanpi_tui_unwatch_resize"] private opaque unwatchResize : Unit → IO Unit
@[extern "leanpi_tui_geometry"] private opaque geometry (force : Bool) : BaseIO UInt32

def size (force : Bool) : BaseIO (Option (Nat × Nat)) := do
  let packed := (← geometry force).toNat
  let columns := packed % 65536
  let rows := packed / 65536
  return if columns == 0 || rows == 0 then none else some (columns, rows)

def write (stdout : IO.FS.Stream) (text : String) : IO Unit := do
  unless text.isEmpty do
    stdout.putStr text
    stdout.flush

def withScreen (action : IO.FS.Stream → (Bool → IO Unit) → IO α) : IO α := do
  let stdout ← IO.getStdout
  unless (← (← IO.getStdin).isTty) && (← stdout.isTty) do
    throw (IO.userError "Interactive mode requires a terminal. Use leanpi -p for print mode.")
  catchSignals ()
  try
    saveTerminal ()
    try
      let code ← IO.Process.spawn {
        cmd := (if System.Platform.isOSX then "/bin/stty" else "/usr/bin/stty"), args := #["raw", "-echo", "opost"],
        stdin := .inherit, stdout := .null, stderr := .null, inheritEnv := false
      } >>= (·.wait)
      unless code == 0 do throw (IO.userError "Could not enter raw terminal mode")
      let disableKeyboard ← IO.mkRef ""
      let enableKeyboard (kitty : Bool) : IO Unit := do
        let disable := if kitty then esc ++ "<u" else esc ++ ">4;0m"
        let enable := if kitty then esc ++ ">1u" else esc ++ ">4;2m"
        let previous ← disableKeyboard.swap disable
        write stdout (previous ++ enable)
      watchResize ()
      try
        write stdout (esc ++ "?1049h" ++ esc ++ "?2004h" ++ esc ++ "?u")
        action stdout enableKeyboard
      finally
        try write stdout (Renderer.syncEnd ++ (← disableKeyboard.get) ++ esc ++
            "?2004l" ++ esc ++ "0m" ++ esc ++ "?25h" ++ esc ++ "?1049l")
        finally unwatchResize ()
    finally restoreTerminal ()
  finally restoreSignals ()

private def special (code : Nat) : Option String :=
  match code with
  | 9 => some "tab"
  | 13 => some "enter"
  | 27 => some "escape"
  | 32 => some "space"
  | 127 | 8 => some "backspace"
  | 57348 => some "insert"
  | 57349 => some "delete"
  | 57350 => some "left"
  | 57351 => some "right"
  | 57352 => some "up"
  | 57353 => some "down"
  | 57354 => some "pageup"
  | 57355 => some "pagedown"
  | 57356 => some "home"
  | 57357 => some "end"
  | n => if n >= 57364 && n <= 57375 then some s!"f{n - 57363}" else none

private def modifiers (value : Nat) : String :=
  let flags := value - 1
  (if flags / 4 % 2 == 1 then "ctrl+" else "") ++
  (if flags / 2 % 2 == 1 then "alt+" else "") ++
  (if flags % 2 == 1 then "shift+" else "") ++
  (if flags / 8 % 2 == 1 then "super+" else "")

private def character (value : Nat) (mods : Nat) : Key :=
  let c := Char.ofNat value
  let name := (special value).getD (String.singleton c.toLower)
  let text := if value == 32 || ((special value).isNone && value >= 33 && value != 127) then
    String.singleton c else ""
  let flags := (mods - 1) % 16
  .press (modifiers mods ++ name) (if flags <= 1 then text else "")

private def legacy (code : Nat) : Key :=
  match code with
  | 0 => .press "ctrl+space"
  | 9 | 13 | 27 | 127 | 8 => character code 1
  | n =>
    if n <= 26 then .press ("ctrl+" ++ String.singleton (Char.ofNat (n + 96)))
    else if n <= 31 then
      .press ("ctrl+" ++ String.singleton (Char.ofNat (n + 64)))
    else character n (if 65 <= n && n <= 90 then 2 else 1)

private def sequence (bytes : ByteArray) : Option Key := do
  let chars := (String.fromUTF8Lossy bytes).toList
  let final ← chars.getLast?
  let body := String.ofList (chars.dropLast)
  if final == 'u' && body.startsWith "?" then return .kitty
  let numbers := (body.splitOn ";").map fun part =>
    ((part.splitOn ":").headD "").toNat?.getD 0
  let first := numbers.headD 0
  let mods := numbers[1]?.getD 1
  if final == 'u' && first != 0 then return character first mods
  if final == '~' && first == 27 then return character (numbers[2]?.getD 0) mods
  let name ← match final with
    | 'A' => some "up"
    | 'B' => some "down"
    | 'C' => some "right"
    | 'D' => some "left"
    | 'H' => some "home"
    | 'F' => some "end"
    | 'Z' => return .press "shift+tab"
    | 'P' | 'Q' | 'R' | 'S' =>
      if bytes.size == 1 || numbers.length == 2 && first == 1 then
        some s!"f{final.toNat - 'P'.toNat + 1}" else none
    | '~' => match first with
      | 1 | 7 => some "home"
      | 2 => some "insert"
      | 3 => some "delete"
      | 4 | 8 => some "end"
      | 5 => some "pageup"
      | 6 => some "pagedown"
      | 15 => some "f5"
      | 17 | 18 | 19 | 20 | 21 => some s!"f{first - 11}"
      | 23 | 24 => some s!"f{first - 12}"
      | _ => none
    | _ => none
  return .press (modifiers mods ++ name)

private def pasteEnd : ByteArray := "\x1b[201~".toUTF8

inductive State where
  | normal
  | escape
  | csi (bytes : ByteArray)
  | utf8 (bytes : ByteArray) (left : Nat) (mods : Nat)
  | paste (bytes : ByteArray) (matched : Nat)
  deriving Inhabited

private partial def feed (state : State) (byte : UInt8) : State × Array Key := Id.run do
  let n := byte.toNat
  match state with
  | .paste bytes matched =>
    if byte == pasteEnd[matched]! then
      if matched + 1 == pasteEnd.size then return (.normal, #[.paste (String.fromUTF8Lossy bytes)])
      return (.paste bytes (matched + 1), #[])
    -- A large paste is bounded even if the terminal never sends its closing delimiter.
    let bytes := if bytes.size < 2 * 1024 * 1024 then bytes ++ pasteEnd.extract 0 matched else bytes
    if byte == 27 then return (.paste bytes 1, #[])
    return (.paste (if bytes.size < 2 * 1024 * 1024 then bytes.push byte else bytes) 0, #[])
  | .csi bytes =>
    let bytes := bytes.push byte
    if 64 <= n && n <= 126 then
      if String.fromUTF8Lossy bytes == "200~" then return (.paste ByteArray.empty 0, #[])
      return (.normal, (sequence bytes).toArray)
    if bytes.size >= 64 || n < 32 then return (.normal, #[])
    return (.csi bytes, #[])
  | .utf8 bytes left mods =>
    if n < 128 || n > 191 then
      let (state, keys) := feed .normal byte
      return (state, #[character 0xfffd mods] ++ keys)
    let bytes := bytes.push byte
    if left > 1 then return (.utf8 bytes (left - 1) mods, #[])
    return (.normal, #[character ((String.fromUTF8Lossy bytes).toList.headD '�').toNat mods])
  | .normal | .escape =>
    let alt := match state with | .escape => true | _ => false
    if byte == 27 then return (.escape, if alt then #[.press "escape"] else #[])
    if alt && (byte == 91 || byte == 79) then return (.csi ByteArray.empty, #[])
    let mods := if alt then 3 else 1
    if byte < 128 then
      if alt then
        let .press name _ := legacy n | return (.normal, #[])
        let name := if name.startsWith "ctrl+" then "ctrl+alt+" ++ (name.drop 5).toString else "alt+" ++ name
        return (.normal, #[.press name])
      return (.normal, #[legacy n])
    let left := if n >= 0xc2 && n <= 0xdf then 1
      else if n >= 0xe0 && n <= 0xef then 2
      else if n >= 0xf0 && n <= 0xf4 then 3 else 0
    if left == 0 then return (.normal, #[character 0xfffd mods])
    return (.utf8 (ByteArray.empty.push byte) left mods, #[])

def read (initial : State) : IO (State × Array Key) := do
  let mut state := initial
  let mut keys := #[]
  for i in [:1024] do
    let timeout := match state with
      | .escape => 35
      | _ => if i == 0 then 25 else 0
    let byte ← readByte timeout
    if byte == 257 then return (.normal, keys.push .eof)
    if byte == 256 then
      if let .escape := state then return (.normal, keys.push (.press "escape"))
      break
    let (next, input) := feed state byte.toUInt8
    state := next
    keys := keys ++ input
  return (state, keys)

end Input
end LeanPi.Tui
