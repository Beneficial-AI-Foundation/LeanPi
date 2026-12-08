import CODE.LeanPi.Tui.View

namespace LeanPi.Tui

structure Completion where
  menu : Menu
  start : Nat
  file : Bool

private def atToken (text : List Char) : List Char := Id.run do
  let mut quoted := false
  let mut token := []
  for c in text do
    if c == '"' then quoted := !quoted
    token := if !quoted && c.isWhitespace then [] else c :: token
  return token.reverse

private def files (cwd : System.FilePath) (raw : String) : IO (Array Choice) := do
  let quoted := raw.startsWith "\""
  let raw := if quoted then (raw.drop 1).toString else raw
  let pieces := raw.splitOn "/"
  let name := pieces.getLast?.getD ""
  let dirName := (raw.dropEnd name.length).toString
  let home ← IO.getEnv "HOME"
  let dir : System.FilePath :=
    if dirName.startsWith "~/" then ⟨home.getD "." ++ (dirName.drop 1).toString⟩
    else if dirName.startsWith "/" then ⟨dirName⟩
    else cwd / dirName
  let entries ← try dir.readDir catch _ => return #[]
  let matching := (entries.filter fun e =>
    e.fileName.toLower.startsWith name.toLower &&
    (!e.fileName.startsWith "." || name.startsWith ".") &&
    e.fileName.toList.all (fun c => c >= ' ' && c != '\x7f' && c != '"')
    ).qsort (fun a b => a.fileName.toLower < b.fileName.toLower)
  let mut found := #[]
  for entry in matching.extract 0 50 do
    let directory ← (dir / entry.fileName).isDir
    let label := entry.fileName ++ (if directory then "/" else "")
    let path := dirName ++ label
    let quotes := quoted || path.toList.any Char.isWhitespace
    let id := (if quotes then "@\"" ++ path ++ "\"" else "@" ++ path) ++ (if directory then "" else " ")
    found := found.push { id, label }
  return found

def complete (editor : Editor) (cwd : System.FilePath) (commands : Array Choice) :
    IO (Option Completion) := do
  let text := (editor.text.extract 0 editor.cursor).toList
  let value := String.ofList text
  if value.startsWith "/" && !text.any Char.isWhitespace then
    let choices := commands.filter (·.id.startsWith value.toLower)
    if choices.isEmpty then return none
    return some { menu := { title := "Commands", choices }, start := 0, file := false }
  let token := atToken text
  if let '@' :: raw := token then
    let choices ← files cwd (String.ofList raw)
    if choices.isEmpty then return none
    return some {
      menu := { title := "Files", choices }, start := editor.cursor - token.length, file := true }
  return none

def Completion.apply (completion : Completion) (choice : Choice) (editor : Editor) : Editor :=
  let id := if completion.file then choice.id else choice.id ++ " "
  let editor := editor.replace completion.start editor.cursor id.toList.toArray
  if completion.file && id.endsWith "/\"" then { editor with cursor := editor.cursor - 1 } else editor

end LeanPi.Tui
