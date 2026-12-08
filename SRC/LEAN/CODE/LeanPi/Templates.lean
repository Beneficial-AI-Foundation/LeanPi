import CODE.LeanPi.Skills

namespace LeanPi.Templates
open Lean System

structure Template where
  name : String
  description : String
  hint : String
  body : String
  path : FilePath
  deriving Inhabited

def load (paths : Array FilePath) : IO (Array Template × Array String) := do
  let mut templates := #[]
  let mut warnings := #[]
  for path in paths do
    try
      let doc ← Frontmatter.parse (← IO.FS.readFile path)
      let name := (path.fileName.getD "" |>.dropEnd 3).toString
      let description := (doc.fields.getObjValAs? String "description").toOption.filter (!·.isEmpty)
      let description := description.getD <| match (doc.body.splitOn "\n").find? (!·.trimAscii.isEmpty) with
        | some line => if line.length > 60 then (line.take 60).toString ++ "..." else line
        | none => ""
      let hint := (doc.fields.getObjValAs? String "argument-hint").toOption.getD ""
      if let some winner := templates.find? (fun t : Template => t.name == name) then
        warnings := warnings.push s!"{path}: prompt name \"{name}\" collides with {winner.path}"
      else
        templates := templates.push { name, description, hint, body := doc.body, path }
    catch error =>
      warnings := warnings.push s!"{path}: {error}"
  return (templates, warnings)

private def quoted (quote : Char) : List Char → List Char → Option (List Char × List Char)
  | '\\' :: c :: rest, chars =>
    if c == quote then quoted quote rest (c :: chars)
    else quoted quote (c :: rest) ('\\' :: chars)
  | c :: rest, chars =>
    if c == quote then some (chars, rest) else quoted quote rest (c :: chars)
  | [], _ => none

private partial def parseArgs (text : List Char) (argument : Option (List Char))
    (args : Array String) : Array String :=
  let push := fun args => argument.elim args (fun chars => args.push (String.ofList chars.reverse))
  match text with
  | [] => push args
  | c :: rest =>
    if c.isWhitespace then parseArgs rest none (push args)
    else if argument.isNone && (c == '"' || c == '\'') then
      match quoted c rest [] with
      | some (chars, rest) => parseArgs rest (some chars) args
      | none => parseArgs rest (some [c]) args
    else parseArgs rest (some (c :: argument.getD [])) args

def arguments (text : String) : Array String :=
  parseArgs text.toList none #[]

private def value (args : Array String) (target : String) : Option String :=
  if target == "@" || target == "ARGUMENTS" then some (String.intercalate " " args.toList)
  else target.toNat?.map (fun n => if n == 0 then "" else args[n - 1]?.getD "")

private def braced (args : Array String) (token : String) : Option String := do
  if let target :: defaultValue :: rest := token.splitOn ":-" then
    let value ← value args target
    return if value.isEmpty then String.intercalate ":-" (defaultValue :: rest) else value
  let parts := token.splitOn ":"
  let "@" :: start :: tail := parts | none
  let start ← (· - 1) <$> start.toNat?
  let stop ← match tail with
    | [] => some args.size
    | [length] => (start + ·) <$> length.toNat?
    | _ => none
  return String.intercalate " " (args.extract start stop).toList

private def placeholder (args : Array String) (chars : List Char) : Option (String × List Char) :=
  match chars with
  | '{' :: rest => do
    let (token, suffix) := rest.span (· != '}')
    let _ :: suffix := suffix | none
    let content ← braced args (String.ofList token)
    return (content, suffix)
  | '@' :: rest => some (String.intercalate " " args.toList, rest)
  | 'A' :: 'R' :: 'G' :: 'U' :: 'M' :: 'E' :: 'N' :: 'T' :: 'S' :: rest =>
    some (String.intercalate " " args.toList, rest)
  | _ => do
    let (digits, rest) := chars.span Char.isDigit
    let content ← value args (String.ofList digits)
    return (content, rest)

def substitute (body : String) (args : Array String) : String := Id.run do
  let mut chars := body.toList
  let mut output := ""
  while let c :: rest := chars do
    if let some (value, suffix) := if c == '$' then placeholder args rest else none then
      output := output ++ value
      chars := suffix
    else
      output := output.push c
      chars := rest
  return output

def expand (templates : Array Template) (text : String) : String := Id.run do
  unless text.startsWith "/" do return text
  let name := ((text.drop 1).takeWhile (fun c : Char => !c.isWhitespace)).toString
  let some template := templates.find? (·.name == name) | return text
  return substitute template.body (arguments (text.drop (1 + name.length)).toString)

structure Catalog where
  paths : Resources.Paths
  skills : Array Skills.Skill
  templates : Array Template
  warnings : Array String
  deriving Inhabited

def discover (dir cwd : FilePath) (settings : Settings.Config) (usePackages : Bool := true) : IO Catalog := do
  let paths ← Resources.discover dir cwd settings usePackages
  let (skills, skillWarnings) ← Skills.load paths.skills
  let (templates, templateWarnings) ← load paths.prompts
  return { paths, skills, templates, warnings := paths.warnings ++ skillWarnings ++ templateWarnings }

def Catalog.expand (catalog : Catalog) (text : String) : IO String :=
  return Templates.expand catalog.templates (← Skills.expand catalog.skills text)

end LeanPi.Templates
