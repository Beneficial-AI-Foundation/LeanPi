import LeanPi.Settings

namespace LeanPi.PackageSource
open Lean System

def powerline : String := "npm:pi-powerline-footer"

structure Git where
  repo : String
  path : String
  ref : Option String

inductive Source where
  | npm (spec name : String) (version : Option String)
  | git (git : Git)
  | local (path : String)

def entries (settings : Json) : Array Json :=
  (settings.getObjValAs? (Array Json) "packages").toOption.getD #[]

def entrySource (entry : Json) : Option String :=
  entry.getStr?.toOption.or (entry.getObjValAs? String "source").toOption

def validPart (part : String) : Bool :=
  !part.isEmpty && part != "." && part != ".." &&
    !(part.toList.any fun c => c == '\\' || c == '\x00' || c.isWhitespace) &&
    !(["%2e", "%2f", "%5c", "%00"].any fun escape => (part.toLower.splitOn escape).length > 1)

def validNpmName (name : String) : Bool :=
  let valid (s : String) := validPart s && s.toList.all (fun c => c.isAlphanum || "-_.".contains c)
    && !s.startsWith "-"
  match name.splitOn "/" with
  | [name] => valid name
  | [scope, name] => scope.startsWith "@" && valid (scope.drop 1).toString && valid name
  | _ => false

private def validRevision (ref : String) : Bool :=
  let invalidChar (c : Char) :=
    let n := c.toNat
    n ≤ 32 || (127 ≤ n && n ≤ 160) || (0x2000 ≤ n && n ≤ 0x200A) ||
      [0x1680, 0x2028, 0x2029, 0x202F, 0x205F, 0x3000].contains n || ":^~?*[\\".contains c
  !ref.isEmpty && !ref.startsWith "-" && !ref.startsWith "+" && ref != "@" &&
    !["..", "@{"].any (fun marker => (ref.splitOn marker).length > 1) &&
    !ref.toList.any invalidChar &&
    (ref.splitOn "/").all (fun part => !part.isEmpty && !part.startsWith "." && !part.endsWith ".lock") &&
    !ref.endsWith "."

private def gitSource (source : String) : Option Git := do
  let prefixed := source.startsWith "git:" && !source.startsWith "git://"
  let url := if prefixed then (source.drop 4).trimAsciiStart.toString else source
  let (origin, host, tail) ← match url.splitOn "://" with
    | [scheme, address] => do
      if scheme == "file" then
        guard (address.startsWith "/" && !address.startsWith "//")
        some ("file://", "file", (address.drop 1).toString)
      else
        guard (["https", "http", "ssh", "git"].contains scheme)
        let authority :: rest := address.splitOn "/" | none
        let hostname := (((authority.splitOn "@").getLast!).splitOn ":").head!
        some (scheme ++ "://" ++ authority ++ "/", hostname.toLower, String.intercalate "/" rest)
    | _ => do
      guard prefixed
      if url.startsWith "git@" then
        let [authority, tail] := url.splitOn ":" | none
        some (authority ++ ":", (authority.drop 4).toString, tail)
      else
        let host :: rest := url.splitOn "/" | none
        guard (host.contains '.' || host == "localhost")
        some ("https://" ++ host ++ "/", host.toLower, String.intercalate "/" rest)
  let parts := tail.splitOn "@"
  let repoPath := if parts.length > 1 then parts.head! else parts.head!.trimAsciiEnd.toString
  let ref := if parts.length > 1 then some (String.intercalate "@" (parts.drop 1)) else none
  let repo := origin ++ (if origin == "file://" then "/" else "") ++ repoPath
  let path := if repoPath.endsWith ".git" then (repoPath.dropEnd 4).toString else repoPath
  let components := path.splitOn "/"
  guard (validPart host && components.length >= 2 && components.all validPart)
  guard (ref.all validRevision)
  return { repo, path := host ++ "/" ++ path, ref }

def parse (source : String) : Except String Source := do
  let value := source.trimAscii.toString
  if value.isEmpty || value.contains '\x00' then throw "Invalid empty package source"
  if value.startsWith "npm:" then
    let spec := (value.drop 4).trimAscii.toString
    if spec.isEmpty || spec.startsWith "-" then throw s!"Invalid npm package spec: {spec}"
    let parts := spec.splitOn "@"
    let count := if spec.startsWith "@" then 2 else 1
    let name := String.intercalate "@" (parts.take count)
    return .npm spec name (if parts.length > count then some (String.intercalate "@" (parts.drop count)) else none)
  if let some git := gitSource source.trimAsciiStart.toString then return .git git
  if ["git:", "http:", "https:", "ssh:", "file:"].any (value.startsWith ·) then
    throw s!"Invalid git package source: {source}"
  return .local value

def archivePath (spec : String) : Option String :=
  if spec.startsWith "file:" then some (spec.drop 5).toString
  else if spec.endsWith ".tgz" || spec.endsWith ".tar.gz" then some spec
  else none

-- npm records a local archive as a file dependency under its manifest name.
def installedNpmName (readJson : FilePath → IO Json) (base cwd : FilePath)
    (spec name : String) : IO (Option String) := do
  let some archive := archivePath spec | return if validNpmName name then some name else none
  let npm := base / "npm"
  let manifest ← try readJson (npm / "package.json") catch _ => pure .null
  let fields := ((manifest.getObjVal? "dependencies").bind Json.getObj?).toOption
  let path ← Tools.absolutePath cwd archive
  for (name, value) in fields.map (·.toList) |>.getD [] do
    if validNpmName name then
      if let some archive := value.getStr?.toOption.bind archivePath then
        if (← Tools.absolutePath npm archive) == path then return some name
  return none

end LeanPi.PackageSource
