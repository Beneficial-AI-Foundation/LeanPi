import LeanPi.Settings

namespace LeanPi.Resources
open Lean System

def readJson (path : FilePath) : IO Json := do
  let some text ← Settings.readOptional path | return Json.mkObj []
  IO.ofExcept (Json.parse text)

@[extern "leanpi_private_config_file"]
private opaque createPrivate (path : @& String) : IO Unit

private def editJson (path : FilePath) (update : Json → List (String × Json)) : IO Unit := do
  if let some parent := path.parent then IO.FS.createDirAll parent
  let lock := FilePath.mk (path.toString ++ ".lock")
  try IO.FS.createDir lock catch _ =>
    throw (IO.userError s!"Could not lock {path.fileName.getD "settings"}")
  let staging := lock / "update.json"
  try
    let json ← readJson path
    let entries ← IO.ofExcept json.getObj?
    let changes := update json
    let entries := entries.toList.filter (fun (key, _) => (changes.lookup key).isNone)
    createPrivate staging.toString
    IO.FS.writeFile staging ((Json.mkObj (changes ++ entries)).pretty ++ "\n")
    IO.FS.rename staging path
  finally
    if ← staging.pathExists then IO.FS.removeFile staging
    IO.FS.removeDir lock

def updateJson (path : FilePath) (changes : List (String × Json)) : IO Unit :=
  editJson path (fun _ => changes)

def updateJsonField (path : FilePath) (object key : String) (value : Json) : IO Unit :=
  editJson path fun json =>
    let current := ((json.getObjVal? object).toOption.getD .null).getObj?.toOption
    let current := current.map (·.toList.filter (·.1 != key)) |>.getD []
    [(object, Json.mkObj ((key, value) :: current))]

def ancestors (cwd : FilePath) : List FilePath := Id.run do
  let mut path := some cwd
  let mut result := []
  while let some dir := path do
    result := dir :: result
    path := dir.parent.filter (· != dir)
  return result.reverse

private def normal (path : FilePath) : FilePath := Id.run do
  let mut parts := []
  for component in path.components do
    if component == ".." then parts := parts.drop 1
    else unless ["", "."].contains component do parts := component :: parts
  return ⟨(if path.isAbsolute then "/" else "") ++ String.intercalate "/" parts.reverse⟩

private def resolve (base home : FilePath) (entry : String) : FilePath :=
  let entry := entry.trimAscii.toString
  normal (if entry == "~" then home else if entry.startsWith "~/" then home / (entry.drop 2).toString
    else base / entry)

private def relative (base path : FilePath) : String :=
  let rec diff : List String → List String → List String
    | a :: as, b :: bs => if a == b then diff as bs else List.replicate (as.length + 1) ".." ++ b :: bs
    | as, bs => List.replicate as.length ".." ++ bs
  String.intercalate "/" (diff base.components path.components)

private def file (path : FilePath) : IO Bool := do
  return (← path.metadata.toBaseIO).toOption.any (·.type == .file)

private def entries (dir : FilePath) : IO (Array IO.FS.DirEntry) :=
  try return (← dir.readDir).qsort (fun a b => a.fileName < b.fileName) catch _ => pure #[]

@[extern "leanpi_match_component"]
private opaque matchComponent (pattern name : @& String) : Bool

private def globParts : List String → List String → Bool
  | [], names => names.isEmpty
  | "**" :: patterns, [] => globParts patterns []
  | "**" :: patterns, name :: names =>
    globParts patterns (name :: names) || (!name.startsWith "." && globParts ("**" :: patterns) names)
  | pattern :: patterns, name :: names => matchComponent pattern name && globParts patterns names
  | _ :: _, [] => false
termination_by ps ns => ps.length + ns.length

private def glob (pattern path : String) : Bool :=
  globParts (pattern.splitOn "/") (path.splitOn "/")

private def ignoreRules (dir : FilePath) : IO (Array String) := do
  let mut rules := #[]
  for name in [".gitignore", ".ignore", ".fdignore"] do
    if let some text ← (try Settings.readOptional (dir / name) catch _ => pure none) then
      rules := rules ++ (text.splitOn "\n").toArray.map (·.trimAsciiEnd.toString)
  return rules

private def ignored (rules : Array (FilePath × Array String)) (path : FilePath) (dir : Bool) : Bool := Id.run do
  let mut skip := false
  for (base, patterns) in rules do
    let rel := relative base path
    for pattern in patterns do
      unless pattern.isEmpty || pattern.startsWith "#" do
        let negated := pattern.startsWith "!"
        let pattern := if negated then (pattern.drop 1).toString else pattern
        if !pattern.endsWith "/" || dir then
          let pattern := if pattern.endsWith "/" then (pattern.dropEnd 1).toString else pattern
          let matchesPath := if pattern.startsWith "/" then glob (pattern.drop 1).toString rel
            else if pattern.contains '/' then glob pattern rel
            else matchComponent pattern (path.fileName.getD "")
          if matchesPath then skip := !negated
  return skip

private inductive Kind where
  | skills | prompts | themes
  deriving BEq

private def Kind.key : Kind → String
  | .skills => "skills" | .prompts => "prompts" | .themes => "themes"

private def Kind.suffix : Kind → String
  | .themes => ".json" | _ => ".md"

private partial def collect (kind : Kind) (dir : FilePath) (recursive agents : Bool)
    (parents : Array FilePath := #[]) (rules : Array (FilePath × Array String) := #[]) :
    IO (Array FilePath) := do
  let some real ← (try some <$> IO.FS.realPath dir catch _ => pure none) | return #[]
  if parents.contains real then return #[]
  let rules := rules.push (dir, ← ignoreRules dir)
  let declared := dir / "SKILL.md"
  if kind == .skills && !(ignored rules declared false) && (← file declared) then return #[declared]
  let mut paths := #[]
  for entry in ← entries dir do
    unless entry.fileName.startsWith "." || entry.fileName == "node_modules" do
      let isDir ← entry.path.isDir
      unless ignored rules entry.path isDir do
        if isDir && recursive then
          paths := paths ++ (← collect kind entry.path recursive agents (parents.push real) rules)
        else if !isDir && (kind != .skills || (parents.isEmpty != agents)) &&
            entry.fileName.endsWith kind.suffix && (← file entry.path) then
          paths := paths.push entry.path
  return paths

private def collectPath (kind : Kind) (path : FilePath) : IO (Array FilePath) := do
  if ← path.isDir then return ← collect kind path true false
  if path.toString.endsWith kind.suffix && (← file path) then return #[path]
  return #[]

private def modifier (pattern : String) : Bool :=
  ["+", "-", "!"].any (fun marker : String => pattern.startsWith marker)

private def wildcard (pattern : String) : Bool :=
  pattern.contains '*' || pattern.contains '?'

private def matchesPath (base home path : FilePath) (pattern : String) (exact : Bool) : Bool :=
  let pattern := if pattern.startsWith "./" then (pattern.drop 2).toString else pattern
  let paths := if path.fileName == some "SKILL.md" then path :: path.parent.toList else [path]
  paths.any fun candidate =>
    if exact then resolve base home pattern == candidate
    else
      let pattern := if pattern.startsWith "~/" then (home / (pattern.drop 2).toString).toString else pattern
      [relative base candidate, candidate.toString, candidate.fileName.getD ""].any (glob pattern)

private def enabled (base home path : FilePath) (patterns : Array String) : Bool :=
  let included := patterns.filter (!modifier ·)
  let flagged (flag : String) (exact : Bool) :=
    patterns.any fun pattern =>
      pattern.startsWith flag && matchesPath base home path (pattern.drop 1).toString exact
  !flagged "-" true && (flagged "+" true ||
    (!flagged "!" false && (included.isEmpty || included.any (matchesPath base home path · false))))

private def strings (settings : Json) (key : String) : Array String :=
  (settings.getObjValAs? (Array String) key).toOption.getD #[]

private partial def expandGlob (dir : FilePath) (parts : List String) : IO (Array FilePath) := do
  let pattern :: rest := parts | return #[dir]
  if !wildcard pattern then return ← expandGlob (dir / pattern) rest
  let mut paths ← if pattern == "**" && !rest.isEmpty then expandGlob dir rest else pure #[]
  for entry in ← entries dir do
    if !entry.fileName.startsWith "." && (pattern == "**" || matchComponent pattern entry.fileName) then
      if rest.isEmpty then paths := paths.push entry.path
      if (← entry.path.symlinkMetadata.toBaseIO).toOption.any (·.type == .dir) then
        if pattern == "**" then
          paths := paths ++ (← expandGlob entry.path parts)
        else unless rest.isEmpty do
          paths := paths ++ (← expandGlob entry.path rest)
  return paths

private def packageFiles (path home : FilePath) (kind : Kind) (filter : Json)
    (delta : Option Json) : IO (Array FilePath) := do
  let manifest ← try readJson (path / "package.json") catch _ => pure .null
  let key := kind.key
  let pi := (manifest.getObjVal? "pi").toOption.getD .null
  let declared := (pi.getObjValAs? (Array String) key).toOption
  let paths ← match declared with
    | none => do
      if filter.getStr?.isOk &&
          ["skills", "prompts", "themes", "extensions"].any (fun field => (pi.getObjVal? field).isOk) then
        return #[]
      collect kind (path / key) true false
    | some entries => do
      let mut paths := #[]
      for entry in entries do
        unless modifier entry do
          let roots ← if wildcard entry then expandGlob path (entry.splitOn "/") else pure #[resolve path home entry]
          for root in roots do paths := paths ++ (← collectPath kind root)
      pure (paths.filter fun file => enabled path home file (entries.filter modifier))
  let selected (file : FilePath) :=
    match filter.getObjValAs? (Array String) key with
    | .ok filters => !filters.isEmpty && enabled path home file filters
    | .error _ => true
  let deltaPatterns := delta.map (strings · key)
  return paths.filter fun file =>
    let override := (deltaPatterns.getD #[]).foldl (fun decision pattern =>
      let exact := pattern.startsWith "+" || pattern.startsWith "-"
      let target := if modifier pattern then (pattern.drop 1).toString else pattern
      if matchesPath path home file target exact then some (!pattern.startsWith "-" && !pattern.startsWith "!")
      else decision) (none : Option Bool)
    override.getD (deltaPatterns.isNone || (filter.getObjValAs? Bool "autoload").toOption != some false) &&
      (override.isSome || selected file)

private def npmName (spec : String) : String :=
  let name := String.intercalate "@" ((spec.splitOn "@").take (if spec.startsWith "@" then 2 else 1))
  name.trimAscii.toString

private def gitIdentity (source : String) : Option String := do
  let source := if source.startsWith "git:" then (source.drop 4).toString else source
  let url ← (source.splitOn "://")[1]?.or (if source.startsWith "git@" then
    some (source.replace ":" "/") else if source.startsWith "github.com/" then some source else none)
  let host :: parts := url.splitOn "/" | none
  if parts.length < 2 then none else do
    let host := (host.splitOn "@").getLast?.getD host
    let rest := ((String.intercalate "/" parts).splitOn "@").head!
    let rest := if rest.endsWith ".git" then (rest.dropEnd 4).toString else rest
    return host ++ "/" ++ rest

private structure Package where
  identity : String
  root : FilePath
  filter : Json
  user : Bool
  delta : Option Json := none

private def npmRoot : IO (Option FilePath) := do
  try
    let result ← IO.Process.output { cmd := "npm", args := #["root", "-g"] }
    return if result.exitCode == 0 then some ⟨result.stdout.trimAscii.toString⟩ else none
  catch _ => return none

private def packages (dir project home : FilePath) (global projectSettings : Json) : IO (Array Package × Bool) := do
  let mut sources : Array Package := #[]
  let mut legacy : Option (Option FilePath) := none
  for (base, settings, user) in [(project, projectSettings, false), (dir, global, true)] do
    for entry in (settings.getObjValAs? (Array Json) "packages").toOption.getD #[] do
      if let some source := entry.getStr?.toOption.or (entry.getObjValAs? String "source").toOption then
        let (identity, root) ← if source.startsWith "npm:" then do
          let name := npmName (source.drop 4).toString
          let root := base / "npm" / "node_modules" / name
          if !(← root.pathExists) && user then
            if legacy.isNone then legacy := some (← npmRoot)
            pure ("npm:" ++ name, (legacy.join.map (· / name)).getD root)
          else pure ("npm:" ++ name, root)
        else if let some name := gitIdentity source then pure ("git:" ++ name, base / "git" / name)
        else
          let root := resolve base home source
          pure (root.toString, root)
        sources := sources.push { identity, root, filter := entry, user }
  let mut installed := #[]
  let mut seen : Array String := #[]
  let mut skipped := false
  for pkg in sources do
    unless seen.contains pkg.identity do
      seen := seen.push pkg.identity
      let pkg := if (pkg.filter.getObjValAs? Bool "autoload").toOption == some false then
          let base := (sources.find? fun other => !pkg.user && other.user && other.identity == pkg.identity).getD pkg
          { base with delta := some pkg.filter }
        else pkg
      if ← pkg.root.isDir then installed := installed.push pkg
      else skipped := true
  return (installed, skipped)

private def projectAgentDirs (cwd home : FilePath) : IO (Array FilePath) := do
  let mut dirs := #[]
  for ancestor in ancestors cwd do
    if ancestor != home then dirs := dirs.push (ancestor / ".agents")
    if ← (ancestor / ".git").pathExists then break
  return dirs

private def projectTrust (dir cwd : FilePath) (settings : Json) : IO (Option Bool) := do
  let trust ← try readJson (dir / "trust.json") catch _ => pure .null
  for path in ancestors cwd do
    if let .ok decision := trust.getObjValAs? Bool path.toString then return some decision
  return match (settings.getObjValAs? String "defaultProjectTrust").toOption with
    | some "always" => some true
    | some "never" => some false
    | _ => none

private def needsTrust (cwd home : FilePath) : IO Bool := do
  let project := cwd / ".pi"
  for key in ["skills", "prompts", "themes", "extensions"] do
    if ← (project / key).pathExists then return true
  let settings ← try readJson (project / "settings.json") catch _ => pure .null
  if ["skills", "prompts", "themes", "packages", "extensions"].any (fun key => (settings.getObjVal? key).isOk) then
    return true
  (← projectAgentDirs cwd home).anyM fun base => (base / "skills").pathExists

structure SourceInfo where
  path : FilePath
  source : String
  scope : String
  baseDir : Option FilePath := none

def SourceInfo.toJson (info : SourceInfo) : Json :=
  Json.mkObj ([("path", Lean.toJson info.path.toString), ("source", Lean.toJson info.source),
    ("scope", Lean.toJson info.scope),
    ("origin", Lean.toJson (if info.baseDir.isSome then "package" else "top-level"))] ++
    info.baseDir.toList.map fun dir => ("baseDir", Lean.toJson dir.toString))

structure Paths where
  dir : FilePath := ""
  cwd : FilePath := ""
  skills : Array FilePath := #[]
  prompts : Array FilePath := #[]
  themes : Array FilePath := #[]
  sourceInfo : Std.HashMap FilePath SourceInfo := {}
  global : Json := Json.mkObj []
  project : Json := Json.mkObj []
  askToTrust : Bool := false
  warnings : Array String := #[]
  deriving Inhabited

private def localPaths (kind : Kind) (base home : FilePath) (settings : Json) :
    IO (Array (FilePath × Bool)) := do
  let entries := strings settings kind.key
  let patterns := entries.filter fun entry => modifier entry || wildcard entry
  let mut paths := #[]
  for entry in entries do
    unless modifier entry || wildcard entry do
      paths := paths ++ (← collectPath kind (resolve base home entry))
  return paths.map fun path => (path, enabled base home path patterns)

private def defaultPaths (kind : Kind) (base home : FilePath) (settings : Json)
    (agents : Bool := false) : IO (Array (FilePath × Bool)) := do
  let paths ← collect kind (base / kind.key) (kind == .skills) agents
  return paths.map fun path => (path, enabled base home path ((strings settings kind.key).filter modifier))

private def paths (kind : Kind) (dir cwd home : FilePath) (global projectSettings : Json) (trusted : Bool)
    (installed : Array Package) : IO (Array SourceInfo) := do
  let project := cwd / ".pi"
  let mark (found : Array (FilePath × Bool)) (source scope : String) : Array (SourceInfo × Bool) :=
    found.map fun (path, enabled) => ({ path, source, scope }, enabled)
  let mut paths : Array (SourceInfo × Bool) := #[]
  if trusted then
    paths := mark (← localPaths kind project home projectSettings) "local" "project" ++
      mark (← defaultPaths kind project home projectSettings) "auto" "project"
    if kind == .skills then
      for base in ← projectAgentDirs cwd home do
        paths := paths ++ mark (← defaultPaths kind base home projectSettings true) "auto" "project"
  paths := paths ++ mark (← localPaths kind dir home global) "local" "user" ++
    mark (← defaultPaths kind dir home global) "auto" "user"
  if kind == .skills then paths := paths ++ mark (← defaultPaths kind (home / ".agents") home global true) "auto" "user"
  for pkg in installed do
    let source := pkg.filter.getStr?.toOption.or (pkg.filter.getObjValAs? String "source").toOption
    let scope := if pkg.user then "user" else "project"
    paths := paths ++ (← packageFiles pkg.root home kind pkg.filter pkg.delta).map fun path =>
      ({ path, source := source.getD pkg.identity, scope, baseDir := some pkg.root }, true)
  let mut distinct := #[]
  let mut seen : Std.HashSet FilePath := {}
  for (info, enabled) in paths do
    let real ← try IO.FS.realPath info.path catch _ => pure info.path
    unless seen.contains real do
      seen := seen.insert real
      if enabled then distinct := distinct.push info
  return distinct

def discover (dir cwd : FilePath) (trustOverride : Option Bool := none)
    (packagesEnabled : Bool := true) : IO Paths := do
  let processDir ← IO.currentDir
  let cwd ← try IO.FS.realPath cwd catch _ => pure (normal (processDir / cwd))
  let dir := normal (processDir / dir)
  let home ← try IO.FS.realPath ⟨(← IO.getEnv "HOME").getD "."⟩ catch _ => pure "."
  let global ← try readJson (dir / "settings.json") catch _ => pure .null
  let project := cwd / ".pi"
  let decision ← if trustOverride.isSome then pure trustOverride else projectTrust dir cwd global
  let trusted := decision.getD false
  let askToTrust ← if decision.isNone then needsTrust cwd home else pure false
  let projectSettings ← if trusted then (try readJson (project / "settings.json") catch _ => pure .null) else pure .null
  let (installed, skipped) ← if packagesEnabled then packages dir project home global projectSettings else pure (#[], false)
  let packageExtensions ← installed.anyM fun pkg => do
    let manifest ← try readJson (pkg.root / "package.json") catch _ => pure .null
    let pi := (manifest.getObjVal? "pi").toOption.getD .null
    return !(strings pi "extensions").isEmpty || (← (pkg.root / "extensions").isDir)
  let warnings := if skipped || [global, projectSettings].any (fun settings =>
      (strings settings "extensions").any (fun setting => !setting.startsWith "-" && !setting.startsWith "!")) ||
      (← (dir / "extensions").isDir) || (trusted && (← (project / "extensions").isDir)) ||
      packageExtensions then
    #["Skipped executable Pi extensions and unavailable packages."] else #[]
  let skills ← paths .skills dir cwd home global projectSettings trusted installed
  let prompts ← paths .prompts dir cwd home global projectSettings trusted installed
  let themes ← paths .themes dir cwd home global projectSettings trusted installed
  let info := (skills ++ prompts).foldl (fun index item => index.insert item.path item)
    ({} : Std.HashMap FilePath SourceInfo)
  return {
    dir, cwd, global, project := projectSettings, warnings, askToTrust
    skills := skills.map (·.path), prompts := prompts.map (·.path), themes := themes.map (·.path)
    sourceInfo := info }

def Paths.setting [FromJson α] (paths : Paths) (key : String) : Option α :=
  (paths.project.getObjValAs? α key).toOption.or (paths.global.getObjValAs? α key).toOption

end LeanPi.Resources
