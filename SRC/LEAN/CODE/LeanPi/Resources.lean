import CODE.LeanPi.PackageSource
import CODE.LeanPi.Compat.Json

namespace LeanPi.Resources
open Lean System

def readJson (path : FilePath) : IO Json := do
  let some text ← Settings.readOptional path | return Json.mkObj []
  IO.ofExcept (Compat.Json.parse text)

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

def resolve (base : FilePath) (home : Option FilePath) (entry : String) : Option FilePath :=
  let entry := entry.trimAscii.toString
  if entry == "~" then home
  else if entry.startsWith "~/" then home.map fun home => normal (home / (entry.drop 2).toString)
  else some (normal (base / entry))

def relative (base path : FilePath) : String :=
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
  | skills | prompts | themes | extensions
  deriving BEq

private def Kind.key : Kind → String
  | .skills => "skills" | .prompts => "prompts" | .themes => "themes" | .extensions => "extensions"

private def Kind.matches (kind : Kind) (name : String) : Bool :=
  match kind with
  | .extensions => [".ts", ".js", ".mts", ".mjs", ".cts", ".cjs"].any (name.endsWith ·)
  | .themes => name.endsWith ".json"
  | _ => name.endsWith ".md"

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
            kind.matches entry.fileName && (← file entry.path) then
          paths := paths.push entry.path
  return paths

private def extensionEntryPoints (dir : FilePath) (home : Option FilePath) : IO (Array FilePath) := do
  let manifest ← try readJson (dir / "package.json") catch _ => pure .null
  let declared := ((manifest.getObjVal? "pi").bind (·.getObjValAs? (Array String) "extensions")).toOption.getD #[]
  let paths ← (declared.filterMap (resolve dir home)).filterM fun path =>
    if Kind.extensions.matches path.toString then file path else pure false
  unless paths.isEmpty do return paths
  for name in ["index.ts", "index.js"] do
    let path := dir / name
    if ← file path then return #[path]
  return #[]

private def collectExtensions (dir : FilePath) (home : Option FilePath) : IO (Array FilePath) := do
  let direct ← extensionEntryPoints dir home
  unless direct.isEmpty do return direct
  let rules := #[(dir, ← ignoreRules dir)]
  let mut paths := #[]
  for entry in ← entries dir do
    unless entry.fileName.startsWith "." || entry.fileName == "node_modules" do
      let isDir ← entry.path.isDir
      unless ignored rules entry.path isDir do
        if isDir then paths := paths ++ (← extensionEntryPoints entry.path home)
        else if (entry.fileName.endsWith ".ts" || entry.fileName.endsWith ".js") && (← file entry.path) then
          paths := paths.push entry.path
  return paths

private def collectPath (kind : Kind) (path : FilePath) (home : Option FilePath) : IO (Array FilePath) := do
  if ← path.isDir then
    return ← if kind == .extensions then collectExtensions path home else collect kind path true false
  if kind.matches path.toString && (← file path) then return #[path]
  return #[]

private def modifier (pattern : String) : Bool :=
  ["+", "-", "!"].any (fun marker : String => pattern.startsWith marker)

private def wildcard (pattern : String) : Bool :=
  pattern.contains '*' || pattern.contains '?'

private def matchesPath (base : FilePath) (home : Option FilePath) (path : FilePath)
    (pattern : String) (exact : Bool) : Bool :=
  let pattern := if pattern.startsWith "./" then (pattern.drop 2).toString else pattern
  let paths := if path.fileName == some "SKILL.md" then path :: path.parent.toList else [path]
  paths.any fun candidate =>
    if exact then resolve base home pattern == some candidate
    else
      let pattern := if pattern.startsWith "~/" then
          home.map (fun dir => (dir / (pattern.drop 2).toString).toString)
        else some pattern
      pattern.any fun pattern =>
        [relative base candidate, candidate.toString, candidate.fileName.getD ""].any (glob pattern)

private def enabled (base : FilePath) (home : Option FilePath) (path : FilePath) (patterns : Array String) : Bool :=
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

private def selectPackageFiles (path : FilePath) (home : Option FilePath) (key : String)
    (filter : Json) (delta : Option Json) (paths : Array FilePath) : Array FilePath :=
  let selected (file : FilePath) :=
    match filter.getObjValAs? (Array String) key with
    | .ok filters => !filters.isEmpty && enabled path home file filters
    | .error _ => true
  let deltaPatterns := delta.map (strings · key)
  paths.filter fun file =>
    let override := (deltaPatterns.getD #[]).foldl (fun decision pattern =>
      let exact := pattern.startsWith "+" || pattern.startsWith "-"
      let target := if modifier pattern then (pattern.drop 1).toString else pattern
      if matchesPath path home file target exact then some (!pattern.startsWith "-" && !pattern.startsWith "!")
      else decision) (none : Option Bool)
    override.getD (deltaPatterns.isNone || (filter.getObjValAs? Bool "autoload").toOption != some false) &&
      (override.isSome || selected file)

private def packageFiles (path : FilePath) (home : Option FilePath) (kind : Kind) (filter : Json)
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
      collectPath kind (path / key) home
    | some entries => do
      let mut paths := #[]
      for entry in entries do
        unless modifier entry do
          let roots ← if wildcard entry then expandGlob path (entry.splitOn "/") else pure (resolve path home entry).toArray
          for root in roots do paths := paths ++ (← collectPath kind root home)
      pure (paths.filter fun file => enabled path home file (entries.filter modifier))
  return selectPackageFiles path home key filter delta paths

def packageExtensions (path : FilePath) (home : Option FilePath) (entry : Json)
    (delta : Option Json := none) (identity : String := "") : IO (Array FilePath) := do
  if ← file path then return if Kind.extensions.matches path.toString then #[path] else #[]
  if identity == PackageSource.powerline && !(← path.pathExists) then
    return selectPackageFiles path home "extensions" entry delta #[path / "index.ts"]
  packageFiles path home .extensions entry delta

def packageRoot (base cwd : FilePath) (home : Option FilePath) (source : PackageSource.Source)
    (legacy : Option FilePath := none) : IO (Option (String × FilePath)) := do
  match source with
  | .npm spec name _ =>
    let some name ← PackageSource.installedNpmName readJson base cwd spec name | return none
    let root := base / "npm" / "node_modules" / name
    let path ← if (← root.pathExists) then pure root else pure ((legacy.map (· / name)).getD root)
    return some ("npm:" ++ name, path)
  | .git git => return some ("git:" ++ git.path, base / "git" / git.path)
  | .local path => return (resolve base home path).map fun root => (root.toString, root)

private structure Package where
  identity : String
  root : FilePath
  filter : Json
  user : Bool
  delta : Option Json := none

def npmRoot : IO (Option FilePath) := do
  try
    let result ← IO.Process.output { cmd := "npm", args := #["root", "-g"] }
    return if result.exitCode == 0 then some ⟨result.stdout.trimAscii.toString⟩ else none
  catch _ => return none

private def packages (dir : FilePath) (project : Option (FilePath × Json)) (cwd : FilePath)
    (home : Option FilePath) (global : Json) : IO (Array Package × Bool) := do
  let mut sources : Array Package := #[]
  let mut legacy : Option (Option FilePath) := none
  let layers := (project.map fun (base, settings) => (base, settings, false)).toList ++ [(dir, global, true)]
  for (base, settings, user) in layers do
    for entry in PackageSource.entries settings do
      if let some raw := PackageSource.entrySource entry then
        let .ok source := PackageSource.parse raw |
          sources := sources.push { identity := raw, root := "", filter := entry, user }
          continue
        let resolved ← packageRoot base cwd home source
        let resolved ← match source, resolved with
          | .npm _ _ _, some (_, root) =>
            if user && !(← root.pathExists) then
              if legacy.isNone then legacy := some (← npmRoot)
              packageRoot base cwd home source legacy.join
            else pure resolved
          | _, _ => pure resolved
        if let some (identity, root) := resolved then
          sources := sources.push { identity, root, filter := entry, user }
        else
          sources := sources.push { identity := raw, root := "", filter := entry, user }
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
      if pkg.root.toString != "" && (pkg.identity == PackageSource.powerline || (← pkg.root.pathExists)) then
        installed := installed.push pkg
      else skipped := true
  return (installed, skipped)

private def projectAgentDirs (cwd : FilePath) (home : Option FilePath) : IO (Array FilePath) := do
  let mut dirs := #[]
  for ancestor in ancestors cwd do
    if some ancestor != home then dirs := dirs.push (ancestor / ".agents")
    if ← (ancestor / ".git").pathExists then break
  return dirs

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
  /-- Present only when the project is trusted. -/
  project : Option Settings.ProjectAccess := none
  askToTrust : Bool := false
  warnings : Array String := #[]
  compiledPackages : Array String := #[]
  deriving Inhabited

private def localPaths (kind : Kind) (base : FilePath) (home : Option FilePath) (settings : Json) :
    IO (Array (FilePath × Bool)) := do
  let entries := strings settings kind.key
  let patterns := entries.filter fun entry => modifier entry || wildcard entry
  let mut paths := #[]
  for entry in entries do
    unless modifier entry || wildcard entry do
      if let some path := resolve base home entry then paths := paths ++ (← collectPath kind path home)
  return paths.map fun path => (path, enabled base home path patterns)

private def defaultPaths (kind : Kind) (base : FilePath) (home : Option FilePath) (settings : Json)
    (agents : Bool := false) : IO (Array (FilePath × Bool)) := do
  let paths ← collect kind (base / kind.key) (kind == .skills) agents
  return paths.map fun path => (path, enabled base home path ((strings settings kind.key).filter modifier))

private def paths (kind : Kind) (dir : FilePath) (home : Option FilePath) (global : Json)
    (access : Option Settings.ProjectAccess) (installed : Array Package) : IO (Array SourceInfo) := do
  let mark (found : Array (FilePath × Bool)) (source scope : String) : Array (SourceInfo × Bool) :=
    found.map fun (path, enabled) => ({ path, source, scope }, enabled)
  let mut paths : Array (SourceInfo × Bool) := #[]
  if let some access := access then
    let project := access.root / ".pi"
    paths := mark (← localPaths kind project home access.settings) "local" "project" ++
      mark (← defaultPaths kind project home access.settings) "auto" "project"
    if kind == .skills then
      for base in ← projectAgentDirs access.root home do
        paths := paths ++ mark (← defaultPaths kind base home access.settings true) "auto" "project"
  paths := paths ++ mark (← localPaths kind dir home global) "local" "user" ++
    mark (← defaultPaths kind dir home global) "auto" "user"
  if kind == .skills then
    if let some dir := home then
      paths := paths ++ mark (← defaultPaths kind (dir / ".agents") home global true) "auto" "user"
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

def discover (dir cwd : FilePath) (settings : Settings.Config)
    (packagesEnabled : Bool := true) : IO Paths := do
  let processDir ← IO.currentDir
  let cwd ← try IO.FS.realPath cwd catch _ => pure (normal (processDir / cwd))
  let dir := normal (processDir / dir)
  let home ← Settings.userHome
  let global := settings.global
  let access := settings.project
  let project := access.map fun access => (access.root / ".pi", access.settings)
  let projectSettings := Settings.projectSettings access
  let (installed, skipped) ← if packagesEnabled then packages dir project cwd home global else pure (#[], false)
  let mut hasPackageExtensions := false
  let mut compiledPackages := #[]
  for pkg in installed do
    unless (← packageExtensions pkg.root home pkg.filter pkg.delta pkg.identity).isEmpty do
      if pkg.identity == PackageSource.powerline then compiledPackages := compiledPackages.push pkg.identity
      else hasPackageExtensions := true
  let mut warnings := #[]
  if skipped then
    warnings := warnings.push "Skipped unavailable packages. Run leanpi install <source> or leanpi update-packages."
  if [global, projectSettings].any (fun settings =>
      (strings settings "extensions").any (fun setting => !setting.startsWith "-" && !setting.startsWith "!")) ||
      (← (dir / "extensions").isDir) || (← match project with
        | some (base, _) => (base / "extensions").isDir
        | none => pure false) ||
      hasPackageExtensions then
    warnings := warnings.push "Skipped executable Pi extensions. TypeScript and JavaScript extensions are not supported by LeanPi."
  let skills ← paths .skills dir home global access installed
  let prompts ← paths .prompts dir home global access installed
  let themes ← paths .themes dir home global access installed
  let info := (skills ++ prompts ++ themes).foldl (fun index item => index.insert item.path item)
    ({} : Std.HashMap FilePath SourceInfo)
  return {
    dir, cwd, global, project := access, warnings, compiledPackages, askToTrust := settings.askToTrust
    skills := skills.map (·.path), prompts := prompts.map (·.path), themes := themes.map (·.path)
    sourceInfo := info }

def Paths.setting [FromJson α] (paths : Paths) (key : String) : Option α :=
  ((Settings.projectSettings paths.project).getObjValAs? α key).toOption.or
    (paths.global.getObjValAs? α key).toOption

end LeanPi.Resources
