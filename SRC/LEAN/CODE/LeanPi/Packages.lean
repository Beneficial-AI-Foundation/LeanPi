import CODE.LeanPi.Templates
import CODE.LeanPi.Tui.Theme
import CODE.LeanPi.Compat.Json

namespace LeanPi.Packages
open Lean System PackageSource

private def runProcess (cmd : String) (args : Array String) (cwd : FilePath)
    (env : Array (String × Option String) := #[]) : IO String := do
  let result ← IO.Process.output { cmd, args, cwd := some cwd, env }
  if result.exitCode != 0 then
    throw (IO.userError s!"{cmd} {args[0]?.getD ""} failed ({result.exitCode}): {result.stderr.trimAscii}")
  return result.stdout.trimAscii.toString

private def git (cwd : FilePath) (args : Array String) : IO String :=
  runProcess "git" args cwd (#["GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE",
    "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GIT_NAMESPACE",
    "GIT_CONFIG_COUNT", "GIT_CONFIG_PARAMETERS"].map (·, none))

private structure Npm where
  command : String
  args : Array String
  name : String

private def Npm.configured (settings : Settings.Config) : IO Npm := do
  let args := (((Settings.projectSettings settings.project).getObjValAs? (Array String) "npmCommand").toOption.or
    (settings.global.getObjValAs? (Array String) "npmCommand").toOption).getD #[]
  let command := args[0]?.getD "npm"
  if command.isEmpty then throw (IO.userError "Invalid npmCommand: expected a non-empty command")
  let args := args.extract 1 args.size
  let manager (command : String) := (FilePath.mk command).fileName.getD command
  let direct := manager command
  let known := #["npm", "pnpm", "bun"]
  let name ← if let some last := args.reverse.findIdx? (· == "--") then
    pure (manager (args[args.size - last]?.getD command))
  else if known.contains direct then pure direct
  else do
    let wrappers := known.filter fun name => args.any ((· == name) ∘ manager)
    if wrappers.size > 1 then throw (IO.userError "Ambiguous npmCommand package managers")
    pure (wrappers[0]?.getD direct)
  return { command, args, name }

private def Npm.run (npm : Npm) (cwd : FilePath) (args : Array String) : IO String :=
  runProcess npm.command (npm.args ++ args) cwd

private def npmFlags := #["--legacy-peer-deps", "--no-audit", "--no-fund"]

private def pnpmFlags :=
  #["--config.auto-install-peers=false", "--config.strict-peer-dependencies=false",
    "--config.strict-dep-builds=false"]

private def Npm.installFlags (npm : Npm) (root : FilePath) : Array String :=
  match npm.name with
  | "bun" => #["--cwd", root.toString, "--omit=peer"]
  | "pnpm" => #["--prefix", root.toString] ++ pnpmFlags
  | _ => #["--prefix", root.toString] ++ npmFlags

private def Npm.uninstallFlags (npm : Npm) (root : FilePath) : Array String :=
  match npm.name with
  | "bun" => #["--cwd", root.toString]
  | "pnpm" => #["--prefix", root.toString]
  | _ => #["--prefix", root.toString] ++ npmFlags

private def Npm.gitFlags (npm : Npm) : Array String :=
  match npm.name with
  | "bun" => #["--omit=dev", "--omit=peer"]
  | "pnpm" => #["--prod"] ++ pnpmFlags
  | "npm" => #["--omit=dev"] ++ npmFlags
  | _ => #[]

private def pathType (path : FilePath) : IO (Option IO.FS.FileType) :=
  try some <$> (·.type) <$> path.symlinkMetadata catch
    | .noFileOrDirectory .. => pure none
    | e => throw e

private def managedPath (base : FilePath) (parts : List String) : IO FilePath := do
  let mut path := base
  for part in parts do
    unless validPart part do throw (IO.userError s!"Invalid managed path component: {part}")
    path := path / part
    if let some kind ← pathType path then
      unless kind == .dir do throw (IO.userError s!"Expected a managed directory at {path}")
  return path

private def ensureFile (path : FilePath) (content : String) : IO Unit := do
  match ← pathType path with
  | none => IO.FS.writeFile path content
  | some .file => pure ()
  | _ => throw (IO.userError s!"Expected a regular file at {path}")

private def checkFile (path : FilePath) : IO Unit := do
  if (← pathType path).any (· != .file) then
    throw (IO.userError s!"Expected a regular file at {path}")

private def npmRoot (base : FilePath) (name : Option String) : IO FilePath := do
  let root ← managedPath base ["npm"]
  let _ ← managedPath root ("node_modules" :: (name.toList.flatMap (·.splitOn "/")))
  for file in ["package.json", "package-lock.json", "npm-shrinkwrap.json"] do checkFile (root / file)
  return root

private def installNpm (npm : Npm) (base cwd : FilePath) (specs : Array String) : IO Unit := do
  let root ← npmRoot base none
  IO.FS.createDirAll root
  ensureFile (root / ".gitignore") "*\n!.gitignore\n"
  ensureFile (root / "package.json") "{\n  \"name\": \"pi-extensions\",\n  \"private\": true\n}"
  discard (npm.run cwd (#["install"] ++ specs ++ npm.installFlags (← IO.FS.realPath root)))

private def gitTarget (base : FilePath) (source : Git) : IO FilePath := do
  let parts := "git" :: source.path.splitOn "/"
  let target ← managedPath base parts
  let mut parent := base
  for part in parts.dropLast do
    parent := parent / part
    if (← pathType (parent / ".git")).isSome then
      throw (IO.userError s!"Package path enters another checkout: {target}")
  return target

private def verifyCheckout (target : FilePath) : IO Unit := do
  let dir ← managedPath target [".git"]
  unless (← pathType dir) == some .dir &&
      (← git target #["rev-parse", "--show-toplevel"]) == target.toString &&
      (← git target #["rev-parse", "--absolute-git-dir"]) == dir.toString do
    throw (IO.userError s!"Expected a package checkout at {target}")

private def gitDeps (npm : Npm) (target : FilePath) : IO Unit := do
  if ← (target / "package.json").pathExists then
    discard (npm.run target (#["install"] ++ npm.gitFlags))

private def marker (target : FilePath) : FilePath :=
  target.parent.getD target / ("." ++ target.fileName.getD "" ++ ".pi-update-incomplete")

private def removeMarker (target : FilePath) : IO Unit := do
  let path := marker target
  if (← pathType path).isSome then IO.FS.removeFile path

private def gitUpdateTarget (target : FilePath) (ref : Option String) : IO (Array String × String) := do
  if let some ref := ref then return (#["fetch", "origin", ref], "FETCH_HEAD")
  let branchArgs (branch : String) :=
    #["fetch", "--prune", "--no-tags", "origin", s!"+refs/heads/{branch}:refs/remotes/origin/{branch}"]
  if let .ok upstream ← (git target #["rev-parse", "--abbrev-ref", "@{upstream}"]).toBaseIO then
    if upstream.startsWith "origin/" && upstream != "origin/" then
      return (branchArgs (upstream.drop 7).toString, "@{upstream}")
  let _ ← (git target #["remote", "set-head", "origin", "-a"]).toBaseIO
  let ref := (← (git target #["symbolic-ref", "refs/remotes/origin/HEAD"]).toBaseIO).toOption
  return (if let some ref := ref.filter (·.startsWith "refs/remotes/origin/") then
    branchArgs (ref.drop 20).toString
    else #["fetch", "--prune", "--no-tags", "origin", "+HEAD:refs/remotes/origin/HEAD"], "origin/HEAD")

private def versionOf (path : FilePath) : IO (Option String) := do
  let manifest ← try Resources.readJson (path / "package.json") catch _ => pure .null
  return (manifest.getObjValAs? String "version").toOption

private def repairGitDeps (npm : Npm) (target : FilePath) : IO Unit := do
  let manifest ← try Resources.readJson (target / "package.json") catch _ => pure .null
  if let .ok deps := (manifest.getObjVal? "dependencies").bind Json.getObj? then
    if ← deps.toList.anyM (fun (name, _) =>
        return validNpmName name && !(← (target / "node_modules" / name).pathExists)) then
      gitDeps npm target

private def installGit (npm : Npm) (base cwd : FilePath) (source : Git) : IO Unit := do
  let target ← gitTarget base source
  if ← target.pathExists then
    verifyCheckout target
    let (fetch, ref) ← gitUpdateTarget target source.ref
    let _ ← git target fetch
    let localHead ← git target #["rev-parse", "HEAD"]
    let commitRef := ref ++ "^{commit}"
    let newHead ← git target #["rev-parse", commitRef]
    if localHead != newHead then
      ensureFile (marker target) ""
      let _ ← git target #["reset", "--hard", commitRef]
    if (← pathType (marker target)).isSome then
      let cleaned ← (git target #["clean", "-fdx"]).toBaseIO
      if let .error error := cleaned then IO.eprintln error.toString
      gitDeps npm target
      if cleaned.isOk then removeMarker target
    else repairGitDeps npm target
  else
    IO.FS.createDirAll (target.parent.getD target)
    ensureFile (base / "git" / ".gitignore") "*\n!.gitignore\n"
    removeMarker target
    let _ ← git cwd #["clone", "--", source.repo, target.toString]
    try
      if let some ref := source.ref then discard (git target #["checkout", ref, "--"])
      gitDeps npm target
    catch error =>
      IO.FS.removeDirAll (← gitTarget base source)
      throw error

private def removeGit (base : FilePath) (source : Git) : IO Unit := do
  let target ← gitTarget base source
  if ← target.pathExists then
    verifyCheckout target
    IO.FS.removeDirAll target
  removeMarker target

private def localPath (base : FilePath) (home : Option FilePath) (path : String) : IO FilePath :=
  if let some resolved := Resources.resolve base home path then pure resolved
  else throw (IO.userError s!"Cannot resolve path: {path}")

private def normalize (base cwd : FilePath) (home : Option FilePath) (raw : String)
    (source : Source) : IO String :=
  match source with
  | .local path => do
    let resolved ← localPath cwd home path
    let relative := Resources.relative base resolved
    return if relative.isEmpty then "." else relative
  | .npm spec _ _ => do
    if let some path := archivePath spec then
      return "npm:" ++ (← Tools.absolutePath cwd path).toString
    return raw
  | .git _ => pure raw

private def matchesSource (base : FilePath) (home : Option FilePath) (source : Source)
    (raw : String) (entry : Json) : Bool := Id.run do
  let some value := entrySource entry | return false
  if value == raw then return true
  let .ok stored := parse value | return false
  return match source, stored with
  | .local left, .local right => Resources.resolve base home left == Resources.resolve base home right
  | .npm spec left _, .npm other right _ =>
    if (archivePath spec).isSome || (archivePath other).isSome then spec == other else left == right
  | .git left, .git right => left.path == right.path
  | _, _ => false

private def editableEntries (settings : Json) : Except String (Array Json) :=
  match settings.getObjVal? "packages" with
  | .ok value => value.getArr?.mapError (fun _ => "settings.json packages must be an array")
  | .error _ => .ok #[]

private def editSettings (base : FilePath) (matchEntry : Json → Bool) (source : Option String) :
    IO Unit :=
  Settings.updateSettings base fun settings => do
    let entries ← editableEntries settings
    if let some source := source then
      if let some i := entries.findIdx? matchEntry then
        let entry := entries[i]!
        if entrySource entry == some source then return settings
        let updated := if entry.getObj?.isOk then entry.setObjVal! "source" (toJson source) else toJson source
        return settings.setObjVal! "packages" (toJson (entries.set! i updated))
      return settings.setObjVal! "packages" (toJson (entries.push (toJson source)))
    return settings.setObjVal! "packages" (toJson (entries.filter (! matchEntry ·)))

private def readSource (raw : String) : IO Source :=
  IO.ofExcept (parse raw)

private def localCommand (npm : Npm) (base cwd : FilePath) (home : Option FilePath) (entries : Array Json)
    (raw : String) (install : Bool) : IO Unit := do
  let original ← readSource raw
  let value ← normalize base cwd home raw original
  let source ← readSource value
  let matchEntry := matchesSource base home source value
  let action := if install then "Installing" else "Removing"
  if !install && !entries.any matchEntry then
    throw (IO.userError s!"No matching package found for {raw}")
  IO.println s!"{action} {raw}..."
  match source with
  | .local path =>
    if install then
      let path ← localPath base home path
      unless ← path.pathExists do throw (IO.userError s!"Path does not exist: {path}")
  | .git source =>
    if install then installGit npm base cwd source else removeGit base source
  | .npm spec name _ =>
    let installedName ← installedNpmName Resources.readJson base cwd spec name
    if install then
      unless (archivePath spec).isSome || validNpmName name do
        throw (IO.userError s!"Invalid npm package name: {name}")
      let _ ← npmRoot base installedName
      installNpm npm base cwd #[spec]
    else if let some name := installedName then
      let root ← npmRoot base (some name)
      if ← root.pathExists then
        discard (npm.run cwd (#["uninstall", name] ++ npm.uninstallFlags (← IO.FS.realPath root)))
  editSettings base matchEntry (if install then some value else none)
  IO.println s!"{if install then "Installed" else "Removed"} {raw}"

private def listPackages (dir cwd : FilePath) (home : Option FilePath) (settings : Settings.Config) :
    IO Unit := do
  let catalog ← Templates.discover dir cwd settings
  let (themes, _) ← Tui.loadThemes catalog.paths.themes
  let loaded := [("skills", catalog.skills.map (·.path)), ("prompts", catalog.templates.map (·.path)),
    ("themes", themes.map (·.path))]
  let mut printed := false
  let project := settings.project.map fun access => (access.root / ".pi", access.settings, "Project", "project")
  for (base, layer, label, scope) in (dir, settings.global, "User", "user") :: project.toList do
    let entries := (PackageSource.entries layer).filterMap fun entry => (entrySource entry).map (entry, ·)
    unless entries.isEmpty do
      if printed then IO.println ""
      printed := true
      IO.println s!"{label} packages:"
      let mut legacy : Option (Option FilePath) := none
      for (entry, raw) in entries do
        let filtered := if entry.getObj?.isOk then " (filtered)" else ""
        IO.println s!"  {raw}{filtered}"
        if let .ok source := parse raw then
          let resolved ← Resources.packageRoot base cwd home source
          let resolved ← match source, resolved with
            | .npm _ _ _, some (_, path) =>
              if label == "User" && !(← path.pathExists) then
                if legacy.isNone then legacy := some (← Resources.npmRoot)
                Resources.packageRoot base cwd home source legacy.join
              else pure resolved
            | _, _ => pure resolved
          if let some (identity, path) := resolved then
            if ← path.pathExists then
              IO.println s!"    {path}"
              for (kind, files) in loaded do
                for resource in files do
                  if catalog.paths.sourceInfo[resource]?.any (fun info =>
                      info.baseDir == some path && info.scope == scope && info.source == raw) then
                    IO.println s!"    {kind}: {Resources.relative path resource}"
            let compiled := identity == PackageSource.powerline
            if !compiled || catalog.paths.compiledPackages.contains identity then
              for extension in ← Resources.packageExtensions path home entry none identity do
                let name := if extension == path then extension.fileName.getD extension.toString
                  else Resources.relative path extension
                let support := if compiled then "compiled into LeanPi" else "not supported by LeanPi"
                IO.println s!"    extensions: {name} ({support})"
  unless printed do IO.println "No packages installed."

private def versionNumber (value : String) : Option Nat :=
  if value.startsWith "0" && value != "0" then none else value.toNat?

private def versionIdentifiers (text : String) : Option (List String) := do
  let parts := text.splitOn "."
  guard (parts.all fun part => !part.isEmpty && part.toList.all fun c =>
    c == '-' || ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9'))
  return parts

private def semverParts (version : String) : Option (List Nat × List String) := do
  let value := if version.startsWith "v" then (version.drop 1).toString else version
  let main :: build := value.splitOn "+" | none
  guard (build.length <= 1 && build.all (versionIdentifiers · |>.isSome))
  let core :: pre := main.splitOn "-" | none
  let nums := core.splitOn "."
  guard (nums.length == 3)
  let numbers ← nums.mapM versionNumber
  let prerelease ← if pre.isEmpty then some [] else versionIdentifiers (String.intercalate "-" pre)
  guard (prerelease.all fun part => part.toNat?.isNone || (versionNumber part).isSome)
  return (numbers, prerelease)

private def comparePrerelease : List String → List String → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | a :: as, b :: bs =>
    let order := match a.toNat?, b.toNat? with
      | some a, some b => compare a b
      | some _, none => .lt
      | none, some _ => .gt
      | none, none => compare a b
    if order == .eq then comparePrerelease as bs else order

private def newer (candidate current : String) : Bool :=
  match semverParts candidate, semverParts current with
  | some (a, preA), some (b, preB) =>
    compare a b == .gt || (a == b && (preA.isEmpty && !preB.isEmpty ||
      (!preA.isEmpty && !preB.isEmpty && comparePrerelease preA preB == .gt)))
  | _, _ => candidate != current

private def shouldUpdateNpm (npm : Npm) (cwd root : FilePath) (spec : String) : IO Bool := do
  let some installed ← versionOf root | return true
  let result ← (npm.run cwd #["view", spec, "version", "--json"]).toBaseIO
  let .ok text := result | return true
  let .ok json := Compat.Json.parse text | return true
  if let .ok version := json.getStr? then return newer version installed
  let .ok versions := fromJson? (α := Array String) json | return true
  return versions.any (newer · installed)

private def offline : IO Bool := do
  return ["1", "true", "yes"].contains ((← IO.getEnv "PI_OFFLINE").getD "").toLower

private def updatePackages (npm : Npm) (dir cwd : FilePath) (home : Option FilePath) (settings : Settings.Config)
    (raw : Option String) : IO Unit := do
  let mut matched := raw.isNone
  let mut updated := #[]
  let offline ← offline
  let project := settings.project.map fun access => (access.root / ".pi", access.settings, " (project)", some access.root)
  for (base, layer, scope, root) in (dir, settings.global, "", none) :: project.toList do
    let value ← raw.mapM fun value => do normalize base cwd home value (← readSource value)
    let input ← value.mapM readSource
    let mut specs := #[]
    let mut npmBefore := #[]
    for entry in PackageSource.entries layer do
      let some source := entrySource entry | continue
      if let some input := input then
        unless matchesSource base home input (value.getD "") entry do continue
      matched := true
      if offline then continue
      let base ← match root with
        | none => pure base
        | some root => managedPath root [".pi"]
      match ← readSource source with
      | .local _ => pure ()
      | .git sourceGit =>
        let target ← gitTarget base sourceGit
        let head : IO (Option String) := do
          if !(← target.pathExists) then return none
          verifyCheckout target
          return some (← git target #["rev-parse", "HEAD"])
        let before ← head
        IO.println s!"Updating {source}..."
        installGit npm base cwd sourceGit
        let after ← head
        let format (value : Option String) := value.map (fun v => (v.take 7).toString) |>.getD "(none)"
        if before != after then updated := updated.push s!"{source}{scope} {format before} -> {format after}"
      | .npm spec name version =>
        if (archivePath spec).isSome then
          -- An archive has no registry version. Reinstall it only if it is missing.
          let name ← installedNpmName Resources.readJson base cwd spec name
          let root ← npmRoot base name
          let installed ← if let some name := name then (root / "node_modules" / name).pathExists else pure false
          unless installed do
            specs := specs.push spec
            npmBefore := npmBefore.push (source, none, none)
        else if !(version.bind semverParts).isSome && validNpmName name then
          let root ← npmRoot base (some name)
          let path := root / "node_modules" / name
          if ← shouldUpdateNpm npm cwd path spec then
            npmBefore := npmBefore.push (source, some path, ← versionOf path)
            specs := specs.push (if version.isSome then spec else name ++ "@latest")
    unless specs.isEmpty do
      let label := if scope.isEmpty then "user" else "project"
      IO.println s!"Updating {label} npm packages..."
      installNpm npm base cwd specs
      for (source, path, before) in npmBefore do
        let path ← if path.isSome then pure path else do
          let some (_, root) ← Resources.packageRoot base cwd home (← readSource source) | pure none
          pure (some root)
        let after ← (path.mapM versionOf).map Option.join
        if before != after then
          updated := updated.push s!"{source}{scope} {before.getD "(none)"} -> {after.getD "(none)"}"
  unless matched do throw (IO.userError s!"No matching package found for {raw.getD ""}")
  if offline then IO.println "Skipped package updates (offline mode)"
  else if updated.isEmpty then
    IO.println (raw.map (· ++ " is already up to date") |>.getD "Packages are already up to date")
  else
    IO.println s!"Updated {updated.size} package{if updated.size == 1 then "" else "s"}:"
    for line in updated do IO.println s!"  {line}"

def isCommand : List String → Bool
  | command :: _ => ["install", "remove", "uninstall", "list", "update", "update-packages"].contains command
  | _ => false

def run (args : List String) : IO UInt32 := do
  let command :: args := args | return 2
  -- `update-packages` is `update --extensions`, or `update <source>` when a source is given.
  let (command, args) := if command != "update-packages" then (command, args)
    else ("update", if args.any (fun arg => !arg.startsWith "-") then args else "--extensions" :: args)
  let localFlag := args.find? (fun arg => arg == "-l" || arg == "--local")
  if let some flag := localFlag then
    unless ["install", "remove", "uninstall"].contains command do
      throw (IO.userError s!"Unknown option {flag} for {command}")
  let projectLocal := localFlag.isSome
  let trust := args.foldl (init := (none : Option Bool)) fun trust arg =>
    match arg with
    | "-a" | "--approve" => some true
    | "-na" | "--no-approve" => some false
    | _ => trust
  if command == "update" then
    if let "--extension" :: rest := args.dropWhile (· != "--extension") then
      unless rest.head?.any (fun arg => !arg.isEmpty && !arg.startsWith "-") do
        throw (IO.userError "Missing source for --extension")
  let args := args.filter (!["-l", "--local", "-a", "--approve", "-na", "--no-approve"].contains ·)
  if command == "update" && (args.isEmpty || args == ["--models"] || args == ["--all"]) then
    throw (IO.userError "LeanPi does not support model catalog updates. Use leanpi --update for LeanPi and leanpi update-packages for packages.")
  let cwd ← IO.FS.realPath (← IO.currentDir)
  let dir ← Tools.absolutePath cwd (← Settings.agentDir).toString
  let dir ← if ← dir.pathExists then IO.FS.realPath dir else pure dir
  let home ← Settings.userHome
  let trust ← Settings.packageTrust dir cwd trust (command == "update")
  let settings ← Settings.load dir cwd trust
  match command, args with
  | "list", [] => listPackages dir cwd home settings
  | "update", ["--extensions"] => updatePackages (← Npm.configured settings) dir cwd home settings none
  | "update", [source] | "update", ["--extension", source] =>
    if source.startsWith "-" then throw (IO.userError s!"Unknown update option: {source}")
    updatePackages (← Npm.configured settings) dir cwd home settings (some source)
  | "install", [source] | "remove", [source] | "uninstall", [source] =>
    if source.startsWith "-" then throw (IO.userError s!"Unknown package option: {source}")
    let project ← if projectLocal then
        match settings.project with
        | some access => pure (some access)
        | none => throw (IO.userError "Project is not trusted. Use --approve to modify local package config.")
      else pure none
    let entries ← IO.ofExcept (editableEntries ((project.map (·.settings)).getD settings.global))
    let base ← match project with
      | some access => managedPath access.root [".pi"]
      | none => pure dir
    localCommand (← Npm.configured settings) base cwd home entries source (command == "install")
  | _, _ => throw (IO.userError s!"Invalid arguments to leanpi {command}")
  return 0

end LeanPi.Packages
