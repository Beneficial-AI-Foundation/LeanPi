import CODE.LeanPi.Settings

namespace LeanPi.PackageSource
open Lean System

def powerline : String := "npm:pi-powerline-footer"

structure Git where
  repo : String
  /-- The managed path, host first. Each segment passes `validPart`. -/
  segments : List String
  /-- `segments` joined with `/`. -/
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
    !(part.toList.any fun c => c == '/' || c == '\\' || c == '\x00' || c.isWhitespace) &&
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

/-- A host is one path segment that git cannot read as an option. -/
private def validHost (host : String) : Bool :=
  validPart host && !host.startsWith "-"

/-- The URL prefixes a git source can have. -/
private def gitPrefixes : List String := ["https://", "http://", "ssh://", "git://", "file://", "git@"]

/-- `git` if it passes the checks that every git source form shares, `none` otherwise. -/
private def checkGit (host : String) (git : Git) : Option Git :=
  if validHost host && git.segments.length > 2 && git.segments.all validPart &&
      git.ref.all validRevision && gitPrefixes.any (git.repo.startsWith ·) then some git
  else none

/--
The part of parsing that every git source form shares. `origin` is the start of the repository
URL, `host` the first segment of the managed path, and `tail` the repository path with an
optional `@ref`.
-/
private def gitTail (origin host tail : String) : Option Git :=
  let parts := tail.splitOn "@"
  let repoPath := if parts.length > 1 then parts.head! else parts.head!.trimAsciiEnd.toString
  let ref := if parts.length > 1 then some (String.intercalate "@" (parts.drop 1)) else none
  let repo := origin ++ (if origin == "file://" then "/" else "") ++ repoPath
  let path := if repoPath.endsWith ".git" then (repoPath.dropEnd 4).toString else repoPath
  let segments := host :: path.splitOn "/"
  checkGit host { repo, segments, path := "/".intercalate segments, ref }

/-- The start of the repository URL, the host and the rest of a git source, in each form. -/
private def gitAddress (source : String) : Option (String × String × String) := do
  let prefixed := source.startsWith "git:" && !source.startsWith "git://"
  let url := if prefixed then (source.drop 4).trimAsciiStart.toString else source
  match url.splitOn "://" with
    | [scheme, address] => do
      if scheme == "file" then
        guard (address.startsWith "/" && !address.startsWith "//")
        some ("file://", "file", (address.drop 1).toString)
      else
        guard (["https", "http", "ssh", "git"].contains scheme)
        let authority :: rest := address.splitOn "/" | none
        -- ssh would read an authority that starts with `-` as an option.
        guard (scheme != "ssh" || !authority.startsWith "-")
        let hostname := (((authority.splitOn "@").getLast!).splitOn ":").head!
        some (scheme ++ "://" ++ authority ++ "/", hostname.toLower, String.intercalate "/" rest)
    | _ => do
      guard prefixed
      if url.startsWith "git@" then
        let [authority, tail] := url.splitOn ":" | none
        let host := (authority.drop 4).toString
        -- The user is `git`, so the host cannot hold another `user@`.
        guard (!host.contains '@')
        some (authority ++ ":", host, tail)
      else
        let host :: rest := url.splitOn "/" | none
        guard (host.contains '.' || host == "localhost")
        some ("https://" ++ host ++ "/", host.toLower, String.intercalate "/" rest)

private def gitSource (source : String) : Option Git :=
  (gitAddress source).bind fun (origin, host, tail) => gitTail origin host tail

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

private theorem checkGit_eq_some {host : String} {git g : Git} (h : checkGit host git = some g) :
    g = git ∧ git.segments.all validPart = true ∧ gitPrefixes.any (git.repo.startsWith ·) = true ∧
      git.ref.all validRevision = true := by
  unfold checkGit at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true] at hc
    exact ⟨rfl, hc.1.1.2, hc.2, hc.1.2⟩
  · cases h

private theorem gitTail_safe {origin host tail : String} {g : Git}
    (h : gitTail origin host tail = some g) :
    g.segments.all validPart = true ∧ g.path = "/".intercalate g.segments ∧
      gitPrefixes.any (g.repo.startsWith ·) = true ∧ g.ref.all validRevision = true := by
  have ⟨hg, h1, h2, h3⟩ := checkGit_eq_some h
  subst hg
  exact ⟨h1, rfl, h2, h3⟩

private theorem gitSource_safe {source : String} {g : Git} (h : gitSource source = some g) :
    g.segments.all validPart = true ∧ g.path = "/".intercalate g.segments ∧
      (g.repo.startsWith "https://" ∨ g.repo.startsWith "http://" ∨ g.repo.startsWith "ssh://" ∨
        g.repo.startsWith "git://" ∨ g.repo.startsWith "file://" ∨ g.repo.startsWith "git@") ∧
      ∀ r, g.ref = some r → r.startsWith "-" = false := by
  obtain ⟨⟨origin, host, tail⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  have ⟨h1, h2, h3, h4⟩ := gitTail_safe h
  refine ⟨h1, h2, by simpa [gitPrefixes] using h3, fun r hr => ?_⟩
  rw [hr] at h4
  simp_all [validRevision]

/-- What every parsed package source satisfies: a git source has only valid path segments, a
known URL prefix and no ref that starts with `-`; an npm spec is not empty and does not start
with `-`. -/
theorem parse_safe (raw : String) :
    (∀ g, parse raw = .ok (.git g) →
      g.segments.all validPart = true ∧ g.path = "/".intercalate g.segments ∧
      (g.repo.startsWith "https://" ∨ g.repo.startsWith "http://" ∨ g.repo.startsWith "ssh://" ∨
        g.repo.startsWith "git://" ∨ g.repo.startsWith "file://" ∨ g.repo.startsWith "git@") ∧
      ∀ r, g.ref = some r → r.startsWith "-" = false) ∧
    (∀ s n v, parse raw = .ok (.npm s n v) → s.isEmpty = false ∧ s.startsWith "-" = false) := by
  refine ⟨fun g h => ?_, fun s n v h => ?_⟩ <;> unfold parse at h <;>
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h <;>
    repeat' split at h
  all_goals try (cases h; done)
  · cases h
    exact gitSource_safe ‹_›
  all_goals
    cases h
    rename_i hspec _ _
    simpa only [Bool.or_eq_true, not_or, Bool.not_eq_true] using hspec

-- A host that is a path or an option, a second `user@` in a `git@` source, and an ssh authority
-- that starts with `-`, are rejected, so a source's managed path cannot leave the managed directory
-- as text, and a source cannot pass an option to ssh. Symlinks on disk are not checked.
#guard parse "git:git@../../x:a/b" matches .error _
#guard parse "git:git@foo/bar:a/b" matches .error _
#guard parse "git:git@a@b:o/r" matches .error _
#guard parse "git:git@-oProxyCommand=x:o/r" matches .error _
#guard parse "ssh://-oProxyCommand=x@host/a/b" matches .error _
#guard parse "https://-host/o/r" matches .error _
#guard parse "git:github.com/o/../r" matches .error _
#guard parse "git:github.com/o/r@-main" matches .error _

private def gitPath (source : String) : Option (String × String × Option String) :=
  match parse source with
  | .ok (.git g) => some (g.repo, g.path, g.ref)
  | _ => none

-- Valid sources keep their repository URL, managed path and ref.
#guard gitPath "ssh://git@github.com/o/r" == some ("ssh://git@github.com/o/r", "github.com/o/r", none)
#guard gitPath "git:git@github.com:o/r.git@v1" ==
  some ("git@github.com:o/r.git", "github.com/o/r", some "v1")
#guard gitPath "https://GitHub.com/o/r" == some ("https://GitHub.com/o/r", "github.com/o/r", none)
#guard gitPath "git:github.com/o/r@main" == some ("https://github.com/o/r", "github.com/o/r", some "main")
-- A shorthand source with a user keeps `user@host` as the first segment of its managed path.
#guard gitPath "git:user@git.example.com/o/r" ==
  some ("https://user@git.example.com/o/r", "user@git.example.com/o/r", none)
#guard gitPath "ssh://git@host:2222/o/r" == some ("ssh://git@host:2222/o/r", "host/o/r", none)
#guard gitPath "file:///srv/o/r" == some ("file:///srv/o/r", "file/srv/o/r", none)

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
