import VersoManual
import VersoBlueprint

open Lean Verso Doc Elab
open Verso.Genre.Manual
open Verso.Code.External
open SubVerso.Highlighting
open Verso.Output.Html

namespace LeanPiDocs

/-- Placeholder replaced at render time by `sourceRevision`, so a compiled book never
hardcodes a stale commit. -/
def revisionPlaceholder : String := "{revision}"

/-- Source links for this repository's declarations. The commit comes from `sourceRevision`. -/
def repositorySourceUrl : String :=
  "https://github.com/Beneficial-AI-Foundation/LeanPi/blob/" ++ revisionPlaceholder ++ "/"

/-- Use the Pages revision pin when present and the checkout's HEAD for local renders. -/
def sourceRevision : IO String := do
  let path : System.FilePath := "source-revision"
  let revision ← if ← path.pathExists then
    IO.FS.readFile path
  else do
    let localEnv ← IO.Process.output { cmd := "git", args := #["rev-parse", "--local-env-vars"] }
    unless localEnv.exitCode == 0 do
      throw <| IO.userError s!"Cannot resolve the source checkout: {localEnv.stderr}"
    let env := (localEnv.stdout.splitOn "\n").filter (!·.isEmpty) |>.toArray.map (·, none)
    let result ← IO.Process.output { cmd := "git", args := #["rev-parse", "HEAD"], cwd := "..", env }
    unless result.exitCode == 0 do
      throw <| IO.userError s!"Set docs/source-revision to the source commit: {result.stderr}"
    pure result.stdout
  let revision := revision.trimAscii.toString
  unless revision.length == 40 && revision.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    throw <| IO.userError
      s!"source-revision must hold one 40-digit lowercase hexadecimal commit hash, found {repr revision}"
  return revision

inline_extension Inline.sourceLink (repoPath anchor : String) where
  data := toJson (repoPath, anchor)
  traverse _ _ _ := pure none
  toTeX := none
  toHtml := some <| fun go _ data content => do
    let (repoPath, anchor) :=
      (fromJson? (α := String × String) data).toOption.getD ("", "")
    let rev ← sourceRevision
    let url := (repositorySourceUrl ++ repoPath).replace revisionPlaceholder rev ++ anchor
    let inner ← content.mapM go
    pure <| tag "a" #[("href", url)] (.seq inner)

structure SourceLinkConfig where
  path : String
  anchor : String := ""

instance {m : Type → Type} [Monad m] [MonadError m] :
    Verso.ArgParse.FromArgs SourceLinkConfig m where
  fromArgs := SourceLinkConfig.mk <$> .positional `path .string <*> .namedD `anchor .string ""

@[role]
def sourceLink : RoleExpanderOf SourceLinkConfig
  | cfg, contents => do
    let inlines ← contents.mapM elabInline
    ``(Verso.Doc.Inline.other (Inline.sourceLink $(quote cfg.path) $(quote cfg.anchor)) #[$[$inlines],*])

/-- Where the source of a module lives: the local file the card is checked against (Lake runs
the elaborator in `docs/`, whose parent is the repository root) and the public URL it links to. -/
def moduleSource (modName : String) : Option (String × String) := do
  let modulePath := modName.replace "." "/" ++ ".lean"
  let repoPath ←
    if modName.startsWith "CODE." || modName.startsWith "SPEC." || modName.startsWith "PROOF." then
      some ("SRC/LEAN/" ++ modulePath)
    else if modName.startsWith "LeanPiDocs." || modName == "LeanPiDocs" then
      some ("docs/" ++ modulePath)
    else none
  let localPath := if repoPath.startsWith "docs/" then modulePath else "../" ++ repoPath
  some (localPath, repositorySourceUrl ++ repoPath)

structure DeclarationConfig where
  name : Name
  part : String := "full"
  docstrings : Bool := true
  /-- With `-comments`, drop every comment inside the shown range, including
  field and binder docstrings, together with the whitespace after it. -/
  comments : Bool := true

instance {m : Type → Type} [Monad m] [MonadError m] :
    Verso.ArgParse.FromArgs DeclarationConfig m where
  fromArgs := DeclarationConfig.mk <$> .positional `name .name <*>
    .namedD `part .string "full" <*> .flag `docstrings true <*> .flag `comments true

/-- Keep a source interval while retaining token hovers and tactic-goal data. -/
private partial def window (hl : Highlighted) (start stop : Nat) : Highlighted :=
  if stop <= start then .empty else
  match hl with
  | .text s => .text <| SubVerso.Compat.String.take
      (SubVerso.Compat.String.drop s start) (stop - start)
  | .unparsed s => .unparsed <| SubVerso.Compat.String.take
      (SubVerso.Compat.String.drop s start) (stop - start)
  | .token tok =>
      let text := SubVerso.Compat.String.take
        (SubVerso.Compat.String.drop tok.content start) (stop - start)
      if text.isEmpty then .empty else .token { tok with content := text }
  | .point .. => .empty
  | .span info content =>
      let kept := window content start stop
      if kept.isEmpty then .empty else .span info kept
  | .tactics info first last content =>
      let kept := window content start stop
      if kept.isEmpty then .empty else .tactics info first last kept
  | .seq children => Id.run do
      let mut offset := 0
      let mut out := #[]
      for child in children do
        let width := child.toString.length
        if (width == 0 && start <= offset && offset < stop) ||
            (offset < stop && start < offset + width) then
          out := out.push (window child (start - offset) (stop - offset))
        offset := offset + width
      return .seq out

#guard (window (.point .warning (.text "diagnostic, not source")) 0 1).isEmpty
#guard (window (.seq #[.text "a", .point .warning (.text "diagnostic"), .text "b"]) 0 2).toString == "ab"

/-- Read the original spelling of a highlighted leaf. SubVerso normalizes
identifier names, so a token may omit the source's guillemets. No other
character difference is accepted. -/
private def sourceLeaf (expected : String) (identifier : Bool) :
    StateT (List Char) (Except String) String := do
  if expected.isEmpty then return ""
  let mut out := ""
  for c in expected.toList do
    let mut remaining ← get
    if identifier then
      while remaining.head? != some c &&
          (remaining.head? == some '«' || remaining.head? == some '»') do
        out := out.push remaining.head!
        remaining := remaining.tail!
    match remaining with
    | actual :: rest =>
      unless actual == c do
        throw s!"Source token mismatch: expected '{c}', found '{actual}'"
      out := out.push actual
      set rest
    | [] => throw "Source ended before the highlighted declaration"
  if identifier then
    while (← get).head? == some '»' do
      out := out.push '»'
      modify List.tail!
  return out

private partial def sourceTokens : Highlighted → StateT (List Char) (Except String) Highlighted
  | .text s => .text <$> sourceLeaf s false
  | .unparsed s => .unparsed <$> sourceLeaf s false
  | .token tok => do
    let content ← sourceLeaf tok.content true
    return .token { tok with content }
  | .point .. => pure .empty
  | .span info content => .span info <$> sourceTokens content
  | .tactics info first last content => .tactics info first last <$> sourceTokens content
  | .seq children => .seq <$> children.mapM sourceTokens

private def sourceSpelling (source : String) (hl : Highlighted) : Except String Highlighted := do
  let (result, rest) ← (sourceTokens hl).run source.toList
  unless rest.isEmpty do throw "Source extends beyond the highlighted declaration"
  unless result.toString == source do throw "Restored declaration source does not match"
  return result

/-- Locate the declaration's first top-level `:=`, `where`, or equation bar.
Ignore comments, strings, and nested binders so binder defaults do not split a signature. -/
private def boundaries (source : String) : Nat × Option Nat × Option Nat := Id.run do
  let chars := source.toList.toArray
  let mut depth := 0
  let mut comments := 0
  let mut lineComment := false
  let mut quoted := false
  let mut escaped := false
  let mut skipNext := false
  let mut atLineStart := true
  let mut firstCommentIsDoc := false
  let mut docEnd := 0
  for i in [:chars.size] do
    if skipNext then
      skipNext := false
      continue
    let c := chars[i]!
    let next := chars[i + 1]?.getD '\x00'
    if comments > 0 then
      if c == '/' && next == '-' then
        comments := comments + 1
        skipNext := true
      else if c == '-' && next == '/' then
        comments := comments - 1
        skipNext := true
        if comments == 0 && firstCommentIsDoc then
          docEnd := i + 2
          firstCommentIsDoc := false
      continue
    if lineComment then
      if c == '\n' then
        lineComment := false
        atLineStart := true
      continue
    if quoted then
      if escaped then escaped := false
      else if c == '\\' then escaped := true
      else if c == '"' then quoted := false
      continue
    if c == '/' && next == '-' then
      firstCommentIsDoc := docEnd == 0 && atLineStart && chars[i + 2]?.getD '\x00' == '-'
      comments := 1
      skipNext := true
      continue
    if c == '-' && next == '-' then
      lineComment := true
      skipNext := true
      continue
    if c == '"' then
      quoted := true
      atLineStart := false
      continue
    if c == '(' || c == '[' || c == '{' then depth := depth + 1
    else if c == ')' || c == ']' || c == '}' then depth := depth - 1
    if depth == 0 then
      if c == ':' && next == '=' then return (docEnd, some i, some (i + 2))
      if c == '|' && atLineStart then return (docEnd, some i, some i)
      if c == 'w' && chars[i + 1]?.getD '\x00' == 'h' &&
          chars[i + 2]?.getD '\x00' == 'e' && chars[i + 3]?.getD '\x00' == 'r' &&
          chars[i + 4]?.getD '\x00' == 'e' &&
          (i == 0 || (chars[i - 1]!).isWhitespace) &&
          (chars[i + 5]?.getD ' ').isWhitespace then
        return (docEnd, some i, some i)
    if c == '\n' then atLineStart := true
    else if !c.isWhitespace then atLineStart := false
  return (docEnd, none, none)

/-- The intervals of `[first, last)` that lie outside comments. Each block or
line comment is removed together with the whitespace that follows it, so the
next source line keeps its own indentation. Strings are skipped. -/
private def commentFree (source : String) (first last : Nat) : Array (Nat × Nat) := Id.run do
  let chars := source.toList.toArray
  let at_ (j : Nat) : Char := if j < last then chars[j]?.getD '\x00' else '\x00'
  let mut out : Array (Nat × Nat) := #[]
  let mut keepFrom := first
  let mut i := first
  let mut quoted := false
  let mut escaped := false
  while i < last do
    let c := at_ i
    if quoted then
      if escaped then escaped := false
      else if c == '\\' then escaped := true
      else if c == '"' then quoted := false
      i := i + 1
      continue
    if c == '"' then
      quoted := true
      i := i + 1
      continue
    let block := c == '/' && at_ (i + 1) == '-'
    let line := c == '-' && at_ (i + 1) == '-'
    if !(block || line) then
      i := i + 1
      continue
    let mut j := i + 2
    if block then
      let mut depth := 1
      while j < last && depth > 0 do
        if at_ j == '/' && at_ (j + 1) == '-' then
          depth := depth + 1
          j := j + 2
        else if at_ j == '-' && at_ (j + 1) == '/' then
          depth := depth - 1
          j := j + 2
        else j := j + 1
    else
      while j < last && at_ j != '\n' do j := j + 1
    while j < last && (at_ j).isWhitespace do j := j + 1
    if keepFrom < i then out := out.push (keepFrom, i)
    keepFrom := j
    i := j
  if keepFrom < last then out := out.push (keepFrom, last)
  return out

private def declarationWindow (env : Environment) (name : Name) (part : String)
    (docstrings comments : Bool) (hl : Highlighted) : Except String Highlighted := do
  let source := hl.toString
  let (docEnd, signatureEnd?, bodyStart?) := boundaries source
  let start := if docstrings then 0 else docEnd
  let (first, last) ← match part with
    | "full" => pure (start, source.length)
    | "signature" => pure (start, signatureEnd?.getD source.length)
    | "body" | "proof" =>
        let some bodyStart := bodyStart?
          | throw s!"{name} has no declaration body"
        if part == "proof" && !(env.find? name |>.any fun c => c matches .thmInfo _) then
          throw s!"{name} is not a theorem; use (part := \"body\")"
        pure (bodyStart, source.length)
    | other => throw s!"Unknown part '{other}'; expected full, signature, body, or proof"
  let selected := SubVerso.Compat.String.take
    (SubVerso.Compat.String.drop source first) (last - first)
  let leftTrim := (selected.takeWhile Char.isWhitespace).toString.length
  let trimmed := selected.trimAscii.toString
  if trimmed.isEmpty then throw s!"No {part} source found for {name}"
  let beginAt := first + leftTrim
  if !comments then
    let slice (a b : Nat) : String :=
      SubVerso.Compat.String.take (SubVerso.Compat.String.drop source a) (b - a)
    let mut kept := commentFree source beginAt (beginAt + trimmed.length)
    if let some (a, b) := kept.back? then
      let tail := slice a b
      let width := (tail.toList.reverse.takeWhile Char.isWhitespace).length
      kept := if b - width ≤ a then kept.pop else kept.set! (kept.size - 1) (a, b - width)
    if kept.isEmpty then throw s!"No {part} source outside comments for {name}"
    let expected := String.join (kept.map (fun (a, b) => slice a b)).toList
    let result := Highlighted.seq (kept.map (fun (a, b) => window hl a b))
    unless result.toString == expected do
      throw s!"Highlighted source range mismatch for {name} ({part}, -comments)"
    return result
  let result := window hl beginAt (beginAt + trimmed.length)
  unless result.toString == trimmed do
    throw s!"Highlighted source range mismatch for {name} ({part})"
  return result

private def declarationCardCss : String := r#"
.bp_declaration_card {
  min-width: 0;
  margin: 1rem 0 0.4rem;
  border: 1px solid var(--bp-color-border);
  border-radius: 0.7rem;
  background: var(--bp-color-surface);
  overflow: hidden;
}
.bp_declaration_card > summary {
  display: flex;
  align-items: center;
  gap: 0.6rem;
  flex-wrap: wrap;
  padding: 0.65rem 0.85rem;
  cursor: pointer;
  list-style: none;
  background: var(--bp-color-surface-muted);
  color: var(--bp-color-text-strong);
}
.bp_declaration_card > summary::-webkit-details-marker { display: none; }
.bp_declaration_card > summary::after {
  content: "";
  width: 0.45rem;
  height: 0.45rem;
  margin-left: auto;
  border-right: 2px solid currentColor;
  border-bottom: 2px solid currentColor;
  transform: rotate(-45deg);
}
.bp_declaration_card[open] > summary {
  border-bottom: 1px solid var(--bp-color-border);
}
.bp_declaration_card[open] > summary::after { transform: rotate(45deg); }
.bp_declaration_card > summary:focus-visible {
  outline: 2px solid var(--bp-color-accent-info);
  outline-offset: -2px;
}
.bp_declaration_card_pill {
  padding: 0.18rem 0.6rem;
  border: 1px solid var(--bp-color-accent-info);
  border-radius: 999px;
  color: var(--bp-color-accent-info);
  font-weight: 600;
  font-size: 0.8rem;
}
.bp_declaration_card_name {
  font-weight: 600;
  overflow-wrap: anywhere;
}
.bp_declaration_card_hint {
  color: var(--bp-color-text-muted);
  font-size: 0.8rem;
}
.bp_declaration_card_body {
  min-width: 0;
  padding: 0.9rem 1rem;
}
.bp_declaration_card > .bp_source_link {
  display: inline-block;
  padding: 0 1rem 0.7rem;
}
.bp_declaration_card_body > code.hl.lean.block {
  max-width: 100%;
  overflow-x: auto;
  white-space: pre;
  line-height: 1.5;
  font-size: 0.9rem;
}
/* Text labels carry provenance; colour provides a redundant visual cue. */
.bp_declaration_card[data-provenance="Kernel"] .bp_declaration_card_pill {
  background: #fef3c7; color: #92400e;
}
.bp_declaration_card[data-provenance="Theorems"] .bp_declaration_card_pill {
  background: #ede9fe; color: #5b21b6;
}
.bp_declaration_card[data-provenance="Traces"] .bp_declaration_card_pill {
  background: #e0f2fe; color: #075985;
}
.bp_declaration_card[data-provenance="Veil model"] .bp_declaration_card_pill {
  background: #dcfce7; color: #166534;
}
.bp_declaration_card[data-provenance="Lean spec"] .bp_declaration_card_pill {
  background: #e0e7ff; color: #3730a3;
}
.bp_declaration_card[data-provenance="LeanPi"] .bp_declaration_card_pill {
  background: #dbeafe; color: #1e40af;
}
/* Keep Blueprint's heading status but hide its duplicate signature panel. */
.bp_wrapper:has(> .bp_content .bp_declaration_card) + .bp_code_panel_wrapper {
  display: none;
}
@media (max-width: 640px) {
  .bp_declaration_card > summary { padding: 0.55rem 0.65rem; }
  .bp_declaration_card_body { padding: 0.65rem; }
}
"#

private def provenanceForSource (sourcePath : String) : String :=
  if (sourcePath.splitOn "/SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/LockModel.lean").length > 1 ||
      (sourcePath.splitOn "/SRC/LEAN/PROOF/LeanPiProofs/Models/ConfigLockKernel.lean").length > 1 ||
      (sourcePath.splitOn "/SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockKernel.lean").length > 1 ||
      (sourcePath.splitOn "/SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockRefines.lean").length > 1 then "Lean spec"
  else if (sourcePath.splitOn "/SRC/LEAN/SPEC/LeanPiSpec/Definitions/Runtime/").length > 1 then "Lean spec"
  else if (sourcePath.splitOn "/SRC/LEAN/SPEC/LeanPiSpec/").length > 1 then "Veil model"
  else if (sourcePath.splitOn "Theorems.lean").length > 1 then "Theorems"
  else if (sourcePath.splitOn "Traces.lean").length > 1 then "Traces"
  else if (sourcePath.splitOn "/SRC/LEAN/CODE/LeanPi/Lifecycle.lean").length > 1 ||
      (sourcePath.splitOn "/SRC/LEAN/CODE/LeanPi/Lock.lean").length > 1 then "Kernel"
  else "LeanPi"

block_extension Block.declarationCard (name part sourcePath : String) where
  data := toJson (name, part, sourcePath)
  traverse _ _ _ := pure none
  extraCss := [declarationCardCss]
  toTeX := none
  toHtml := some <| fun _ goB _ data blocks => do
    let (name, part, sourcePath) :=
      (fromJson? (α := String × String × String) data).toOption.getD ("", "full", "")
    let shortName := (name.splitOn ".").getLast!
    let view := if part == "full" then "source" else part
    let provenance := provenanceForSource sourcePath
    let code ← blocks.mapM goB
    let sourceUrl := sourcePath.replace revisionPlaceholder (← sourceRevision)
    pure <| tag "details" #[("class", "bp_declaration_card"), ("open", ""), ("data-provenance", provenance)]
      (.seq #[
        tag "summary" #[("title", name)] (.seq #[
          tag "span" #[("class", "bp_declaration_card_pill")] (.text true provenance),
          tag "code" #[("class", "bp_declaration_card_name")] (.text true shortName),
          tag "span" #[("class", "bp_declaration_card_hint")]
            (.text true s!"{view} · hover names for types")
        ]),
        tag "div" #[("class", "bp_declaration_card_body")] (.seq code),
        tag "a" #[("class", "bp_source_link"), ("href", sourceUrl), ("data-declaration", name)]
          (.text true "Source file")
      ])

/-- Native Verso code block for an imported declaration, without source markers
or a hand-copied excerpt. Use `(lean := "...")` on the enclosing Blueprint node
for its compiled status and cross-references. -/
@[code_block]
def declaration : CodeBlockExpanderOf DeclarationConfig
  | cfg, contents => do
    unless contents.getString.trimAscii.isEmpty do
      throwErrorAt contents "Leave this block empty; its code comes from the imported declaration"
    let env ← getEnv
    let some idx := env.getModuleIdxFor? cfg.name
      | throwError "Import the module that defines {cfg.name}"
    let modName := env.header.moduleNames[idx.toNat]!
    let items ← loadModuleContent (Syntax.mkStrLit ".") modName.toString
    let hits := items.filter (·.defines.contains cfg.name)
    unless hits.size == 1 do
      throwError "Expected one highlighted command for {cfg.name} in {modName}, found {hits.size}"
    let some (originalPath, sourcePath) := moduleSource modName.toString
      | throwError "{cfg.name}: module '{modName}' has no repository source path"
    let original ← IO.FS.readFile (System.FilePath.mk originalPath)
    let normalized := hits[0]!.code.toString
    let code ← if (original.splitOn normalized.trimAscii.toString).length > 1 then
      pure hits[0]!.code
    else do
      let some (first, last) := hits[0]!.range
        | throwError "No original source range for {cfg.name}"
      let positions := FileMap.ofString original
      let source := (SubVerso.Compat.String.Pos.extract original
        (positions.ofPosition first) (positions.ofPosition last)).trimAscii.toString
      let leftTrim := (normalized.takeWhile Char.isWhitespace).toString.length
      let trimmed := normalized.trimAscii.toString
      let code := window hits[0]!.code leftTrim (leftTrim + trimmed.length)
      match sourceSpelling source code with
      | .ok code => pure code
      | .error reason => throwError
          "{cfg.name}: {reason}\nOriginal command: {repr source}\nHighlighted command: {repr code.toString}"
    let hl ← match declarationWindow env cfg.name cfg.part cfg.docstrings cfg.comments code with
      | .ok hl => pure hl
      | .error reason => throwError "{reason}"
    let source ← ``(ExternalCode.leanBlock (genre := Verso.Genre.Manual)
      $(quote hl) $(quote ({} : CodeConfig)))
    ``(Verso.Doc.Block.other
      (Block.declarationCard $(quote cfg.name.toString) $(quote cfg.part) $(quote sourcePath)) #[$source])

private def mathCodeCss : String := r#"
.content-wrapper p > code:not(.bp_math) { overflow-wrap: anywhere; white-space: normal; }
.content-wrapper:has(.bp_math_code) { max-width: 90rem; }
/* Apply at every section depth: a `##` subsection is a nested `section`, and capping
   it would squeeze its math/code pairs into the prose column. */
.content-wrapper:has(.bp_math_code) section { max-width: none; }
.content-wrapper:has(.bp_math_code) section > :not(.bp_wrapper):not(section) {
  max-width: 75ch;
  margin-left: auto;
  margin-right: auto;
}
.bp_math_code {
  display: grid;
  grid-template-columns: minmax(18rem, 0.85fr) minmax(0, 1.15fr);
  gap: 1.5rem;
  align-items: start;
}
.bp_math_code > div { min-width: 0; }
.bp_math_code .bp_declaration_card { margin-top: 0; }
.bp_math_code .bp_pair_prose,
.bp_math_code .bp_pair_prose p,
.bp_math_code .bp_pair_prose li {
  font-family: Georgia, "Times New Roman", serif;
  line-height: 1.7;
}
.bp_math_code .bp_declaration_card_body > code.hl.lean.block {
  white-space: pre-wrap;
  overflow-wrap: anywhere;
}
.bp_math_code .katex-display { overflow-x: auto; overflow-y: hidden; padding: 0.2rem 0; }
@media (max-width: 1050px) {
  .bp_math_code { grid-template-columns: minmax(0, 1fr); }
  .bp_math_code .bp_pair_prose { order: -1; }
}
"#

block_extension Block.mathCode where
  traverse _ _ _ := pure none
  extraCss := [mathCodeCss]
  toTeX := none
  toHtml := some <| fun _ goB _ _ blocks => do
    let some source := blocks[0]?
      | Verso.reportError "A math/code pair requires a source block" *> pure .empty
    let code ← goB source
    let prose ← (blocks.drop 1).mapM goB
    pure <| tag "div" #[("class", "bp_math_code")] (.seq #[
      tag "div" #[("class", "bp_pair_prose")] (.seq prose),
      tag "div" #[("class", "bp_source")] code])

/-- Pair mathematical prose with imported source, retaining declaration view options. -/
@[directive]
def pair : DirectiveExpanderOf DeclarationConfig
  | cfg, contents => do
    let source ← declaration cfg (Syntax.mkStrLit "")
    let prose ← contents.mapM elabBlock
    ``(Verso.Doc.Block.other Block.mathCode #[ $source, $[$prose],* ])

/-! ## Live SubVerso highlighting for line ranges and Veil specifications

Every Lean snippet in the book (including private declarations, `#guard` and `#guard_msgs`
pins, and Veil models in `LeanPiSpec`) uses SubVerso's `Highlighted` AST, with live token
hovers except where noted below. Standard `CODE.LeanPi.*` and `SPEC.LeanPiSpec.Definitions.Models.LockModel` modules load through Lake's
`:highlighted` facet. Veil specification and refinement modules (`Smoke`, `Lifecycle`,
`ConfigLock`, `AuthLock`, `ConfigLockAll`, `ConfigLockKernel`) extract once with `cvc5`'s
shared library loaded and cache the resulting SubVerso JSON under
`docs/.lake/build/highlighted/` keyed on toolchain, manifests, and sources, so warm builds and
cached CI runs never re-run model checking or SMT checks. Snippets from `AuthLockKernel` and
`AuthLockRefines` show the checked source text without hovers (see `isPlainSourceModule`). -/

private def sliceLines (content : String) (startLine endLine : Nat) : Except String String := do
  if startLine == 0 || endLine < startLine then
    throw s!"Invalid line range {startLine}-{endLine}"
  let lines := (content.splitOn "\n").toArray
  if endLine > lines.size then
    throw s!"Line range {startLine}-{endLine} exceeds file length ({lines.size} lines)"
  pure (String.intercalate "\n" (lines.extract (startLine - 1) endLine).toList)

private def fnv1a64Hex (s : String) : String := Id.run do
  let mut h : UInt64 := 0xcbf29ce484222325
  for b in s.toUTF8 do
    h := h ^^^ b.toUInt64
    h := h * 0x100000001b3
  let digits := "0123456789abcdef".toList.toArray
  let mut out := ""
  for i in [:16] do
    let shift : UInt64 := ((15 - i) * 4).toUInt64
    let nib := ((h >>> shift) &&& 0xf).toNat
    out := out.push digits[nib]!
  return out

#guard fnv1a64Hex "" == "cbf29ce484222325"
#guard fnv1a64Hex "hello" == "a430d84680aabd0b"

/-- Read and checksum-verify a repository-relative slice from `docs/`'s parent directory. -/
private def readVerifiedSlice (repoPath : String) (startLine endLine : Nat) (expectedHash : String) :
    IO (String × String) := do
  if repoPath.startsWith "/" || repoPath.startsWith "../" ||
      (repoPath.splitOn "/../").length > 1 || repoPath == ".." then
    throw <| IO.userError s!"rangePair: path must be repository-relative without '..': {repoPath}"
  let filePath : System.FilePath := ".." / repoPath
  unless (← filePath.pathExists) do
    throw <| IO.userError s!"rangePair: repository file not found at {filePath}"
  let content ← IO.FS.readFile filePath
  let code ← match sliceLines content startLine endLine with
    | .ok s => pure s
    | .error err => throw <| IO.userError s!"rangePair ({repoPath}): {err}"
  let actualHash := fnv1a64Hex code
  unless actualHash == expectedHash do
    throw <| IO.userError
      s!"rangePair ({repoPath}:{startLine}-{endLine}): FNV-1a checksum mismatch (expected {expectedHash}, got {actualHash})"
  return (content, code)

private def repoPathToModule (repoPath : String) : Except String String := do
  unless repoPath.endsWith ".lean" do
    throw s!"Expected a .lean source file, got {repoPath}"
  unless repoPath.startsWith "SRC/LEAN/" do
    throw s!"Expected a source file under SRC/LEAN/, got {repoPath}"
  let path := (repoPath.drop "SRC/LEAN/".length).toString
  let stem := SubVerso.Compat.String.take path (path.length - 5)
  pure (stem.replace "/" ".")

private def isVeilSpecModule (modName : String) : Bool :=
  modName == "SPEC.LeanPiSpec.Definitions.Models.Smoke" ||
  modName == "SPEC.LeanPiSpec.Definitions.Models.Lifecycle" ||
  modName == "SPEC.LeanPiSpec.Definitions.Models.ConfigLock" ||
  modName == "SPEC.LeanPiSpec.Definitions.Models.AuthLock" ||
  modName == "SPEC.LeanPiSpec.Definitions.Models.ConfigLockAll" ||
  modName == "PROOF.LeanPiProofs.Models.ConfigLockKernel"

private def veilSpecDepSources : String → List String
  | "SPEC.LeanPiSpec.Definitions.Models.Smoke" | "SPEC.LeanPiSpec.Definitions.Models.ConfigLockAll" => []
  | "SPEC.LeanPiSpec.Definitions.Models.Lifecycle" => ["../SRC/LEAN/CODE/LeanPi/Lifecycle.lean"]
  | "SPEC.LeanPiSpec.Definitions.Models.ConfigLock" =>
      ["../SRC/LEAN/CODE/LeanPi/Lock.lean", "../SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/LockModel.lean"]
  | "SPEC.LeanPiSpec.Definitions.Models.AuthLock" =>
      ["../SRC/LEAN/CODE/LeanPi/Lock.lean", "../SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/LockModel.lean", "../SRC/LEAN/SPEC/LeanPiSpec/SECONDARY_SPECS/Slow/AuthLockThreshold.lean"]
  | "PROOF.LeanPiProofs.Models.ConfigLockKernel" =>
      ["../SRC/LEAN/CODE/LeanPi/Lock.lean", "../SRC/LEAN/PROOF/LeanPiProofs/Code/LockTheorems.lean", "../SRC/LEAN/SPEC/LeanPiSpec/Definitions/Runtime/Lock.lean",
       "../SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLockSystem.lean", "../SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/LockModel.lean",
       "../SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/ConfigLockAll.lean"]
  | _ => []

private def veilSpecDepTargets : String → Array String
  | "SPEC.LeanPiSpec.Definitions.Models.Smoke" | "SPEC.LeanPiSpec.Definitions.Models.ConfigLockAll" => #["cvc5", "Veil"]
  | "SPEC.LeanPiSpec.Definitions.Models.Lifecycle" => #["cvc5", "Veil", "CODE.LeanPi.Lifecycle"]
  | "SPEC.LeanPiSpec.Definitions.Models.ConfigLock" | "SPEC.LeanPiSpec.Definitions.Models.AuthLock" => #["cvc5", "Veil", "SPEC.LeanPiSpec.Definitions.Models.LockModel"]
  | "PROOF.LeanPiProofs.Models.ConfigLockKernel" =>
      #["cvc5", "Veil", "PROOF.LeanPiProofs.Code.LockTheorems", "SPEC.LeanPiSpec.Definitions.Models.LockModel",
        "SPEC.LeanPiSpec.Definitions.Models.ConfigLockAll", "SPEC.LeanPiSpec.Definitions.Models.ConfigLockSystem"]
  | _ => #["cvc5", "Veil"]

private def veilSpecCacheKey (modName repoPath : String) : IO String := do
  let mut parts : Array String := #["v1", modName, repoPath]
  let files :=
    ["lean-toolchain", "lake-manifest.json", "../SRC/LEAN/lake-manifest.json",
     ".lake/packages/subverso/ExtractModule.lean", "../" ++ repoPath] ++
    veilSpecDepSources modName
  for f in files do
    let content ← IO.FS.readFile (System.FilePath.mk f)
    parts := parts.push s!"{f}:{content.utf8ByteSize}:{fnv1a64Hex content}"
  return String.intercalate "\n" parts.toList

private def hlJsonPath (modName : String) : System.FilePath :=
  let parts := modName.splitOn "."
  let base := parts.foldl (init := (".lake" : System.FilePath) / "build" / "highlighted") (· / ·)
  base.addExtension "json"

private def readHighlightedModuleFile (path : System.FilePath) : IO (Array SubVerso.Module.ModuleItem) := do
  let raw ← IO.FS.readFile path
  let json ← match Json.parse raw with
    | .ok v => pure v
    | .error err => throw <| IO.userError s!"Invalid SubVerso JSON in {path}: {err}"
  match SubVerso.Module.Module.fromJson? json with
  | .ok val => pure val.items
  | .error err => throw <| IO.userError s!"Could not deserialize SubVerso JSON in {path}: {err}"

private def runElanInDocs (toolchain : String) (args : Array String) : IO Unit := do
  let lakeVars :=
    #["LAKE", "LAKE_HOME", "LAKE_PKG_URL_MAP",
      "LEAN_SYSROOT", "LEAN_AR", "LEAN_PATH", "LEAN_SRC_PATH",
      "LEAN", "ELAN", "ELAN_HOME", "LEAN_GITHASH",
      "ELAN_TOOLCHAIN", "DYLD_LIBRARY_PATH", "LD_LIBRARY_PATH"]
  let res ← IO.Process.output {
    cmd := "elan"
    args := #["run", "--install", toolchain] ++ args
    cwd := "."
    env := lakeVars.map (·, none)
  }
  unless res.exitCode == 0 do
    throw <| IO.userError
      s!"SubVerso extraction command failed (exit {res.exitCode}): elan run --install {toolchain} {" ".intercalate args.toList}\nstdout:\n{res.stdout}\nstderr:\n{res.stderr}"

private def extractVeilSpecCached (modName repoPath : String) :
    IO (Array SubVerso.Module.ModuleItem) := do
  let hlFile := hlJsonPath modName
  let keyFile := hlFile.withExtension "spec-key"
  let key ← veilSpecCacheKey modName repoPath
  let cacheValid : IO Bool := do
    if (← hlFile.pathExists) && (← keyFile.pathExists) then
      return (← IO.FS.readFile keyFile).trimAscii.toString == key
    else
      return false
  if ← cacheValid then
    return ← readHighlightedModuleFile hlFile
  let toolchainPath : System.FilePath := "lean-toolchain"
  let toolchain := (← IO.FS.readFile toolchainPath).trimAscii.toString
  let lockHandle ← IO.FS.Handle.mk toolchainPath .read
  lockHandle.lock (exclusive := true)
  try
    if ← cacheValid then
      return ← readHighlightedModuleFile hlFile
    runElanInDocs toolchain (#["lake", "build"] ++ veilSpecDepTargets modName)
    let cvc5Ext := if System.Platform.isOSX then "dylib" else "so"
    let cvc5Lib : System.FilePath :=
      ".lake" / "packages" / "cvc5" / ".lake" / "build" / "lib" / s!"libcvc5_cvc5.{cvc5Ext}"
    let mut leanArgs : Array String := #["lake", "env", "lean"]
    if ← cvc5Lib.pathExists then
      leanArgs := leanArgs.push s!"--load-dynlib={cvc5Lib}"
    if let some parent := hlFile.parent then
      IO.FS.createDirAll parent
    let tmpFile := hlFile.withExtension "json.tmp"
    leanArgs := leanArgs ++ #["--run", ".lake/packages/subverso/ExtractModule.lean", modName, tmpFile.toString]
    runElanInDocs toolchain leanArgs
    IO.FS.rename tmpFile hlFile
    IO.FS.writeFile keyFile (key ++ "\n")
  finally
    lockHandle.unlock
  readHighlightedModuleFile hlFile

private def loadModuleItemsForRange (modName repoPath : String) :
    DocElabM (Array SubVerso.Module.ModuleItem) := do
  if !isVeilSpecModule modName then
    return ← loadModuleContent (Syntax.mkStrLit ".") modName
  let modId := modName.toName
  if let some ms := (loadedModulesExt.getState (← getEnv))["."]?.getD {} |>.find? modId then
    if let some cached := ms[([] : List String)]? then
      return cached
  let items ← match ← liftM (m := IO) (extractVeilSpecCached modName repoPath).toBaseIO with
    | .ok xs => pure xs
    | .error err => throwError "{err}"
  modifyEnv fun env =>
    loadedModulesExt.modifyState env fun st =>
      st.alter "." fun ms =>
        let ms := ms.getD {}
        let forMod := ms.find? modId |>.getD {}
        some (ms.insert modId (forMod.insert ([] : List String) items))
  return items

private def isIdentSegment (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs =>
    (c.isAlpha || c == '_') &&
      cs.all (fun ch => ch.isAlphanum || ch == '_' || ch == '\'')

/-- Whether a slice card title is a dotted Lean declaration name (such as `LeanPi.Session.insert`). -/
private def isDeclarationTitle (title : String) : Bool :=
  let parts := title.splitOn "."
  parts.length ≥ 2 && parts.all isIdentSegment

#guard isDeclarationTitle "LeanPi.Session.insert" == true
#guard isDeclarationTitle "LeanPi.Settings.mintAccess" == true
#guard isDeclarationTitle "LeanPi.Interactive.refusedWhileRunning" == true
#guard isDeclarationTitle "veil module Smoke" == false
#guard isDeclarationTitle "LockModel.authStep & configStep" == false

private def dropPrivatePrefix : List String → List String
  | [] => []
  | p :: ps =>
    if !p.isEmpty && p.toList.all Char.isDigit then ps
    else dropPrivatePrefix ps

/-- Normalize a SubVerso `defines` name to its user-facing declaration name, stripping
`_private.<...>.<n>.` prefixes whether `String.toName` parsed `<n>` as numeric or string. -/
private def definedUserName (n : Name) : String :=
  let s := (Lean.privateToUserName n).toString
  if s.startsWith "_private." then
    let rest := dropPrivatePrefix ((s.splitOn ".").drop 1)
    if rest.isEmpty then s else ".".intercalate rest
  else s

#guard definedUserName (`LeanPi.Interactive.refusedWhileRunning) == "LeanPi.Interactive.refusedWhileRunning"
#guard definedUserName ("_private.CODE.LeanPi.Settings.0.LeanPi.Settings.mintAccess".toName) == "LeanPi.Settings.mintAccess"

private def lineStartCharOffset (content : String) (startLine : Nat) : Nat := Id.run do
  let lines := (content.splitOn "\n").toArray
  let mut offset := 0
  for i in [:startLine - 1] do
    offset := offset + (lines[i]?.getD "").length + 1
  return offset

private def posCharOffset (content : String) (pos : Lean.Position) : Nat :=
  let fm := FileMap.ofString content
  (SubVerso.Compat.String.Pos.extract content 0 (fm.ofPosition pos)).length

private def lineColAt (base : Lean.Position) (text : String) (charOffset : Nat) : Nat × Nat := Id.run do
  let prefix_ := SubVerso.Compat.String.take text charOffset
  let mut line := base.line
  let mut col := base.column
  for c in prefix_.toList do
    if c == '\n' then
      line := line + 1
      col := 0
    else
      col := col + 1
  return (line, col)

/-- Extract the SubVerso `Highlighted` slice matching exact lines `[startLine, endLine]`
by source position, rejecting ambiguous matches and checking declaration identity when
`title` is a dotted Lean declaration name. -/
private def highlightedLineSlice (items : Array SubVerso.Module.ModuleItem)
    (content : String) (startLine endLine : Nat) (expected title label : String) :
    Except String Highlighted := do
  let mut selectedItems : Array SubVerso.Module.ModuleItem := #[]
  let mut prevEndPos : Lean.Position := { line := 1, column := 0 }
  let mut chunkStartPos : Option Lean.Position := none
  let mut prefixCharLen : Nat := 0
  for item in items do
    match item.range with
    | none =>
      if startLine == 1 then
        if chunkStartPos.isNone then
          chunkStartPos := some prevEndPos
        selectedItems := selectedItems.push item
      else if chunkStartPos.isNone then
        prefixCharLen := prefixCharLen + item.code.toString.length
    | some (_, stopPos) =>
      if stopPos.line >= startLine && prevEndPos.line <= endLine then
        if chunkStartPos.isNone then
          chunkStartPos := some prevEndPos
        selectedItems := selectedItems.push item
      else if chunkStartPos.isNone then
        prefixCharLen := prefixCharLen + item.code.toString.length
      prevEndPos := stopPos
  if selectedItems.isEmpty then
    throw s!"{label}: no SubVerso items cover lines {startLine}-{endLine}"
  if isDeclarationTitle title then
    let defined := selectedItems.foldl (init := #[]) fun acc it =>
      acc ++ it.defines.map definedUserName
    unless defined.contains title do
      throw s!"{label}: titled with declaration '{title}', which is not defined in lines {startLine}-{endLine} (found {defined.toList})"
  let basePos := chunkStartPos.getD { line := 1, column := 0 }
  let combined := Highlighted.seq (selectedItems.map (·.code))
  let combinedStr := combined.toString
  let sliceStartChar := lineStartCharOffset content startLine
  let chunkStartChar := posCharOffset content basePos
  let matchesAt (charOff : Nat) : Option Highlighted :=
    if charOff + expected.length <= combinedStr.length then
      let hl := window combined charOff (charOff + expected.length)
      if hl.toString == expected then
        let (ln, col) := lineColAt basePos combinedStr charOff
        if ln == startLine && col == 0 then some hl else none
      else none
    else none
  if sliceStartChar >= chunkStartChar then
    if let some hl := matchesAt (sliceStartChar - chunkStartChar) then
      return hl
  if sliceStartChar >= prefixCharLen then
    if let some hl := matchesAt (sliceStartChar - prefixCharLen) then
      return hl
  -- Fallback: locate all occurrences of `expected` in `combinedStr` and keep only exact
  -- `(startLine, col 0)` matches, rejecting any ambiguity.
  let parts := combinedStr.splitOn expected
  if parts.length < 2 then
    throw s!"{label}: source slice for lines {startLine}-{endLine} not found in SubVerso output"
  let mut cursor : Nat := 0
  let mut positioned : Array Highlighted := #[]
  for seg in parts.dropLast do
    cursor := cursor + seg.length
    if let some hl := matchesAt cursor then
      positioned := positioned.push hl
    cursor := cursor + expected.length
  if positioned.size == 1 then
    return positioned[0]!
  if positioned.size > 1 || parts.length > 2 then
    throw s!"{label}: ambiguous SubVerso match for lines {startLine}-{endLine}"
  throw s!"{label}: SubVerso match for lines {startLine}-{endLine} does not align with source position"

structure SliceCardData where
  name : String
  repoPath : String
  startLine : Nat
  endLine : Nat
  hash : String
  /-- False when the card shows the checked source text without hovers. -/
  hovers : Bool := true
deriving Repr, Inhabited, ToJson, FromJson, Quote

block_extension Block.sliceCard (data : SliceCardData) where
  data := toJson data
  traverse _ _ _ := pure none
  extraCss := [declarationCardCss]
  toTeX := none
  toHtml := some <| fun _ goB _ json blocks => do
    match fromJson? (α := SliceCardData) json with
    | .error err =>
      Verso.reportError s!"Malformed sliceCard data: {err}"
      pure .empty
    | .ok d =>
      let _ ← readVerifiedSlice d.repoPath d.startLine d.endLine d.hash
      let provenance := provenanceForSource ("/" ++ d.repoPath)
      let rev ← sourceRevision
      let sourceUrl :=
        (repositorySourceUrl ++ d.repoPath).replace revisionPlaceholder rev ++
          s!"#L{d.startLine}-L{d.endLine}"
      let code ← blocks.mapM goB
      pure <| tag "details" #[("class", "bp_declaration_card"), ("open", ""), ("data-provenance", provenance)]
        (.seq #[
          tag "summary" #[("title", s!"{d.repoPath}:{d.startLine}-{d.endLine}")] (.seq #[
            tag "span" #[("class", "bp_declaration_card_pill")] (.text true provenance),
            tag "code" #[("class", "bp_declaration_card_name")] (.text true d.name),
            tag "span" #[("class", "bp_declaration_card_hint")]
              (.text true s!"lines {d.startLine}-{d.endLine} · {if d.hovers then "hover names for types" else "source text, no hovers"}")
          ]),
          tag "div" #[("class", "bp_declaration_card_body")] (.seq code),
          tag "a" #[("class", "bp_source_link"), ("href", sourceUrl)]
            (.text true "Source file")
        ])

structure RangePairConfig where
  name : String
  path : String
  startLine : Nat
  endLine : Nat
  hash : String
deriving Inhabited

instance {m : Type → Type} [Monad m] [MonadError m] [MonadLiftT CoreM m] :
    Verso.ArgParse.FromArgs RangePairConfig m where
  fromArgs := RangePairConfig.mk
     <$> .positional `name .string
     <*> .named `path .string false
     <*> .named `startLine .nat false
     <*> .named `endLine .nat false
     <*> .named `hash .string false

/-- Modules whose cards show the checked source text without hovers. Hovers for them need
`SPEC.LeanPiSpec.Definitions.Models.AuthLockAll` built, and that build peaks near 27 GB of memory, above the 16 GB
GitHub runner that publishes the book. -/
private def isPlainSourceModule (modName : String) : Bool :=
  modName == "PROOF.LeanPiProofs.Models.AuthLockKernel" || modName == "PROOF.LeanPiProofs.Models.AuthLockRefines"

private def loadHighlightedSliceCard (cfg : RangePairConfig) : DocElabM (TSyntax `term) := do
  let (content, expected) ← match ← liftM (m := IO) (readVerifiedSlice cfg.path cfg.startLine cfg.endLine cfg.hash).toBaseIO with
    | .ok res => pure res
    | .error err => throwError "{err}"
  let modName ← match repoPathToModule cfg.path with
    | .ok m => pure m
    | .error err => throwError "{err}"
  let hovers := !isPlainSourceModule modName
  let hl ← if hovers then do
      let items ← loadModuleItemsForRange modName cfg.path
      match highlightedLineSlice items content cfg.startLine cfg.endLine expected cfg.name s!"{cfg.name} ({cfg.path})" with
      | .ok h => pure h
      | .error err => throwError "{err}"
    else do
      let short := (cfg.name.splitOn ".").getLast!
      let declares (n : String) : Bool :=
        ["theorem", "lemma", "def", "abbrev"].any fun kw =>
          ((expected.splitOn s!"{kw} {n}").drop 1).any fun rest =>
            rest.isEmpty || !(rest.front.isAlphanum || rest.front == '_' || rest.front == '\'')
      if isDeclarationTitle cfg.name && !(declares cfg.name || declares short) then
        throwError "{cfg.name} ({cfg.path}): lines {cfg.startLine}-{cfg.endLine} do not declare '{short}'"
      pure (Highlighted.text expected)
  let source ← ``(ExternalCode.leanBlock (genre := Verso.Genre.Manual)
    $(quote hl) $(quote ({} : CodeConfig)))
  let d : SliceCardData := {
    name := cfg.name
    repoPath := cfg.path
    startLine := cfg.startLine
    endLine := cfg.endLine
    hash := cfg.hash
    hovers := hovers
  }
  ``(Verso.Doc.Block.other (Block.sliceCard $(quote d)) #[$source])

/-- Pair prose with a live, hover-enabled SubVerso slice of a repository Lean module
(private declarations, `#guard` / `#guard_msgs` pins, or Veil models in `LeanPiSpec`). -/
@[directive]
def rangePair : DirectiveExpanderOf RangePairConfig
  | cfg, contents => do
    let card ← loadHighlightedSliceCard cfg
    let prose ← contents.mapM elabBlock
    ``(Verso.Doc.Block.other Block.mathCode #[ $card, $[$prose],* ])

/-- Standalone live SubVerso card for a line range in a repository Lean module. -/
@[directive]
def rangeCard : DirectiveExpanderOf RangePairConfig
  | cfg, _contents => loadHighlightedSliceCard cfg

/-! ## Run lifecycle state diagram -/

private def diagramCss : String := r#"
figure.lp_diagram {
  max-width: 54rem !important;
  margin: 1.5rem auto;
  padding: 0.9rem 1rem;
  border: 1px solid var(--bp-color-border, #d0d7de);
  border-radius: 0.7rem;
  background: var(--bp-color-surface, #ffffff);
}
figure.lp_diagram svg {
  display: block;
  width: 100%;
  height: auto;
  margin: 0 auto;
}
figure.lp_diagram figcaption {
  margin-top: 0.75rem;
  font-size: 0.88rem;
  line-height: 1.5;
  color: var(--bp-color-text-muted, #475569);
  text-align: center;
}
"#

private def lifecycleDiagramSvg : String := r##"
<figure class="lp_diagram">
  <svg viewBox="0 0 880 375" role="img" aria-label="Run lifecycle kernel state transitions" xmlns="http://www.w3.org/2000/svg">
    <defs>
      <marker id="lp-arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">
        <path d="M 0 1 L 10 5 L 0 9 z" fill="#334155"/>
      </marker>
      <marker id="lp-arrow-red" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">
        <path d="M 0 1 L 10 5 L 0 9 z" fill="#b91c1c"/>
      </marker>
    </defs>

    <!-- Idle -->
    <rect x="24" y="146" width="165" height="80" rx="10" fill="#f8fafc" stroke="#334155" stroke-width="2"/>
    <text x="106" y="175" text-anchor="middle" font-size="14" font-weight="700" fill="#0f172a">Idle</text>
    <text x="106" y="195" text-anchor="middle" font-size="11.5" fill="#475569">busy = false</text>
    <text x="106" y="211" text-anchor="middle" font-size="11.5" fill="#475569">manual = false</text>

    <!-- Running -->
    <rect x="336" y="64" width="212" height="94" rx="10" fill="#eff6ff" stroke="#1d4ed8" stroke-width="2"/>
    <text x="442" y="90" text-anchor="middle" font-size="14" font-weight="700" fill="#1e3a8a">Prompt Run Active</text>
    <text x="442" y="110" text-anchor="middle" font-size="11.5" fill="#1e40af">busy = true, manual = false</text>
    <text x="442" y="128" text-anchor="middle" font-size="11" fill="#334155">record r holds r in pendingBash</text>
    <text x="442" y="144" text-anchor="middle" font-size="11" fill="#334155">abort sets abortRequested = true</text>

    <!-- Flushing -->
    <rect x="656" y="64" width="200" height="94" rx="10" fill="#fefce8" stroke="#a16207" stroke-width="2"/>
    <text x="756" y="90" text-anchor="middle" font-size="14" font-weight="700" fill="#854d0e">Flushing Held Bash</text>
    <text x="756" y="110" text-anchor="middle" font-size="11.5" fill="#854d0e">busy = true, pendingBash = []</text>
    <text x="756" y="128" text-anchor="middle" font-size="11" fill="#475569">effect: flush held none</text>
    <text x="756" y="144" text-anchor="middle" font-size="11" fill="#475569">caller writes records, retries</text>

    <!-- Manual Compaction -->
    <rect x="336" y="246" width="212" height="88" rx="10" fill="#f0fdf4" stroke="#15803d" stroke-width="2"/>
    <text x="442" y="272" text-anchor="middle" font-size="14" font-weight="700" fill="#14532d">Manual Compaction</text>
    <text x="442" y="292" text-anchor="middle" font-size="11.5" fill="#166534">busy = false, manual = true</text>
    <text x="442" y="310" text-anchor="middle" font-size="11" fill="#334155">compactGen increments</text>
    <text x="442" y="325" text-anchor="middle" font-size="11" fill="#334155">start -> rejectedCompacting</text>

    <!-- Idle -> Running -->
    <path d="M 189 162 C 242 126, 278 102, 333 94" fill="none" stroke="#334155" stroke-width="1.8" marker-end="url(#lp-arrow)"/>
    <text x="248" y="92" text-anchor="middle" font-size="11.5" font-weight="600" fill="#0f172a">start</text>
    <text x="248" y="107" text-anchor="middle" font-size="10.5" fill="#475569">-> started</text>

    <!-- Running -> Idle -->
    <path d="M 336 138 C 282 162, 244 176, 192 182" fill="none" stroke="#334155" stroke-width="1.8" marker-end="url(#lp-arrow)"/>
    <text x="272" y="194" text-anchor="middle" font-size="10.5" font-weight="600" fill="#0f172a">settle / fail -> settled b</text>
    <text x="272" y="208" text-anchor="middle" font-size="10.5" fill="#475569">abandon -> none</text>

    <!-- Running self-loop -->
    <path d="M 392 64 C 392 32, 492 32, 492 61" fill="none" stroke="#1d4ed8" stroke-width="1.6" marker-end="url(#lp-arrow)"/>
    <text x="442" y="20" text-anchor="middle" font-size="11.5" font-weight="600" fill="#1e3a8a">settle (queued, !stopped) -> continue</text>

    <!-- Running -> Flushing -->
    <path d="M 548 94 L 653 94" fill="none" stroke="#334155" stroke-width="1.8" marker-end="url(#lp-arrow)"/>
    <text x="601" y="84" text-anchor="middle" font-size="10" font-weight="600" fill="#0f172a">settle / fail (writeHeld)</text>
    <text x="601" y="109" text-anchor="middle" font-size="10" fill="#475569">pendingBash != []</text>

    <!-- Flushing -> Running -->
    <path d="M 656 134 L 551 134" fill="none" stroke="#334155" stroke-width="1.8" marker-end="url(#lp-arrow)"/>
    <text x="601" y="151" text-anchor="middle" font-size="10.5" fill="#475569">next settle / fail</text>

    <!-- Idle -> Manual Compaction -->
    <path d="M 189 208 C 242 246, 278 270, 333 278" fill="none" stroke="#334155" stroke-width="1.8" marker-end="url(#lp-arrow)"/>
    <text x="272" y="246" text-anchor="middle" font-size="11" font-weight="600" fill="#0f172a">compactBegin true</text>
    <text x="272" y="260" text-anchor="middle" font-size="10.5" fill="#475569">-> compactionBegan gen</text>

    <!-- Manual Compaction -> Idle -->
    <path d="M 336 314 C 248 320, 168 286, 130 229" fill="none" stroke="#334155" stroke-width="1.8" marker-end="url(#lp-arrow)"/>
    <text x="218" y="348" text-anchor="middle" font-size="11" font-weight="600" fill="#0f172a">compactEnd gen (gen = compactGen)</text>

    <!-- Mutual exclusion callout -->
    <path d="M 442 161 L 442 243" fill="none" stroke="#b91c1c" stroke-width="1.6" stroke-dasharray="5 4" marker-start="url(#lp-arrow-red)" marker-end="url(#lp-arrow-red)"/>
    <rect x="362" y="187" width="160" height="30" rx="5" fill="#fef2f2" stroke="#fca5a5" stroke-width="1.2"/>
    <text x="442" y="206" text-anchor="middle" font-size="11" font-weight="700" fill="#991b1b">L2: never both true</text>
  </svg>
  <figcaption>The main admission states of <code>LifecycleState</code> and the events that move between them under <code>Variant.real</code>. Queueing, draining, and clearing operate in any state without changing <code>busy</code> or <code>manual</code>.</figcaption>
</figure>
"##

block_extension Block.svgFigure (html : String) where
  data := toJson html
  traverse _ _ _ := pure none
  extraCss := [diagramCss]
  toTeX := none
  toHtml := some fun _ _ _ data _ => do
    let html := (fromJson? (α := String) data).toOption.getD ""
    pure (.text false html)

block_extension Block.lifecycleDiagram where
  data := .null
  traverse _ _ _ := pure none
  extraCss := [diagramCss]
  toTeX := none
  toHtml := some fun _ _ _ _ _ => pure (.text false lifecycleDiagramSvg)

@[directive]
def lifecycleDiagram : DirectiveExpanderOf Unit
  | _, _ => ``(Verso.Doc.Block.other Block.lifecycleDiagram #[])

end LeanPiDocs
