import VersoSlides
import LeanPiSlides

open Verso Doc Output Html
open VersoSlides
open LeanPiSlidesData

private def leanKeywords : List String := [
  "abbrev", "action", "after_init", "axiom", "by", "cases", "class", "def",
  "deriving", "do", "else", "end", "enum", "example", "for", "fun", "if",
  "immutable", "import", "in", "individual", "inductive", "instance",
  "invariant", "lemma", "let", "match", "module", "mut", "namespace",
  "noncomputable", "opaque", "open", "private", "procedure", "protected",
  "public", "repeat", "require", "return", "safety", "set_option", "structure",
  "temporal", "termination", "then", "theorem", "try", "type", "variable",
  "veil", "where", "with"
]

private def leanSorts : List String := [
  "Array", "Bool", "Char", "Except", "FilePath", "Fin", "IO", "Id", "Int",
  "Json", "List", "Nat", "Option", "Prop", "String", "Type", "Unit"
]

private def leanConsts : List String := [
  "False", "True", "false", "none", "ok", "error", "some", "true"
]

private def isIdentStart (c : Char) : Bool :=
  c.isAlpha || c == '_' || c == '#'

private def isIdentRest (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '?' || c == '!'

private def scanWhile (source : String) (start : String.Pos.Raw) (p : Char → Bool) :
    String.Pos.Raw :=
  Id.run do
    let mut pos := start
    while !pos.atEnd source do
      if p (pos.get source) then pos := pos.next source else break
    return pos

private def scanLineComment (source : String) (start : String.Pos.Raw) : String.Pos.Raw :=
  Id.run do
    let mut pos := start
    while !pos.atEnd source do
      if pos.get source == '\n' then break
      pos := pos.next source
    return pos

private def scanBlockComment (source : String) (start : String.Pos.Raw) : String.Pos.Raw :=
  Id.run do
    let mut pos := start.next source
    if !pos.atEnd source then pos := pos.next source
    let mut depth : Nat := 1
    while !pos.atEnd source && depth > 0 do
      let c := pos.get source
      let next := pos.next source
      if c == '/' && !next.atEnd source && next.get source == '-' then
        depth := depth + 1
        pos := next.next source
      else if c == '-' && !next.atEnd source && next.get source == '/' then
        depth := depth - 1
        pos := next.next source
      else
        pos := next
    return pos

private def scanString (source : String) (start : String.Pos.Raw) : String.Pos.Raw :=
  Id.run do
    let mut pos := start.next source
    let mut escaped := false
    while !pos.atEnd source do
      let c := pos.get source
      pos := pos.next source
      if escaped then escaped := false
      else if c == '\\' then escaped := true
      else if c == '"' then break
    return pos

private def highlightSource (source : String) : Html :=
  Id.run do
    let mut pos : String.Pos.Raw := 0
    let mut out : Array Html := #[]
    while !pos.atEnd source do
      let c := pos.get source
      let nextPos := pos.next source
      if c == '-' && !nextPos.atEnd source && nextPos.get source == '-' then
        let stop := scanLineComment source pos
        out := out.push <| tag "span" #[("class", "comment")] (.text true (pos.extract source stop))
        pos := stop
      else if c == '/' && !nextPos.atEnd source && nextPos.get source == '-' then
        let stop := scanBlockComment source pos
        out := out.push <| tag "span" #[("class", "comment")] (.text true (pos.extract source stop))
        pos := stop
      else if c == '"' then
        let stop := scanString source pos
        out := out.push <| tag "span" #[("class", "literal string")] (.text true (pos.extract source stop))
        pos := stop
      else if isIdentStart c then
        let stop := scanWhile source nextPos isIdentRest
        let txt := pos.extract source stop
        let cls :=
          if txt.startsWith "#" || leanKeywords.contains txt then "keyword"
          else if leanSorts.contains txt then "sort"
          else if leanConsts.contains txt then "const"
          else ""
        if cls.isEmpty then
          out := out.push (.text true txt)
        else
          out := out.push <| tag "span" #[("class", cls)] (.text true txt)
        pos := stop
      else if c.isDigit then
        let stop := scanWhile source nextPos fun ch => ch.isDigit || ch == '_'
        out := out.push <| tag "span" #[("class", "literal")] (.text true (pos.extract source stop))
        pos := stop
      else
        out := out.push (.text true (pos.extract source nextPos))
        pos := nextPos
    return tag "code" #[("class", "hl lean block lp-source-code")] (.seq out)

private def formatRanges (ranges : Array (Nat × Nat)) : String :=
  String.intercalate ", " <| ranges.toList.map fun (a, b) =>
    if a == b then s!"{a}" else s!"{a}-{b}"

private def renderBpHeading (spec : ExcerptSpec) : Html :=
  tag "div" #[("class", "lp-bp-heading")] (.seq #[
    tag "div" #[("class", "lp-bp-heading-left")] (.seq #[
      tag "span" #[("class", "lp-bp-kind")] (.text true spec.kind),
      tag "span" #[("class", "lp-bp-sep")] (.text true "·"),
      tag "code" #[("class", "lp-bp-name")] (.text true spec.title)
    ]),
    tag "span" #[("class", "lp-bp-meta")] (.text true spec.metaLabel)
  ])

private def renderDeclarationCard (spec : ExcerptSpec) (code : String) : Html :=
  let lineSummary := s!"lines {formatRanges spec.ranges}"
  let shortFile := (spec.repoPath.splitOn "/").getLast!
  tag "div" #[("class", "bp_declaration_card"), ("data-provenance", spec.provenance)] (.seq #[
    tag "div" #[("class", "bp_declaration_card_header")] (.seq #[
      tag "span" #[("class", "bp_declaration_card_pill")] (.text true spec.provenance),
      tag "code" #[("class", "bp_declaration_card_name")] (.text true shortFile),
      tag "span" #[("class", "bp_declaration_card_hint")] (.text true lineSummary)
    ]),
    tag "div" #[("class", "bp_declaration_card_body")] (highlightSource code)
  ])

private partial def expandBlocks (b : Block Slides) :
    StateT (Std.HashSet String) IO (Block Slides) :=
  b.rewriteOtherM
    (onInline := fun goI c cs => Inline.other c <$> cs.mapM goI)
    (onBlock := fun _goI goB container children => do
      match container with
      | .attr attrs =>
        match attrs.find? (·.1 == "data-bp-pair") with
        | some (_, id) =>
          let some spec := slideExcerpts.find? (·.id == id)
            | throw <| IO.userError s!"Unknown data-bp-pair excerpt id: {id}"
          modify (·.insert id)
          let code ← liftM (loadVerifiedExcerpt spec)
          let proseChildren ← children.mapM goB
          let heading : Block Slides := Block.other (BlockExt.ofHtml (renderBpHeading spec)) #[]
          let leftCol : Block Slides := Block.other (BlockExt.wrap #[("class", "lp-pair-prose")]) proseChildren
          let rightCol : Block Slides := Block.other (BlockExt.ofHtml (renderDeclarationCard spec code)) #[]
          let grid : Block Slides := Block.other (BlockExt.wrap #[("class", "lp-spec-grid")]) #[leftCol, rightCol]
          pure <| Block.other (BlockExt.wrap #[("class", "lp-bp-wrapper")]) #[heading, grid]
        | none =>
          Block.other container <$> children.mapM goB
      | _ =>
        Block.other container <$> children.mapM goB)

private partial def expandPart (p : Part Slides) :
    StateT (Std.HashSet String) IO (Part Slides) := do
  let content ← p.content.mapM expandBlocks
  let subParts ← p.subParts.mapM expandPart
  pure { p with content, subParts }

private def hydrateSlideExcerpts (doc : Part Slides) : IO (Part Slides) := do
  let (doc', seen) ← (expandPart doc).run {}
  for spec in slideExcerpts do
    unless seen.contains spec.id do
      throw <| IO.userError s!"Unused slide excerpt specification: {spec.id}"
  return doc'

def slidesExtraCss : CssFile where
  filename := "leanpi-slides.css"
  contents := ⟨r#"
:root {
  --bp-color-ground: #f8fafc;
  --bp-color-surface: #ffffff;
  --bp-color-surface-muted: #f1f5f9;
  --bp-color-border: #cbd5e1;
  --bp-color-border-soft: #e2e8f0;
  --bp-color-text-strong: #0f172a;
  --bp-color-text: #111827;
  --bp-color-text-muted: #334155;
  --bp-color-text-subtle: #475569;
  --bp-color-accent: #075985;
  --bp-color-link: #1d4ed8;
  --verso-structure-font-family: "Helvetica Neue", "Segoe UI", Arial, sans-serif;
  --verso-text-font-family: "Helvetica Neue", "Segoe UI", Arial, sans-serif;
  --verso-code-font-family: ui-monospace, "SFMono-Regular", Menlo, Monaco, Consolas, monospace;

  --r-background-color: #f8fafc;
  --r-main-font: "Helvetica Neue", "Segoe UI", Arial, sans-serif;
  --r-main-font-size: 18px;
  --r-main-color: #111827;
  --r-heading-font: "Helvetica Neue", "Segoe UI", Arial, sans-serif;
  --r-heading-color: #0f172a;
  --r-heading-font-weight: 700;
  --r-heading-line-height: 1.18;
  --r-heading-letter-spacing: -0.02em;
  --r-heading-text-transform: none;
  --r-heading1-size: 1.56em;
  --r-heading2-size: 1.56em;
  --r-code-font: ui-monospace, "SFMono-Regular", Menlo, Monaco, Consolas, monospace;
  --r-link-color: #075985;
  --r-link-color-hover: #1d4ed8;
  --r-selection-background-color: rgba(7, 89, 133, 0.18);
  --r-selection-color: #0f172a;
}

.reveal-viewport {
  background-color: var(--bp-color-ground);
}

/* Override VersoSlides' dark-slide defaults in lib/slides-highlight.css (loaded later). */
.reveal-viewport .reveal,
.reveal-viewport .reveal .slides section {
  --verso-code-keyword-color: #8839a0;
  --verso-code-const-color: #075985;
  --verso-code-var-color: #0f766e;
  --verso-code-comment-color: #64748b;
  --verso-code-color: #0f172a;
  --verso-tooltip-bg-color: #ffffff;
  --verso-tooltip-color: #0f172a;
  --verso-tooltip-border-color: #cbd5e1;
}

.reveal {
  font-variant-numeric: tabular-nums;
}

.reveal .slides {
  text-align: left;
}

.reveal .slides section {
  box-sizing: border-box;
  padding: 6px 4px 0 4px;
  text-align: left;
}

/* VersoSlides emits top-level `#` slide titles as `<h2>` (level + 2). */
.reveal h1,
.reveal h2 {
  font-size: 28px;
  font-weight: 700;
  line-height: 1.2;
  letter-spacing: -0.02em;
  text-transform: none;
  color: var(--bp-color-text-strong);
  margin: 0 0 14px 0;
  text-wrap: balance;
}

.reveal p {
  margin: 0 0 0.55em 0;
  line-height: 1.45;
}

.reveal code {
  font-family: var(--verso-code-font-family);
  font-size: 0.9em;
}

.reveal h1 code,
.reveal h2 code {
  background: #eff6ff;
  color: #075985;
  border: 1px solid #bfdbfe;
  border-radius: 4px;
  padding: 0.03em 0.24em;
  font-size: 0.86em;
  font-weight: 600;
}

.reveal p code:not(.hl):not(.math),
.reveal li code:not(.hl):not(.math),
.reveal figcaption code:not(.math) {
  background: #f1f5f9;
  color: #0f172a;
  border: 1px solid #e2e8f0;
  border-radius: 3px;
  padding: 0.05em 0.28em;
  font-size: 0.88em;
}

.reveal .slides section code.hl.lean.inline {
  background: #eff6ff;
  color: #0f172a;
  border: 1px solid #bfdbfe;
  border-radius: 3px;
  padding: 0.05em 0.3em;
  font-size: 0.88em;
}

.reveal a:focus-visible,
.reveal button:focus-visible {
  outline: 2px solid var(--bp-color-accent);
  outline-offset: 2px;
}

/* Blueprint statement + Lean declaration wrapper */
.lp-bp-wrapper {
  box-sizing: border-box;
  background: var(--bp-color-surface);
  border: 1px solid var(--bp-color-border);
  border-radius: 6px;
  padding: 13px 16px 15px 16px;
  width: 100%;
}

.lp-bp-heading {
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 12px;
  border-bottom: 1px solid var(--bp-color-border-soft);
  padding-bottom: 9px;
  margin-bottom: 12px;
}

.lp-bp-heading-left {
  display: inline-flex;
  align-items: baseline;
  gap: 7px;
  min-width: 0;
}

.lp-bp-kind {
  color: var(--bp-color-accent);
  font-weight: 700;
  font-size: 15.5px;
}

.lp-bp-sep {
  color: var(--bp-color-text-subtle);
  font-size: 14px;
}

.lp-bp-name {
  color: var(--bp-color-text-strong);
  font-weight: 600;
  font-size: 14.5px;
  background: none;
  border: 0;
  padding: 0;
}

.lp-bp-meta {
  font-family: var(--verso-code-font-family);
  font-size: 12px;
  color: var(--bp-color-text-muted);
  background: var(--bp-color-ground);
  border: 1px solid var(--bp-color-border-soft);
  border-radius: 4px;
  padding: 3px 8px;
  white-space: nowrap;
}

.lp-spec-grid {
  display: grid;
  grid-template-columns: minmax(0, 0.95fr) minmax(0, 1.05fr);
  gap: 16px;
  align-items: start;
  width: 100%;
}

.lp-spec-grid > * {
  min-width: 0;
}

.lp-pair-prose {
  border-left: 2px solid var(--bp-color-text-muted);
  padding-left: 13px;
  font-family: Georgia, "Times New Roman", serif;
  font-size: 15px;
  line-height: 1.44;
  color: var(--bp-color-text);
}

.lp-pair-prose > .r-vstack {
  display: block !important;
  text-align: left !important;
  align-items: stretch !important;
  width: 100%;
}

.lp-pair-prose p {
  font-family: Georgia, "Times New Roman", serif;
  font-size: 15px;
  line-height: 1.44;
  margin: 0 0 8px 0;
}

.lp-pair-prose ul {
  display: block;
  margin: 4px 0 0 1.05em;
  padding: 0;
  list-style-type: disc;
}

.lp-pair-prose li {
  font-family: Georgia, "Times New Roman", serif;
  font-size: 14.5px;
  line-height: 1.42;
  margin-bottom: 6px;
}

.lp-pair-prose li:last-child {
  margin-bottom: 0;
}

.lp-pair-prose .katex {
  font-size: 1.02em;
  color: #164e63;
}

/* Declaration card matching Neon's LeanPiDocs/Code.lean */
.bp_declaration_card {
  min-width: 0;
  border: 1px solid var(--bp-color-border);
  border-radius: 6px;
  background: var(--bp-color-surface);
  overflow: hidden;
}

.bp_declaration_card_header {
  display: flex;
  align-items: center;
  gap: 8px;
  padding: 7px 11px;
  background: var(--bp-color-ground);
  border-bottom: 1px solid var(--bp-color-border-soft);
  color: var(--bp-color-text-strong);
}

.bp_declaration_card_pill {
  padding: 2px 7px;
  border: 1px solid #94a3b8;
  border-radius: 4px;
  font-family: var(--verso-structure-font-family);
  font-weight: 600;
  font-size: 11px;
  line-height: 1.2;
}

.bp_declaration_card[data-provenance="Kernel"] .bp_declaration_card_pill {
  background: #fef3c7;
  border-color: #f59e0b;
  color: #92400e;
}

.bp_declaration_card[data-provenance="Theorems"] .bp_declaration_card_pill {
  background: #e0f2fe;
  border-color: #7dd3fc;
  color: #075985;
}

.bp_declaration_card[data-provenance="Veil model"] .bp_declaration_card_pill {
  background: #dcfce7;
  border-color: #86efac;
  color: #166534;
}

.bp_declaration_card[data-provenance="LeanPi"] .bp_declaration_card_pill {
  background: #dbeafe;
  border-color: #93c5fd;
  color: #1e40af;
}

.bp_declaration_card_name {
  font-weight: 600;
  font-size: 12.5px;
  color: var(--bp-color-text-strong);
}

.bp_declaration_card_hint {
  margin-left: auto;
  font-family: var(--verso-code-font-family);
  color: var(--bp-color-text-subtle);
  font-size: 11.5px;
}

.bp_declaration_card_body {
  padding: 10px 12px;
  background: var(--bp-color-surface);
}

.bp_declaration_card_body > code.hl.lean.block.lp-source-code {
  display: block;
  width: 100% !important;
  max-width: 100% !important;
  margin: 0 !important;
  padding: 0 !important;
  border: 0 !important;
  box-shadow: none !important;
  background: #ffffff !important;
  color: var(--bp-color-text-strong) !important;
  font-family: var(--verso-code-font-family);
  font-size: 12.2px;
  line-height: 1.42;
  white-space: pre-wrap;
  overflow-wrap: anywhere;
}

.bp_declaration_card_body .keyword {
  color: #8839a0 !important;
  font-weight: 700;
}

.bp_declaration_card_body .sort {
  color: #075985 !important;
  font-weight: 600;
}

.bp_declaration_card_body .const {
  color: #1a5fb4 !important;
}

.bp_declaration_card_body .literal {
  color: #9a3412 !important;
}

.bp_declaration_card_body .comment {
  color: #64748b !important;
  font-style: italic;
}

/* Short-list ledger panel (Slides 4, 10, 14) */
.reveal .r-vstack.lp-ledger-list {
  display: block !important;
  text-align: left !important;
  align-items: stretch !important;
  box-sizing: border-box;
  width: 100%;
  background: var(--bp-color-surface);
  border: 1px solid var(--bp-color-border);
  border-radius: 6px;
  padding: 4px 18px;
}

.reveal .r-vstack.lp-ledger-list > ul {
  display: block;
  width: 100%;
  margin: 0;
  padding: 0;
  list-style: none;
}

.reveal .r-vstack.lp-ledger-list > ul > li {
  padding: 11px 0;
  margin: 0;
  border-bottom: 1px solid var(--bp-color-border-soft);
  font-size: 15.2px;
  line-height: 1.45;
  color: var(--bp-color-text);
}

.reveal .r-vstack.lp-ledger-list > ul > li:last-child {
  border-bottom: 0;
}

/* Diagram slides */
figure.lp-diagram {
  margin: 0;
  padding: 0;
  width: 100%;
}

.lp-bp-wrapper + figure.lp-diagram {
  margin-top: 12px;
}

.lp-diagram-scroll {
  box-sizing: border-box;
  width: 100%;
  overflow-x: auto;
  border: 1px solid var(--bp-color-border);
  border-radius: 6px;
  background: #ffffff;
}

.lp-diagram-scroll svg {
  display: block;
  width: 100%;
  min-width: 1184px;
  height: auto;
}

figure.lp-diagram figcaption {
  margin-top: 8px;
  font-size: 13.5px;
  line-height: 1.4;
  color: var(--bp-color-text-muted);
}

@media print {
  .lp-diagram-scroll {
    overflow-x: visible;
  }
  .lp-diagram-scroll svg {
    min-width: 0;
  }
}

.reveal .slide-number {
  background: transparent;
  color: var(--bp-color-text-subtle);
  font-family: var(--verso-code-font-family);
  font-size: 12px;
  right: 14px;
  bottom: 10px;
}

.reveal .progress {
  height: 3px;
  background: #e2e8f0;
  color: var(--bp-color-accent);
}
"#⟩

public def main : IO UInt32 := do
  let doc ← hydrateSlideExcerpts (%doc LeanPiSlides)
  slidesMain
    (config := {
      theme := "white"
      slideNumber := true
      transition := "fade"
      center := false
      width := 1280
      height := 720
      margin := 0.035
      extraCss := #[slidesExtraCss]
      outputDir := "_out/slides"
    })
    (doc := doc)
