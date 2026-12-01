import SubVerso.Highlighting
import VersoSlides
import LeanPiSlides

open SubVerso.Highlighting (Highlighted hlToExport)
open Verso Doc Output Html
open VersoSlides
open LeanPiSlidesData

private def renderBpHeading (spec : SlideDeclCardSpec) : Html :=
  tag "div" #[("class", "lp-bp-heading")] (.seq #[
    tag "div" #[("class", "lp-bp-heading-left")] (.seq #[
      tag "span" #[("class", "lp-bp-kind")] (.text true spec.kind),
      tag "span" #[("class", "lp-bp-sep")] (.text true "·"),
      tag "code" #[("class", "lp-bp-name")] (.text true spec.title)
    ]),
    tag "span" #[("class", "lp-bp-meta")] (.text true spec.metaLabel)
  ])

private def renderDeclarationCardHeader (spec : SlideDeclCardSpec) (lineSummary : String) : Html :=
  let shortFile := (spec.repoPath.splitOn "/").getLast!
  let hint := s!"{lineSummary} · {spec.cardHintSuffix}"
  tag "div" #[("class", "bp_declaration_card_header")] (.seq #[
    tag "span" #[("class", "bp_declaration_card_pill")] (.text true spec.provenance),
    tag "code" #[("class", "bp_declaration_card_name")] (.text true shortFile),
    tag "span" #[("class", "bp_declaration_card_hint")] (.text true hint)
  ])

private def renderDeclarationCardBlock (spec : SlideDeclCardSpec) (loaded : LoadedDeclCard) : Block Slides :=
  let header : Block Slides := Block.other (BlockExt.ofHtml (renderDeclarationCardHeader spec loaded.lineSummary)) #[]
  let codeBlock : Block Slides := Block.other (BlockExt.leanCode (hlToExport loaded.code) false) #[]
  let body : Block Slides := Block.other (BlockExt.wrap #[("class", "bp_declaration_card_body")]) #[codeBlock]
  Block.other
    (BlockExt.wrap #[("class", "bp_declaration_card"), ("data-provenance", spec.provenance)])
    #[header, body]

private partial def expandBlocks (b : Block Slides) :
    StateT (Std.HashSet String) IO (Block Slides) :=
  b.rewriteOtherM
    (onInline := fun goI c cs => Inline.other c <$> cs.mapM goI)
    (onBlock := fun _goI goB container children => do
      match container with
      | .attr attrs =>
        match attrs.find? (·.1 == "data-bp-pair") with
        | some (_, id) =>
          let some spec := slideDeclCards.find? (·.id == id)
            | throw <| IO.userError s!"Unknown data-bp-pair card id: {id}"
          modify (·.insert id)
          let loaded ← liftM (loadVerifiedDeclCard spec)
          let proseChildren ← children.mapM goB
          let heading : Block Slides := Block.other (BlockExt.ofHtml (renderBpHeading spec)) #[]
          let leftCol : Block Slides := Block.other (BlockExt.wrap #[("class", "lp-pair-prose")]) proseChildren
          let rightCol : Block Slides := renderDeclarationCardBlock spec loaded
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

private def hydrateSlideDecls (doc : Part Slides) : IO (Part Slides) := do
  let (doc', seen) ← (expandPart doc).run {}
  for spec in slideDeclCards do
    unless seen.contains spec.id do
      throw <| IO.userError s!"Unused slide declaration card specification: {spec.id}"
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
.reveal-viewport .reveal .slides section,
.reveal-viewport .reveal .slides section.slide-light-bg,
html body .tippy-box {
  --verso-code-keyword-color: #7e22ce;
  --verso-code-const-color: #075985;
  --verso-code-var-color: #0f766e;
  --verso-code-comment-color: #475569;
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
  background: #eff6ff !important;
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
  grid-template-columns: minmax(0, 0.82fr) minmax(0, 1.18fr);
  gap: 16px;
  align-items: start;
  width: 100%;
}

.lp-spec-grid > * {
  min-width: 0;
}

.lp-pair-prose {
  border-left: 1px solid var(--bp-color-border);
  padding-left: 14px;
  font-family: Georgia, "Times New Roman", serif;
  font-size: 15px;
  line-height: 1.46;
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
  line-height: 1.46;
  margin: 0 0 9px 0;
}

.lp-pair-prose p:last-child {
  margin-bottom: 0;
}

.lp-pair-prose .katex {
  font-size: 1.02em;
  color: #164e63;
}

/* Declaration card matching LeanPiDocs/Code.lean, holding live SubVerso code */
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
  font-size: 11px;
  white-space: nowrap;
}

.bp_declaration_card_body {
  padding: 10px 12px;
  background: var(--bp-color-surface);
}

.reveal .slides section .bp_declaration_card_body > code.hl.lean.block {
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
  font-size: 11.7px !important;
  line-height: 1.44 !important;
  white-space: pre-wrap;
  overflow-wrap: anywhere;
}

.reveal .slides section .hl.lean .token[data-verso-hover] {
  cursor: help;
}

.reveal .slides section code.hl.lean.inline .token[data-verso-hover] {
  cursor: pointer;
}

.reveal .slides section .hl.lean .token.binding-hl,
.reveal .slides section .hl.lean .token[data-verso-hover]:hover {
  background-color: rgba(7, 89, 133, 0.12) !important;
  border-radius: 2px;
}

/* Tippy hover tooltips (appended to document.body by highlighting.js) */
html body .tippy-box {
  background-color: #ffffff !important;
  color: #0f172a !important;
  border: 1px solid #cbd5e1 !important;
  border-radius: 6px !important;
  box-shadow: 0 8px 24px rgba(15, 23, 42, 0.14) !important;
  font-family: var(--verso-text-font-family);
  font-size: 12.5px !important;
  line-height: 1.45 !important;
  max-width: 540px !important;
}

html body .tippy-box > .tippy-content {
  padding: 8px 11px !important;
  max-height: 320px !important;
  overflow-y: auto !important;
}

html body .tippy-box[data-placement^="top"] > .tippy-arrow::before {
  border-top-color: #ffffff !important;
}

html body .tippy-box[data-placement^="bottom"] > .tippy-arrow::before {
  border-bottom-color: #ffffff !important;
}

html body .tippy-box[data-placement^="left"] > .tippy-arrow::before {
  border-left-color: #ffffff !important;
}

html body .tippy-box[data-placement^="right"] > .tippy-arrow::before {
  border-right-color: #ffffff !important;
}

html body .tippy-box .hl.lean,
html body .tippy-box .hover-info > code {
  font-family: var(--verso-code-font-family) !important;
  font-size: 12.2px !important;
  line-height: 1.42 !important;
  color: #0f172a !important;
  white-space: pre-wrap !important;
}

html body .tippy-box .docstring {
  margin-top: 6px;
  padding-top: 6px;
  border-top: 1px solid #e2e8f0;
  font-family: var(--verso-text-font-family);
  font-size: 12.5px;
  line-height: 1.42;
  color: #334155;
}

html body .tippy-box .docstring p {
  margin: 0.25em 0;
}

html body .tippy-box .sep {
  display: none;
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
  let doc ← hydrateSlideDecls (%doc LeanPiSlides)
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
