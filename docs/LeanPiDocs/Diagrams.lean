import VersoManual
import LeanPiDocs.Code

open Lean Verso Doc Elab
open Verso.Genre.Manual

namespace LeanPiDocs

private def turnLoopDiagramSvg : String := r##"
<figure class="lp_diagram">
  <svg viewBox="0 0 920 390" role="img" aria-label="Architecture of a LeanPi turn showing verified pure code and unverified IO shells" xmlns="http://www.w3.org/2000/svg">
    <defs>
      <marker id="tl-arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">
        <path d="M 0 1 L 10 5 L 0 9 z" fill="#334155"/>
      </marker>
    </defs>

    <!-- Legend -->
    <rect x="20" y="14" width="16" height="16" rx="3" fill="#eff6ff" stroke="#1d4ed8" stroke-width="1.8"/>
    <text x="44" y="27" font-size="11.5" fill="#0f172a">Verified pure function, witness, or kernel</text>
    <rect x="330" y="14" width="16" height="16" rx="3" fill="#f8fafc" stroke="#64748b" stroke-width="1.6" stroke-dasharray="4 3"/>
    <text x="354" y="27" font-size="11.5" fill="#0f172a">IO wrapper, shell, provider, or C shim</text>
    <rect x="640" y="14" width="16" height="16" rx="3" fill="#f0fdf4" stroke="#15803d" stroke-width="1.8"/>
    <text x="664" y="27" font-size="11.5" fill="#0f172a">Shared ~/.pi/agent files (with Pi)</text>

    <!-- Entry modes -->
    <rect x="20" y="56" width="150" height="92" rx="8" fill="#f8fafc" stroke="#64748b" stroke-width="1.6" stroke-dasharray="4 3"/>
    <text x="95" y="79" text-anchor="middle" font-size="13" font-weight="700" fill="#0f172a"><title>SRC/LEAN/CODE/LeanPi/Main.lean</title>LeanPi CLI</text>
    <text x="95" y="99" text-anchor="middle" font-size="11" fill="#475569">interactive (TUI)</text>
    <text x="95" y="115" text-anchor="middle" font-size="11" fill="#475569">text / -p, json, rpc</text>
    <text x="95" y="131" text-anchor="middle" font-size="11" fill="#475569">login, packages</text>

    <!-- Lifecycle kernel -->
    <rect x="20" y="184" width="150" height="76" rx="8" fill="#eff6ff" stroke="#1d4ed8" stroke-width="1.8"/>
    <text x="95" y="209" text-anchor="middle" font-size="12.5" font-weight="700" fill="#1e3a8a">Lifecycle kernel</text>
    <text x="95" y="227" text-anchor="middle" font-size="10.5" fill="#1e40af">lifecycleStep .real</text>
    <text x="95" y="243" text-anchor="middle" font-size="10.5" fill="#334155">queues, abort, compact</text>

    <!-- Startup gates -->
    <rect x="20" y="292" width="150" height="78" rx="8" fill="#eff6ff" stroke="#1d4ed8" stroke-width="1.8"/>
    <text x="95" y="316" text-anchor="middle" font-size="12.5" font-weight="700" fill="#1e3a8a">Startup gates</text>
    <text x="95" y="334" text-anchor="middle" font-size="10.5" fill="#1e40af">ProjectAccess</text>
    <text x="95" y="350" text-anchor="middle" font-size="10.5" fill="#1e40af">PackageSource.parse</text>

    <!-- Agent turn loop box -->
    <rect x="204" y="56" width="464" height="204" rx="10" fill="#ffffff" stroke="#94a3b8" stroke-width="1.5"/>
    <text x="220" y="77" font-size="12" font-weight="700" fill="#334155">Agent.runMessages turn loop</text>

    <!-- Transcript.closePending -->
    <rect x="220" y="92" width="194" height="62" rx="8" fill="#eff6ff" stroke="#1d4ed8" stroke-width="1.8"/>
    <text x="317" y="114" text-anchor="middle" font-size="12" font-weight="700" fill="#1e3a8a">Transcript.closePending</text>
    <text x="317" y="131" text-anchor="middle" font-size="10.5" fill="#334155">pairs open tool calls</text>
    <text x="317" y="145" text-anchor="middle" font-size="10.5" fill="#334155">before provider request</text>

    <!-- Provider HTTP/SSE -->
    <rect x="454" y="92" width="198" height="62" rx="8" fill="#f8fafc" stroke="#64748b" stroke-width="1.6" stroke-dasharray="4 3"/>
    <text x="553" y="114" text-anchor="middle" font-size="12" font-weight="700" fill="#0f172a">Provider HTTP / SSE</text>
    <text x="553" y="131" text-anchor="middle" font-size="10.5" fill="#475569">Codex OAuth, Anthropic,</text>
    <text x="553" y="145" text-anchor="middle" font-size="10.5" fill="#475569">OpenAI via libcurl / C shim</text>

    <!-- Guard.authorizeCall -->
    <rect x="220" y="182" width="194" height="62" rx="8" fill="#f8fafc" stroke="#64748b" stroke-width="1.6" stroke-dasharray="4 3"/>
    <text x="317" y="204" text-anchor="middle" font-size="12" font-weight="700" fill="#0f172a">Guard.authorizeCall (IO)</text>
    <text x="317" y="221" text-anchor="middle" font-size="10.5" fill="#1e40af">calls pure checkGate</text>
    <text x="317" y="235" text-anchor="middle" font-size="10.5" fill="#334155">mints Guard.Permit call</text>

    <!-- Tools.run -->
    <rect x="454" y="182" width="198" height="62" rx="8" fill="#f8fafc" stroke="#64748b" stroke-width="1.6" stroke-dasharray="4 3"/>
    <text x="553" y="204" text-anchor="middle" font-size="12" font-weight="700" fill="#0f172a">Tools.run &amp; extensions</text>
    <text x="553" y="221" text-anchor="middle" font-size="10.5" fill="#475569">read, write, edit, bash</text>
    <text x="553" y="235" text-anchor="middle" font-size="10.5" fill="#475569">loop appends tool results</text>

    <!-- Session & Lock kernels (bottom middle) -->
    <rect x="204" y="292" width="218" height="78" rx="8" fill="#eff6ff" stroke="#1d4ed8" stroke-width="1.8"/>
    <text x="313" y="316" text-anchor="middle" font-size="12" font-weight="700" fill="#1e3a8a">Session tree &amp; projection</text>
    <text x="313" y="334" text-anchor="middle" font-size="10.5" fill="#1e40af">insert, activeEntries,</text>
    <text x="313" y="350" text-anchor="middle" font-size="10.5" fill="#1e40af">projectEntries, visibleEntries</text>

    <rect x="450" y="292" width="218" height="78" rx="8" fill="#eff6ff" stroke="#1d4ed8" stroke-width="1.8"/>
    <text x="559" y="316" text-anchor="middle" font-size="12" font-weight="700" fill="#1e3a8a">Lock kernel &amp; splice witness</text>
    <text x="559" y="334" text-anchor="middle" font-size="10.5" fill="#1e40af">Lock.lockStep .real</text>
    <text x="559" y="350" text-anchor="middle" font-size="10.5" fill="#1e40af">Auth.CheckedSplice</text>

    <!-- Shared ~/.pi/agent files -->
    <rect x="706" y="56" width="194" height="314" rx="10" fill="#f0fdf4" stroke="#15803d" stroke-width="1.8"/>
    <text x="803" y="84" text-anchor="middle" font-size="13" font-weight="700" fill="#14532d">~/.pi/agent</text>
    <text x="803" y="102" text-anchor="middle" font-size="10.5" fill="#166534">(shared with Node.js Pi)</text>

    <rect x="722" y="122" width="162" height="50" rx="6" fill="#ffffff" stroke="#86efac" stroke-width="1.4"/>
    <text x="803" y="143" text-anchor="middle" font-size="11.5" font-weight="600" fill="#14532d">*.jsonl sessions</text>
    <text x="803" y="160" text-anchor="middle" font-size="10" fill="#475569">append-only branch trees</text>

    <rect x="722" y="188" width="162" height="50" rx="6" fill="#ffffff" stroke="#86efac" stroke-width="1.4"/>
    <text x="803" y="209" text-anchor="middle" font-size="11.5" font-weight="600" fill="#14532d">auth.json (+ .lock)</text>
    <text x="803" y="226" text-anchor="middle" font-size="10" fill="#475569">OAuth &amp; API credentials</text>

    <rect x="722" y="254" width="162" height="50" rx="6" fill="#ffffff" stroke="#86efac" stroke-width="1.4"/>
    <text x="803" y="275" text-anchor="middle" font-size="11.5" font-weight="600" fill="#14532d">settings.json, trust.json</text>
    <text x="803" y="292" text-anchor="middle" font-size="10" fill="#475569">config &amp; repo trust (.lock)</text>

    <rect x="722" y="320" width="162" height="36" rx="6" fill="#ffffff" stroke="#86efac" stroke-width="1.4"/>
    <text x="803" y="343" text-anchor="middle" font-size="11" fill="#14532d">packages, skills, themes</text>

    <!-- Arrows -->
    <path d="M 95 148 L 95 181" fill="none" stroke="#334155" stroke-width="1.6" marker-end="url(#tl-arrow)"/>
    <path d="M 170 102 L 201 102" fill="none" stroke="#334155" stroke-width="1.6" marker-end="url(#tl-arrow)"/>
    <path d="M 170 222 L 201 222" fill="none" stroke="#334155" stroke-width="1.6" marker-end="url(#tl-arrow)"/>
    <path d="M 414 123 L 451 123" fill="none" stroke="#334155" stroke-width="1.6" marker-end="url(#tl-arrow)"/>
    <path d="M 553 154 L 553 168 L 317 168 L 317 179" fill="none" stroke="#334155" stroke-width="1.6" marker-end="url(#tl-arrow)"/>
    <path d="M 414 213 L 451 213" fill="none" stroke="#334155" stroke-width="1.6" marker-end="url(#tl-arrow)"/>
    <path d="M 313 260 L 313 289" fill="none" stroke="#334155" stroke-width="1.6" marker-end="url(#tl-arrow)"/>
    <path d="M 422 331 L 447 331" fill="none" stroke="#334155" stroke-width="1.6" marker-end="url(#tl-arrow)"/>
    <path d="M 668 331 L 703 331" fill="none" stroke="#334155" stroke-width="1.6" marker-end="url(#tl-arrow)"/>
    <path d="M 422 312 C 520 278, 620 278, 703 160" fill="none" stroke="#334155" stroke-width="1.5" stroke-dasharray="4 3" marker-end="url(#tl-arrow)"/>
  </svg>
  <figcaption>A LeanPi turn from entry point to disk. Blue solid boxes are pure functions, private-constructor witnesses, or state-machine kernels covered by Lean proofs or Veil models. Dashed gray boxes are reviewed or unverified IO wrappers and shells (including <code>Guard.authorizeCall</code>, which calls pure <code>checkGate</code> and mints <code>Guard.Permit</code>), HTTP/SSE streaming, tool bodies, and C shims; the agent loop appends each tool result.</figcaption>
</figure>
"##

@[directive]
def turnLoopDiagram : DirectiveExpanderOf Unit
  | _, _ => ``(Verso.Doc.Block.other (Block.svgFigure $(quote turnLoopDiagramSvg)) #[])

private def bindingDiagramSvg : String := r##"
<figure class="lp_diagram">
  <svg viewBox="0 0 900 320" role="img" aria-label="Kernel and IO shell step loop with proof and audit boundaries" xmlns="http://www.w3.org/2000/svg">
    <defs>
      <marker id="bd-arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">
        <path d="M 0 1 L 10 5 L 0 9 z" fill="#334155"/>
      </marker>
    </defs>

    <!-- IO Shell box -->
    <rect x="24" y="42" width="248" height="170" rx="10" fill="#f8fafc" stroke="#64748b" stroke-width="1.8" stroke-dasharray="5 3"/>
    <text x="148" y="68" text-anchor="middle" font-size="13.5" font-weight="700" fill="#0f172a">IO shell (unverified)</text>
    <text x="148" y="90" text-anchor="middle" font-size="11" fill="#475569">Holds private kernel state in</text>
    <text x="148" y="106" text-anchor="middle" font-size="11" fill="#475569">Std.Mutex or IO.Ref</text>
    <rect x="44" y="124" width="208" height="32" rx="6" fill="#ffffff" stroke="#cbd5e1" stroke-width="1.2"/>
    <text x="148" y="144" text-anchor="middle" font-size="11" fill="#334155">1. Pass Event to *Step .real</text>
    <rect x="44" y="166" width="208" height="32" rx="6" fill="#ffffff" stroke="#cbd5e1" stroke-width="1.2"/>
    <text x="148" y="186" text-anchor="middle" font-size="11" fill="#334155">2. Store next state, run Effect</text>

    <!-- Pure Kernel box -->
    <rect x="346" y="42" width="218" height="170" rx="10" fill="#eff6ff" stroke="#1d4ed8" stroke-width="2"/>
    <text x="455" y="70" text-anchor="middle" font-size="13.5" font-weight="700" fill="#1e3a8a">Pure kernel</text>
    <text x="455" y="92" text-anchor="middle" font-size="11.5" fill="#1e40af">lifecycleStep / lockStep</text>
    <text x="455" y="114" text-anchor="middle" font-size="11" fill="#334155">Private-constructor state</text>
    <text x="455" y="132" text-anchor="middle" font-size="11" fill="#334155">(State, Event) -&gt; (State, Effect)</text>
    <rect x="366" y="152" width="178" height="44" rx="6" fill="#ffffff" stroke="#93c5fd" stroke-width="1.3"/>
    <text x="455" y="171" text-anchor="middle" font-size="10.5" font-weight="600" fill="#1e3a8a">Production binary runs</text>
    <text x="455" y="186" text-anchor="middle" font-size="10.5" fill="#1e40af">this exact Lean function</text>

    <!-- Lean Theorems box -->
    <rect x="638" y="24" width="238" height="86" rx="10" fill="#f5f3ff" stroke="#6d28d9" stroke-width="1.8"/>
    <text x="757" y="48" text-anchor="middle" font-size="13" font-weight="700" fill="#4c1d95">Lean theorems</text>
    <text x="757" y="68" text-anchor="middle" font-size="11" fill="#5b21b6">LifecycleTheorems, LockTheorems, ...</text>
    <text x="757" y="86" text-anchor="middle" font-size="10.5" fill="#475569">Proved over arbitrary inputs &amp; traces</text>

    <!-- Veil Models box -->
    <rect x="638" y="128" width="238" height="86" rx="10" fill="#f0fdf4" stroke="#15803d" stroke-width="1.8"/>
    <text x="757" y="152" text-anchor="middle" font-size="13" font-weight="700" fill="#14532d">Veil models &amp; refinements</text>
    <text x="757" y="172" text-anchor="middle" font-size="11" fill="#166534">Lifecycle, ConfigLock*, AuthLock*</text>
    <text x="757" y="190" text-anchor="middle" font-size="10.5" fill="#475569">Finite checks &amp; any-N proofs in Lean</text>

    <!-- Build-time guards bar -->
    <rect x="24" y="244" width="852" height="58" rx="8" fill="#fefce8" stroke="#a16207" stroke-width="1.6"/>
    <text x="450" y="267" text-anchor="middle" font-size="12.5" font-weight="700" fill="#854d0e">Build-time binding checks</text>
    <text x="450" y="287" text-anchor="middle" font-size="11" fill="#713f12">LeanPi.Audit.run (constructor &amp; extern audit) · PROOF.LeanPiProofs.Code.Verified (#print axioms &amp; forgery checks) · scripts/fv-check.sh (35 CITED_SPANS, 25 STAGE_D_PINS)</text>

    <!-- Arrows -->
    <path d="M 272 104 L 343 104" fill="none" stroke="#334155" stroke-width="1.8" marker-end="url(#bd-arrow)"/>
    <text x="308" y="96" text-anchor="middle" font-size="10.5" font-weight="600" fill="#0f172a">Event</text>
    <path d="M 346 154 L 275 154" fill="none" stroke="#334155" stroke-width="1.8" marker-end="url(#bd-arrow)"/>
    <text x="308" y="170" text-anchor="middle" font-size="10.5" font-weight="600" fill="#0f172a">Effect</text>
    <path d="M 564 96 L 635 72" fill="none" stroke="#6d28d9" stroke-width="1.7" marker-end="url(#bd-arrow)"/>
    <path d="M 564 146 L 635 166" fill="none" stroke="#15803d" stroke-width="1.7" marker-end="url(#bd-arrow)"/>
    <path d="M 148 212 L 148 241" fill="none" stroke="#a16207" stroke-width="1.5" stroke-dasharray="4 3" marker-end="url(#bd-arrow)"/>
    <path d="M 455 212 L 455 241" fill="none" stroke="#a16207" stroke-width="1.5" stroke-dasharray="4 3" marker-end="url(#bd-arrow)"/>
  </svg>
  <figcaption>How pure kernels connect Lean proofs and Veil models to the compiled IO runtime. The IO shell owns the lock or ref and runs returned effects; the build audit stops code outside the kernel from forging state.</figcaption>
</figure>
"##

@[directive]
def bindingDiagram : DirectiveExpanderOf Unit
  | _, _ => ``(Verso.Doc.Block.other (Block.svgFigure $(quote bindingDiagramSvg)) #[])

private def compactionSliceDiagramSvg : String := r##"
<figure class="lp_diagram">
  <svg viewBox="0 0 900 264" role="img" aria-label="Compaction projection over an active session branch" xmlns="http://www.w3.org/2000/svg">
    <defs>
      <marker id="cs-arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">
        <path d="M 0 1 L 10 5 L 0 9 z" fill="#334155"/>
      </marker>
    </defs>

    <!-- Row 1 label -->
    <text x="20" y="28" font-size="12.5" font-weight="700" fill="#0f172a">Active branch (root to leaf): pre ++ first :: kept ++ compaction :: post</text>

    <!-- pre: u1, a1 -->
    <rect x="20" y="42" width="76" height="48" rx="6" fill="#f1f5f9" stroke="#94a3b8" stroke-width="1.4"/>
    <text x="58" y="63" text-anchor="middle" font-size="12" font-weight="600" fill="#64748b">u1</text>
    <text x="58" y="79" text-anchor="middle" font-size="10" fill="#64748b">user (pre)</text>

    <rect x="108" y="42" width="84" height="48" rx="6" fill="#f1f5f9" stroke="#94a3b8" stroke-width="1.4"/>
    <text x="150" y="63" text-anchor="middle" font-size="12" font-weight="600" fill="#64748b">a1</text>
    <text x="150" y="79" text-anchor="middle" font-size="10" fill="#64748b">asst (pre)</text>

    <!-- first: u2 -->
    <rect x="204" y="42" width="96" height="48" rx="6" fill="#eff6ff" stroke="#1d4ed8" stroke-width="2"/>
    <text x="252" y="63" text-anchor="middle" font-size="12" font-weight="700" fill="#1e3a8a">u2 (first)</text>
    <text x="252" y="79" text-anchor="middle" font-size="10" fill="#1e40af">firstKeptEntryId</text>

    <!-- kept: c0 (dropped), s1 (dropped), b1 (kept) -->
    <rect x="312" y="42" width="96" height="48" rx="6" fill="#fef2f2" stroke="#fca5a5" stroke-width="1.5" stroke-dasharray="4 3"/>
    <text x="360" y="63" text-anchor="middle" font-size="12" font-weight="600" fill="#991b1b">c0</text>
    <text x="360" y="79" text-anchor="middle" font-size="10" fill="#b91c1c">old compact</text>

    <rect x="420" y="42" width="96" height="48" rx="6" fill="#fef2f2" stroke="#fca5a5" stroke-width="1.5" stroke-dasharray="4 3"/>
    <text x="468" y="63" text-anchor="middle" font-size="12" font-weight="600" fill="#991b1b">s1</text>
    <text x="468" y="79" text-anchor="middle" font-size="10" fill="#b91c1c">system msg</text>

    <rect x="528" y="42" width="114" height="48" rx="6" fill="#f0fdf4" stroke="#15803d" stroke-width="2"/>
    <text x="585" y="63" text-anchor="middle" font-size="12" font-weight="700" fill="#14532d">b1 (R5 bash)</text>
    <text x="585" y="79" text-anchor="middle" font-size="10" fill="#166534">appended live</text>

    <!-- compaction: c1 -->
    <rect x="654" y="42" width="118" height="48" rx="6" fill="#fefce8" stroke="#a16207" stroke-width="2"/>
    <text x="713" y="63" text-anchor="middle" font-size="12" font-weight="700" fill="#854d0e">c1 (compact)</text>
    <text x="713" y="79" text-anchor="middle" font-size="10" fill="#713f12">anchor = u2</text>

    <!-- post: u3 -->
    <rect x="784" y="42" width="96" height="48" rx="6" fill="#eff6ff" stroke="#1d4ed8" stroke-width="1.8"/>
    <text x="832" y="63" text-anchor="middle" font-size="12" font-weight="700" fill="#1e3a8a">u3 (post)</text>
    <text x="832" y="79" text-anchor="middle" font-size="10" fill="#1e40af">after compact</text>

    <!-- Projection arrows -->
    <path d="M 713 90 C 713 136, 120 116, 120 166" fill="none" stroke="#a16207" stroke-width="1.7" marker-end="url(#cs-arrow)"/>
    <path d="M 252 90 L 310 166" fill="none" stroke="#1d4ed8" stroke-width="1.7" marker-end="url(#cs-arrow)"/>
    <path d="M 585 90 L 495 166" fill="none" stroke="#15803d" stroke-width="1.7" marker-end="url(#cs-arrow)"/>
    <path d="M 832 90 L 680 166" fill="none" stroke="#1d4ed8" stroke-width="1.7" marker-end="url(#cs-arrow)"/>

    <rect x="52" y="170" width="136" height="46" rx="6" fill="#fefce8" stroke="#a16207" stroke-width="2"/>
    <text x="120" y="191" text-anchor="middle" font-size="12" font-weight="700" fill="#854d0e">1. c1</text>
    <text x="120" y="207" text-anchor="middle" font-size="10" fill="#713f12">last compaction first</text>

    <rect x="242" y="170" width="136" height="46" rx="6" fill="#eff6ff" stroke="#1d4ed8" stroke-width="2"/>
    <text x="310" y="191" text-anchor="middle" font-size="12" font-weight="700" fill="#1e3a8a">2. u2</text>
    <text x="310" y="207" text-anchor="middle" font-size="10" fill="#1e40af">anchor (eligible)</text>

    <rect x="427" y="170" width="136" height="46" rx="6" fill="#f0fdf4" stroke="#15803d" stroke-width="2"/>
    <text x="495" y="191" text-anchor="middle" font-size="12" font-weight="700" fill="#14532d">3. b1</text>
    <text x="495" y="207" text-anchor="middle" font-size="10" fill="#166534">survives (eligible)</text>

    <rect x="612" y="170" width="136" height="46" rx="6" fill="#eff6ff" stroke="#1d4ed8" stroke-width="1.8"/>
    <text x="680" y="191" text-anchor="middle" font-size="12" font-weight="700" fill="#1e3a8a">4. u3</text>
    <text x="680" y="207" text-anchor="middle" font-size="10" fill="#1e40af">all post entries</text>

    <!-- Row 2 label below boxes so no arrow crosses it -->
    <text x="20" y="244" font-size="12.5" font-weight="700" fill="#0f172a">projectEntries output: compaction :: ((first :: kept).filter eligible ++ post)</text>
  </svg>
  <figcaption>How <code>projectEntries</code> projects the fixture branch in <code>SRC/LEAN/CODE/LeanPi/Session.lean:593-619</code>. Entries before <code>u2</code> (<code>u1</code>, <code>a1</code>) and ineligible entries between <code>u2</code> and <code>c1</code> (<code>c0</code>, <code>s1</code>) are dropped, while <code>b1</code> appended on the live session during RPC summarization stays.</figcaption>
</figure>
"##

@[directive]
def compactionSliceDiagram : DirectiveExpanderOf Unit
  | _, _ => ``(Verso.Doc.Block.other (Block.svgFigure $(quote compactionSliceDiagramSvg)) #[])

private def r8SequenceDiagramSvg : String := r##"
<figure class="lp_diagram">
  <svg viewBox="0 0 900 426" role="img" aria-label="Sequence diagram of candidate race R8 showing how compactBegin allocates gen 1, gen 2, and gen 3, an intervening prompt replaces compact 1 in jobs.active, and compactGen blocks a stale outer finally" xmlns="http://www.w3.org/2000/svg">
    <defs>
      <marker id="r8-arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">
        <path d="M 0 1 L 10 5 L 0 9 z" fill="#334155"/>
      </marker>
      <marker id="r8-red" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">
        <path d="M 0 1 L 10 5 L 0 9 z" fill="#b91c1c"/>
      </marker>
      <marker id="r8-green" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">
        <path d="M 0 1 L 10 5 L 0 9 z" fill="#15803d"/>
      </marker>
    </defs>

    <!-- Lifelines -->
    <rect x="30" y="16" width="160" height="36" rx="6" fill="#f8fafc" stroke="#334155" stroke-width="1.6"/>
    <text x="110" y="39" text-anchor="middle" font-size="12.5" font-weight="700" fill="#0f172a">RPC reader</text>
    <line x1="110" y1="52" x2="110" y2="406" stroke="#cbd5e1" stroke-width="1.5" stroke-dasharray="5 4"/>

    <rect x="260" y="16" width="160" height="36" rx="6" fill="#eff6ff" stroke="#1d4ed8" stroke-width="1.6"/>
    <text x="340" y="39" text-anchor="middle" font-size="12.5" font-weight="700" fill="#1e3a8a">Kernel (compactGen)</text>
    <line x1="340" y1="52" x2="340" y2="406" stroke="#bfdbfe" stroke-width="1.5" stroke-dasharray="5 4"/>

    <rect x="490" y="16" width="160" height="36" rx="6" fill="#fefce8" stroke="#a16207" stroke-width="1.6"/>
    <text x="570" y="39" text-anchor="middle" font-size="12.5" font-weight="700" fill="#854d0e">Compact task 1</text>
    <line x1="570" y1="52" x2="570" y2="406" stroke="#fde68a" stroke-width="1.5" stroke-dasharray="5 4"/>

    <rect x="710" y="16" width="166" height="36" rx="6" fill="#f0fdf4" stroke="#15803d" stroke-width="1.6"/>
    <text x="793" y="39" text-anchor="middle" font-size="12.5" font-weight="700" fill="#14532d">Compact 2 / Prompt</text>
    <line x1="793" y1="52" x2="793" y2="406" stroke="#bbf7d0" stroke-width="1.5" stroke-dasharray="5 4"/>

    <!-- Step 1: Compact 1 begins (gen 1) -->
    <path d="M 110 82 L 337 82" fill="none" stroke="#334155" stroke-width="1.6" marker-end="url(#r8-arrow)"/>
    <text x="223" y="75" text-anchor="middle" font-size="11" fill="#0f172a">1. compactBegin true -&gt; gen = 1</text>
    <path d="M 340 88 L 567 88" fill="none" stroke="#334155" stroke-width="1.4" stroke-dasharray="3 2" marker-end="url(#r8-arrow)"/>

    <!-- Step 2: Runtime.compact allocates gen 2 and releases -->
    <path d="M 570 120 L 343 120" fill="none" stroke="#334155" stroke-width="1.6" marker-end="url(#r8-arrow)"/>
    <text x="456" y="113" text-anchor="middle" font-size="10.5" fill="#0f172a">2a. compactBegin false -&gt; gen = 2</text>
    <path d="M 570 148 L 343 148" fill="none" stroke="#334155" stroke-width="1.6" marker-end="url(#r8-arrow)"/>
    <text x="456" y="141" text-anchor="middle" font-size="10.5" fill="#0f172a">2b. compactEnd 2 (clears manual), responds</text>
    <text x="570" y="166" text-anchor="middle" font-size="10.5" fill="#854d0e">outer finally (gen = 1) still pending</text>

    <!-- Step 3: Intervening prompt replaces compact 1 in jobs.active -->
    <rect x="92" y="182" width="716" height="24" rx="5" fill="#f8fafc" stroke="#94a3b8" stroke-width="1.2"/>
    <text x="450" y="198" text-anchor="middle" font-size="10.5" font-weight="600" fill="#334155">3. A prompt starts, replaces compact 1 in jobs.active, and settles (compact 2 waits only on that prompt)</text>

    <!-- Step 4: Compact 2 begins (gen 3) -->
    <path d="M 110 234 L 337 234" fill="none" stroke="#15803d" stroke-width="1.7" marker-end="url(#r8-green)"/>
    <text x="223" y="227" text-anchor="middle" font-size="11" font-weight="600" fill="#14532d">4. compactBegin true -&gt; gen = 3</text>
    <path d="M 340 240 L 790 240" fill="none" stroke="#15803d" stroke-width="1.5" stroke-dasharray="3 2" marker-end="url(#r8-green)"/>
    <text x="793" y="258" text-anchor="middle" font-size="10.5" font-weight="600" fill="#166534">Compact 2 running (manual = true)</text>

    <!-- Step 5: Stale outer finally from task 1 -->
    <path d="M 570 288 L 343 288" fill="none" stroke="#b91c1c" stroke-width="1.8" marker-end="url(#r8-red)"/>
    <text x="456" y="280" text-anchor="middle" font-size="11" font-weight="700" fill="#991b1b">5. stale outer finally: compactEnd 1</text>

    <!-- Comparison boxes -->
    <rect x="30" y="312" width="404" height="82" rx="8" fill="#fef2f2" stroke="#fca5a5" stroke-width="1.6"/>
    <text x="232" y="334" text-anchor="middle" font-size="12" font-weight="700" fill="#991b1b">Before fix (staleCompactEnd = true)</text>
    <text x="232" y="354" text-anchor="middle" font-size="11" fill="#7f1d1d">compactEnd 1 ignores generation and clears manual.</text>
    <text x="232" y="372" text-anchor="middle" font-size="11" fill="#7f1d1d">A prompt now starts while Compact 2 is still running</text>
    <text x="232" y="387" text-anchor="middle" font-size="11" font-weight="600" fill="#991b1b">(violates exclusion in Veil).</text>

    <rect x="466" y="312" width="410" height="82" rx="8" fill="#f0fdf4" stroke="#86efac" stroke-width="1.6"/>
    <text x="671" y="334" text-anchor="middle" font-size="12" font-weight="700" fill="#14532d">Production (Variant.real, compactGen check)</text>
    <text x="671" y="354" text-anchor="middle" font-size="11" fill="#166534">1 != 3, so compactEnd 1 returns (s, .none) (real_compactEnd_own).</text>
    <text x="671" y="372" text-anchor="middle" font-size="11" fill="#166534">manual stays true; no prompt can start</text>
    <text x="671" y="387" text-anchor="middle" font-size="11" font-weight="600" fill="#14532d">(3,919 states pass with no violation).</text>
  </svg>
  <figcaption>Candidate race R8 found by <code>SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/Lifecycle.lean</code>. <code>Runtime.compact</code> allocates inner generation 2 with <code>compactBegin false</code> and clears <code>manual</code> via <code>compactEnd 2</code>; an intervening prompt replaces compact 1 in <code>jobs.active</code>, so a second <code>compact</code> can allocate generation 3 while the first task's outer <code>compactEnd 1</code> is still pending, and the generation check makes that delayed call do nothing.</figcaption>
</figure>
"##

@[directive]
def r8SequenceDiagram : DirectiveExpanderOf Unit
  | _, _ => ``(Verso.Doc.Block.other (Block.svgFigure $(quote r8SequenceDiagramSvg)) #[])

private def lockProofArchDiagramSvg : String := r##"
<figure class="lp_diagram">
  <svg viewBox="0 0 920 356" role="img" aria-label="Lock verification architecture combining Lock.lockStep, IO shells, K8 gate theorems, finite Veil models with TLC cross-check, and any-process refinement theorems K9 through K11" xmlns="http://www.w3.org/2000/svg">
    <defs>
      <marker id="la-arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">
        <path d="M 0 1 L 10 5 L 0 9 z" fill="#334155"/>
      </marker>
    </defs>

    <!-- Pure Kernel (left) -->
    <rect x="20" y="102" width="214" height="152" rx="10" fill="#fef3c7" stroke="#b45309" stroke-width="2"/>
    <text x="127" y="130" text-anchor="middle" font-size="13.5" font-weight="700" fill="#78350f"><title>SRC/LEAN/CODE/LeanPi/Lock.lean</title>Lock.lean</text>
    <text x="127" y="152" text-anchor="middle" font-size="11.5" fill="#92400e">lockStep .real</text>
    <text x="127" y="176" text-anchor="middle" font-size="10.5" fill="#475569">LockConfig.config (10s, 10x)</text>
    <text x="127" y="194" text-anchor="middle" font-size="10.5" fill="#475569">LockConfig.auth (30s, 2s)</text>
    <text x="127" y="220" text-anchor="middle" font-size="10.5" font-weight="600" fill="#78350f">Private LockClient constructor</text>
    <text x="127" y="236" text-anchor="middle" font-size="10" fill="#92400e">audited by LeanPi.Audit.run</text>

    <!-- Middle top: Production IO shells -->
    <rect x="284" y="18" width="248" height="92" rx="10" fill="#f8fafc" stroke="#64748b" stroke-width="1.6" stroke-dasharray="5 3"/>
    <text x="408" y="42" text-anchor="middle" font-size="12.5" font-weight="700" fill="#0f172a">Production IO shells</text>
    <text x="408" y="62" text-anchor="middle" font-size="10.5" fill="#334155">Auth.withLock · Settings.withConfigLock</text>
    <text x="408" y="80" text-anchor="middle" font-size="10" fill="#64748b">Spans pinned in CITED_SPANS (D27)</text>
    <text x="408" y="96" text-anchor="middle" font-size="10" fill="#64748b">Unverified OS mkdir / stat / rename</text>

    <!-- Middle center: LockTheorems (K8) -->
    <rect x="284" y="132" width="248" height="92" rx="10" fill="#f5f3ff" stroke="#6d28d9" stroke-width="1.8"/>
    <text x="408" y="156" text-anchor="middle" font-size="12.5" font-weight="700" fill="#4c1d95">LockTheorems (K8)</text>
    <text x="408" y="176" text-anchor="middle" font-size="10.5" fill="#5b21b6">lockStep matches stepView (D33)</text>
    <text x="408" y="194" text-anchor="middle" font-size="10.5" fill="#334155">6 gate theorems over every Lock.Run</text>
    <text x="408" y="210" text-anchor="middle" font-size="10" fill="#475569"><title>Axioms pinned in SRC/LEAN/PROOF/LeanPiProofs/Code/Verified.lean</title>Axioms pinned in Verified.lean</text>

    <!-- Middle bottom: LockModel wrappers -->
    <rect x="284" y="246" width="248" height="92" rx="10" fill="#e0e7ff" stroke="#4338ca" stroke-width="1.8"/>
    <text x="408" y="270" text-anchor="middle" font-size="12.5" font-weight="700" fill="#312e81"><title>SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/LockModel.lean</title>LockModel.lean</text>
    <text x="408" y="290" text-anchor="middle" font-size="11" fill="#3730a3">configStep · authStep</text>
    <text x="408" y="308" text-anchor="middle" font-size="10" fill="#475569">Steps LeanPi in Veil &amp; kernel systems</text>
    <text x="408" y="324" text-anchor="middle" font-size="10" fill="#475569">Hand-modelled Pi 1.5.2 contenders</text>

    <!-- Right top: Finite Veil + TLC -->
    <rect x="584" y="18" width="316" height="148" rx="10" fill="#f0fdf4" stroke="#15803d" stroke-width="1.8"/>
    <text x="742" y="42" text-anchor="middle" font-size="12.5" font-weight="700" fill="#14532d">Finite Veil Checks &amp; TLC (K1-K7, Ten)</text>
    <text x="742" y="64" text-anchor="middle" font-size="10.5" fill="#334155">ConfigLock (K2-K7): 122 &amp; 7,287 states</text>
    <text x="742" y="82" text-anchor="middle" font-size="10.5" fill="#334155">ConfigLockTen (10x): 28,047 states (D41)</text>
    <text x="742" y="100" text-anchor="middle" font-size="10.5" fill="#166534">TLC cross-check: 31/31 runs agree (D40)</text>
    <text x="742" y="122" text-anchor="middle" font-size="10.5" fill="#334155">AuthLock &amp; Threshold (K1): 100k to 7.18M</text>
    <text x="742" y="144" text-anchor="middle" font-size="10" font-weight="600" fill="#991b1b">Fail: absent settings (K3/K6), 11t/9t, Pi refresh</text>

    <!-- Right bottom: Any-N Inductive Proofs (K9-K11) -->
    <rect x="584" y="186" width="316" height="152" rx="10" fill="#eff6ff" stroke="#1d4ed8" stroke-width="1.8"/>
    <text x="742" y="210" text-anchor="middle" font-size="12.5" font-weight="700" fill="#1e3a8a">Any-Number-of-Processes Proofs (K9-K11)</text>
    <text x="742" y="232" text-anchor="middle" font-size="10.5" fill="#1e40af">K9: ConfigLockKernel -&gt; ConfigLockAll (374 VCs)</text>
    <text x="742" y="250" text-anchor="middle" font-size="10" fill="#334155">safe_production: MaxPause + MaxGap &lt;= 10</text>
    <text x="742" y="272" text-anchor="middle" font-size="10.5" fill="#1e40af">K10: AuthLockRefines -&gt; AuthLockAll (1,023 VCs)</text>
    <text x="742" y="290" text-anchor="middle" font-size="10" fill="#334155">safe_production (no Pi refresh): &lt;= 8 ticks</text>
    <text x="742" y="312" text-anchor="middle" font-size="10.2" font-weight="600" fill="#991b1b">K11: fails at 0 stall next to Pi's refresher</text>
    <text x="742" y="328" text-anchor="middle" font-size="10" fill="#1e40af">Passing theorem: fresh_of_conditions_production</text>

    <!-- Arrows -->
    <path d="M 234 140 L 281 74" fill="none" stroke="#334155" stroke-width="1.6" marker-end="url(#la-arrow)"/>
    <path d="M 234 178 L 281 178" fill="none" stroke="#6d28d9" stroke-width="1.6" marker-end="url(#la-arrow)"/>
    <path d="M 234 218 L 281 284" fill="none" stroke="#4338ca" stroke-width="1.6" marker-end="url(#la-arrow)"/>
    <path d="M 532 276 L 581 102" fill="none" stroke="#15803d" stroke-width="1.6" marker-end="url(#la-arrow)"/>
    <path d="M 532 296 L 581 268" fill="none" stroke="#1d4ed8" stroke-width="1.6" marker-end="url(#la-arrow)"/>
    <path d="M 532 196 L 581 244" fill="none" stroke="#6d28d9" stroke-width="1.4" stroke-dasharray="4 3" marker-end="url(#la-arrow)"/>
  </svg>
  <figcaption>How the lock kernel connects production shells, gate theorems (K8), finite Veil models (K1-K7, <code>ConfigLockTen</code>) with TLC cross-checking the settings and trust runs, multi-process refinement theorems (K9, K10), and K11's failing replays with its conditional freshness theorem. The production shells, the finite Veil lock models and the kernel-bound multi-process systems step LeanPi's client through <code>LeanPi.Lock.lockStep</code>.</figcaption>
</figure>
"##

@[directive]
def lockProofArchDiagram : DirectiveExpanderOf Unit
  | _, _ => ``(Verso.Doc.Block.other (Block.svgFigure $(quote lockProofArchDiagramSvg)) #[])

private def tlcCrossCheckDiagramSvg : String := r##"
<figure class="lp_diagram">
  <svg viewBox="0 0 900 226" role="img" aria-label="TLC cross-check pipeline comparing 31 Veil model-check runs from ConfigLock and ConfigLockTen against tla/ConfigLock.tla" xmlns="http://www.w3.org/2000/svg">
    <defs>
      <marker id="tlc-arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">
        <path d="M 0 1 L 10 5 L 0 9 z" fill="#334155"/>
      </marker>
    </defs>

    <!-- Left top: Veil files -->
    <rect x="20" y="20" width="240" height="82" rx="8" fill="#f0fdf4" stroke="#15803d" stroke-width="1.7"/>
    <text x="140" y="44" text-anchor="middle" font-size="12" font-weight="700" fill="#14532d">Veil #model_check runs</text>
    <text x="140" y="64" text-anchor="middle" font-size="10.5" fill="#334155">ConfigLock.lean (30 runs)</text>
    <text x="140" y="82" text-anchor="middle" font-size="10.5" fill="#334155">ConfigLockTen.lean (1 run, 10x)</text>

    <!-- Left bottom: TLA+ file -->
    <rect x="20" y="124" width="240" height="82" rx="8" fill="#eff6ff" stroke="#1d4ed8" stroke-width="1.7"/>
    <text x="140" y="148" text-anchor="middle" font-size="12" font-weight="700" fill="#1e3a8a">tla/ConfigLock.tla</text>
    <text x="140" y="168" text-anchor="middle" font-size="10.5" fill="#334155">Hand restatement for TLC</text>
    <text x="140" y="186" text-anchor="middle" font-size="10" fill="#475569">One record s · stepView .config</text>

    <!-- Middle: scripts/tlc-check.sh -->
    <rect x="314" y="54" width="218" height="118" rx="8" fill="#fefce8" stroke="#a16207" stroke-width="1.7"/>
    <text x="423" y="78" text-anchor="middle" font-size="12" font-weight="700" fill="#854d0e">scripts/tlc-check.sh</text>
    <text x="423" y="98" text-anchor="middle" font-size="10.2" fill="#713f12">ReadModelChecks.lean (parser)</text>
    <text x="423" y="116" text-anchor="middle" font-size="10.2" fill="#334155">Verifies 5 file checksums</text>
    <text x="423" y="134" text-anchor="middle" font-size="10.2" fill="#334155">Runs TLC per run (31 runs)</text>
    <text x="423" y="154" text-anchor="middle" font-size="9.8" fill="#713f12">Outside fv-check (needs Java/TLC)</text>

    <!-- Right: TLC comparison -->
    <rect x="586" y="20" width="294" height="186" rx="8" fill="#f8fafc" stroke="#334155" stroke-width="1.7"/>
    <text x="733" y="45" text-anchor="middle" font-size="12.5" font-weight="700" fill="#0f172a">TLC comparison (31/31 agree)</text>
    <line x1="606" y1="58" x2="860" y2="58" stroke="#cbd5e1" stroke-width="1"/>
    <text x="733" y="80" text-anchor="middle" font-size="10.8" font-weight="600" fill="#166534">9 passing runs (no violation)</text>
    <text x="733" y="98" text-anchor="middle" font-size="10.2" fill="#334155">Same verdict &amp; exact distinct state count:</text>
    <text x="733" y="114" text-anchor="middle" font-size="10.2" fill="#166534">122 · 7,287 · 28,047 states</text>
    <line x1="606" y1="128" x2="860" y2="128" stroke="#e2e8f0" stroke-width="1"/>
    <text x="733" y="148" text-anchor="middle" font-size="10.8" font-weight="600" fill="#991b1b">22 failing runs (one-way check)</text>
    <text x="733" y="166" text-anchor="middle" font-size="10.2" fill="#334155">TLC violates each property Veil names;</text>
    <text x="733" y="182" text-anchor="middle" font-size="10.2" fill="#475569">failing state counts are not compared</text>
    <text x="733" y="198" text-anchor="middle" font-size="9.8" fill="#64748b">Deadlocks checked by quiet_at_deadlock</text>

    <!-- Arrows -->
    <path d="M 260 66 L 311 94" fill="none" stroke="#15803d" stroke-width="1.6" marker-end="url(#tlc-arrow)"/>
    <path d="M 260 162 L 311 132" fill="none" stroke="#1d4ed8" stroke-width="1.6" marker-end="url(#tlc-arrow)"/>
    <path d="M 532 113 L 583 113" fill="none" stroke="#334155" stroke-width="1.7" marker-end="url(#tlc-arrow)"/>
  </svg>
  <figcaption>How <code>scripts/tlc-check.sh</code> cross-checks Veil's 31 settings and trust runs against <code>tla/ConfigLock.tla</code> in TLC (D40). Agreement checks Veil's state counts and named violations independently, without proving the two models identical.</figcaption>
</figure>
"##

@[directive]
def tlcCrossCheckDiagram : DirectiveExpanderOf Unit
  | _, _ => ``(Verso.Doc.Block.other (Block.svgFigure $(quote tlcCrossCheckDiagramSvg)) #[])

end LeanPiDocs
