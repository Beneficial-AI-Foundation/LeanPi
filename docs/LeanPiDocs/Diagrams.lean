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
    <text x="95" y="79" text-anchor="middle" font-size="13" font-weight="700" fill="#0f172a">Main.lean</text>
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
  <figcaption>A LeanPi turn from entry point to disk. Blue solid boxes are pure functions, private-constructor witnesses, or state-machine kernels covered by Lean proofs. Dashed gray boxes are reviewed or unverified IO wrappers and shells (including <code>Guard.authorizeCall</code>, which calls pure <code>checkGate</code> and mints <code>Guard.Permit</code>), HTTP/SSE streaming, tool bodies, and C shims; the agent loop appends each tool result.</figcaption>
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
    <text x="757" y="68" text-anchor="middle" font-size="11" fill="#5b21b6">LifecycleTheorems, LockTheorems</text>
    <text x="757" y="86" text-anchor="middle" font-size="10.5" fill="#475569">Proved over arbitrary event traces</text>

    <!-- Veil Models box -->
    <rect x="638" y="128" width="238" height="86" rx="10" fill="#f0fdf4" stroke="#15803d" stroke-width="1.8"/>
    <text x="757" y="152" text-anchor="middle" font-size="13" font-weight="700" fill="#14532d">Veil &amp; refinement models</text>
    <text x="757" y="172" text-anchor="middle" font-size="11" fill="#166534">Lifecycle, ConfigLock, AuthLock</text>
    <text x="757" y="190" text-anchor="middle" font-size="10.5" fill="#475569">Call *Step directly or via simulation</text>

    <!-- Build-time guards bar -->
    <rect x="24" y="244" width="852" height="58" rx="8" fill="#fefce8" stroke="#a16207" stroke-width="1.6"/>
    <text x="450" y="267" text-anchor="middle" font-size="12.5" font-weight="700" fill="#854d0e">Build-time binding checks</text>
    <text x="450" y="287" text-anchor="middle" font-size="11" fill="#713f12">LeanPi.Audit.run (constructor &amp; extern audit) · LeanPi.Verified (#print axioms &amp; forgery checks) · scripts/fv-check.sh (35 CITED_SPANS cksums)</text>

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
  <figcaption>How pure kernels connect Lean proofs and Veil models to the compiled IO runtime. The IO shell owns the lock or ref and executes returned effects; the build audit prevents code outside the kernel from forging state.</figcaption>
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
  <figcaption>How <code>projectEntries</code> projects the fixture branch in <code>LeanPi/Session.lean:593-619</code>. Entries before <code>u2</code> (<code>u1</code>, <code>a1</code>) and ineligible entries between <code>u2</code> and <code>c1</code> (<code>c0</code>, <code>s1</code>) are dropped, while <code>b1</code> appended on the live session during RPC summarization stays.</figcaption>
</figure>
"##

@[directive]
def compactionSliceDiagram : DirectiveExpanderOf Unit
  | _, _ => ``(Verso.Doc.Block.other (Block.svgFigure $(quote compactionSliceDiagramSvg)) #[])

private def r8SequenceDiagramSvg : String := r##"
<figure class="lp_diagram">
  <svg viewBox="0 0 900 370" role="img" aria-label="Sequence diagram of candidate race R8 showing how staleCompactEnd clears a newer compaction and how compactGen blocks it" xmlns="http://www.w3.org/2000/svg">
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
    <line x1="110" y1="52" x2="110" y2="350" stroke="#cbd5e1" stroke-width="1.5" stroke-dasharray="5 4"/>

    <rect x="260" y="16" width="160" height="36" rx="6" fill="#eff6ff" stroke="#1d4ed8" stroke-width="1.6"/>
    <text x="340" y="39" text-anchor="middle" font-size="12.5" font-weight="700" fill="#1e3a8a">Kernel (compactGen)</text>
    <line x1="340" y1="52" x2="340" y2="350" stroke="#bfdbfe" stroke-width="1.5" stroke-dasharray="5 4"/>

    <rect x="490" y="16" width="160" height="36" rx="6" fill="#fefce8" stroke="#a16207" stroke-width="1.6"/>
    <text x="570" y="39" text-anchor="middle" font-size="12.5" font-weight="700" fill="#854d0e">Compact task 1</text>
    <line x1="570" y1="52" x2="570" y2="350" stroke="#fde68a" stroke-width="1.5" stroke-dasharray="5 4"/>

    <rect x="710" y="16" width="166" height="36" rx="6" fill="#f0fdf4" stroke="#15803d" stroke-width="1.6"/>
    <text x="793" y="39" text-anchor="middle" font-size="12.5" font-weight="700" fill="#14532d">Compact 2 / Prompt</text>
    <line x1="793" y1="52" x2="793" y2="350" stroke="#bbf7d0" stroke-width="1.5" stroke-dasharray="5 4"/>

    <!-- Step 1: Compact 1 begins (gen 1) -->
    <path d="M 110 82 L 337 82" fill="none" stroke="#334155" stroke-width="1.6" marker-end="url(#r8-arrow)"/>
    <text x="223" y="75" text-anchor="middle" font-size="11" fill="#0f172a">1. compactBegin true -&gt; gen = 1</text>
    <path d="M 340 88 L 567 88" fill="none" stroke="#334155" stroke-width="1.4" stroke-dasharray="3 2" marker-end="url(#r8-arrow)"/>

    <!-- Step 2: Compact 1 inner release (gen 2) and response -->
    <path d="M 570 124 L 343 124" fill="none" stroke="#334155" stroke-width="1.6" marker-end="url(#r8-arrow)"/>
    <text x="456" y="117" text-anchor="middle" font-size="11" fill="#0f172a">2. inner release (manual := false), responds</text>
    <text x="570" y="144" text-anchor="middle" font-size="10.5" fill="#854d0e">outer finally (gen = 1) still pending</text>

    <!-- Step 3: Compact 2 begins (gen 3) -->
    <path d="M 110 176 L 337 176" fill="none" stroke="#15803d" stroke-width="1.7" marker-end="url(#r8-green)"/>
    <text x="223" y="169" text-anchor="middle" font-size="11" font-weight="600" fill="#14532d">3. compactBegin true -&gt; gen = 3</text>
    <path d="M 340 182 L 790 182" fill="none" stroke="#15803d" stroke-width="1.5" stroke-dasharray="3 2" marker-end="url(#r8-green)"/>
    <text x="793" y="200" text-anchor="middle" font-size="10.5" font-weight="600" fill="#166534">Compact 2 running (manual = true)</text>

    <!-- Step 4: Stale outer finally from task 1 -->
    <path d="M 570 232 L 343 232" fill="none" stroke="#b91c1c" stroke-width="1.8" marker-end="url(#r8-red)"/>
    <text x="456" y="224" text-anchor="middle" font-size="11" font-weight="700" fill="#991b1b">4. stale outer finally: compactEnd 1</text>

    <!-- Comparison boxes -->
    <rect x="30" y="256" width="404" height="82" rx="8" fill="#fef2f2" stroke="#fca5a5" stroke-width="1.6"/>
    <text x="232" y="278" text-anchor="middle" font-size="12" font-weight="700" fill="#991b1b">Before fix (staleCompactEnd = true)</text>
    <text x="232" y="298" text-anchor="middle" font-size="11" fill="#7f1d1d">compactEnd 1 ignores generation and clears manual.</text>
    <text x="232" y="316" text-anchor="middle" font-size="11" fill="#7f1d1d">A prompt now starts while Compact 2 is still running</text>
    <text x="232" y="331" text-anchor="middle" font-size="11" font-weight="600" fill="#991b1b">(violates exclusion in Veil).</text>

    <rect x="466" y="256" width="410" height="82" rx="8" fill="#f0fdf4" stroke="#86efac" stroke-width="1.6"/>
    <text x="671" y="278" text-anchor="middle" font-size="12" font-weight="700" fill="#14532d">Production (Variant.real, compactGen check)</text>
    <text x="671" y="298" text-anchor="middle" font-size="11" fill="#166534">1 != 3, so compactEnd 1 returns (s, .none) (real_compactEnd_own).</text>
    <text x="671" y="316" text-anchor="middle" font-size="11" fill="#166534">manual stays true; no prompt can start</text>
    <text x="671" y="331" text-anchor="middle" font-size="11" font-weight="600" fill="#14532d">(3,919 states pass with no violation).</text>
  </svg>
  <figcaption>Candidate race R8 discovered by <code>LeanPiSpec/Lifecycle.lean</code>. A displaced compaction task's delayed outer <code>finally</code> cannot clear a newer compaction once <code>compactEnd</code> checks <code>compactGen</code>.</figcaption>
</figure>
"##

@[directive]
def r8SequenceDiagram : DirectiveExpanderOf Unit
  | _, _ => ``(Verso.Doc.Block.other (Block.svgFigure $(quote r8SequenceDiagramSvg)) #[])

private def lockProofArchDiagramSvg : String := r##"
<figure class="lp_diagram">
  <svg viewBox="0 0 920 350" role="img" aria-label="Lock verification architecture combining Lock.lockStep, finite Veil models, standalone TLA+ TLC cross-check, and N-process cvc5-replayed refinement proofs" xmlns="http://www.w3.org/2000/svg">
    <defs>
      <marker id="la-arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">
        <path d="M 0 1 L 10 5 L 0 9 z" fill="#334155"/>
      </marker>
    </defs>

    <!-- Pure Kernel (left) -->
    <rect x="20" y="112" width="188" height="126" rx="10" fill="#fef3c7" stroke="#b45309" stroke-width="2"/>
    <text x="114" y="138" text-anchor="middle" font-size="13" font-weight="700" fill="#78350f">LeanPi/Lock.lean</text>
    <text x="114" y="158" text-anchor="middle" font-size="11.5" fill="#92400e">lockStep .real</text>
    <text x="114" y="178" text-anchor="middle" font-size="10.5" fill="#475569">LockConfig.config (10s, 10x)</text>
    <text x="114" y="194" text-anchor="middle" font-size="10.5" fill="#475569">LockConfig.auth (30s, 2s)</text>
    <text x="114" y="218" text-anchor="middle" font-size="10.5" font-weight="600" fill="#78350f">K8: 6 local gate theorems</text>
    <text x="114" y="231" text-anchor="middle" font-size="10" fill="#92400e">+ lockStep_view (viewOf)</text>

    <!-- Top branch: Finite Veil + TLC -->
    <rect x="266" y="22" width="290" height="114" rx="10" fill="#f0fdf4" stroke="#15803d" stroke-width="1.8"/>
    <text x="411" y="45" text-anchor="middle" font-size="12.5" font-weight="700" fill="#14532d">Finite Veil models (#model_check)</text>
    <text x="411" y="65" text-anchor="middle" font-size="10.5" fill="#166534">LockModel.configStep / authStep</text>
    <text x="411" y="84" text-anchor="middle" font-size="10.5" fill="#334155">ConfigLock (K2-K7: 122 / 7,287 states)</text>
    <text x="411" y="100" text-anchor="middle" font-size="10.5" fill="#334155">ConfigLockTen (28,047 states)</text>
    <text x="411" y="116" text-anchor="middle" font-size="10.5" fill="#334155">AuthLock &amp; AuthLockThreshold (K1: 5.49M / 7.18M)</text>

    <rect x="618" y="22" width="282" height="114" rx="10" fill="#f0fdfa" stroke="#0f766e" stroke-width="1.8"/>
    <text x="759" y="45" text-anchor="middle" font-size="12.5" font-weight="700" fill="#115e59">Standalone TLA+ / TLC (outside Lean)</text>
    <text x="759" y="65" text-anchor="middle" font-size="10.5" fill="#0f766e">tla/ConfigLock.tla + scripts/tlc-check.sh</text>
    <text x="759" y="84" text-anchor="middle" font-size="10.5" fill="#334155">Independent state representation &amp; hashing</text>
    <text x="759" y="100" text-anchor="middle" font-size="10.5" fill="#334155">Re-runs all 31 ConfigLock + ConfigLockTen runs</text>
    <text x="759" y="116" text-anchor="middle" font-size="10.5" fill="#334155">Matches all passing counts &amp; Veil-named fails</text>

    <!-- Bottom branch: N-process Concrete Systems -> Abstract Veil SMT -->
    <rect x="266" y="166" width="290" height="162" rx="10" fill="#eff6ff" stroke="#1d4ed8" stroke-width="1.8"/>
    <text x="411" y="189" text-anchor="middle" font-size="12.5" font-weight="700" fill="#1e3a8a">Concrete N-process Lean systems</text>
    <text x="411" y="209" text-anchor="middle" font-size="10.5" fill="#1e40af">ConfigLockKernel (K9) &amp; AuthLockKernel (K10, K11)</text>
    <text x="411" y="229" text-anchor="middle" font-size="10.5" fill="#334155">Each LeanPi process steps lockStep .real</text>
    <text x="411" y="247" text-anchor="middle" font-size="10.5" fill="#334155">Forward simulations: refines -&gt; safe_production</text>
    <rect x="284" y="264" width="254" height="50" rx="6" fill="#fef2f2" stroke="#fca5a5" stroke-width="1.3"/>
    <text x="411" y="283" text-anchor="middle" font-size="10.5" font-weight="600" fill="#991b1b">K11 direct induction &amp; replays:</text>
    <text x="411" y="300" text-anchor="middle" font-size="10" fill="#7f1d1d">fresh_of_conditions_production + twoLean breach</text>

    <rect x="618" y="166" width="282" height="162" rx="10" fill="#f5f3ff" stroke="#6d28d9" stroke-width="1.8"/>
    <text x="759" y="189" text-anchor="middle" font-size="12.5" font-weight="700" fill="#4c1d95">Abstract Veil models (type proc)</text>
    <text x="759" y="209" text-anchor="middle" font-size="10.5" fill="#5b21b6">ConfigLockAll (357 VCs) &amp; AuthLockAll (930 VCs)</text>
    <text x="759" y="229" text-anchor="middle" font-size="10.5" fill="#334155">#check_invariants with veil.smt.trust false</text>
    <text x="759" y="247" text-anchor="middle" font-size="10.5" fill="#334155">cvc5 answers replayed as Lean kernel proofs</text>
    <text x="759" y="265" text-anchor="middle" font-size="10.5" fill="#334155">+ 9 manual prove_veil_invariant_goal proofs</text>
    <text x="759" y="287" text-anchor="middle" font-size="10.5" font-weight="600" fill="#4c1d95">Composed into reachable_invariants</text>
    <text x="759" y="305" text-anchor="middle" font-size="10" fill="#5b21b6">(no #updr; [propext, Classical.choice, Quot.sound])</text>

    <!-- Arrows -->
    <path d="M 208 148 L 263 92" fill="none" stroke="#15803d" stroke-width="1.8" marker-end="url(#la-arrow)"/>
    <path d="M 208 198 L 263 236" fill="none" stroke="#1d4ed8" stroke-width="1.8" marker-end="url(#la-arrow)"/>
    <path d="M 556 79 L 615 79" fill="none" stroke="#0f766e" stroke-width="1.7" stroke-dasharray="5 3" marker-end="url(#la-arrow)"/>
    <text x="585" y="70" text-anchor="middle" font-size="9.5" fill="#0f766e">hand-copied</text>
    <path d="M 556 226 L 615 226" fill="none" stroke="#6d28d9" stroke-width="1.8" marker-end="url(#la-arrow)"/>
    <text x="585" y="218" text-anchor="middle" font-size="9.5" font-weight="600" fill="#4c1d95">refines</text>
  </svg>
  <figcaption>How the lock proofs and cross-checks fit together. Finite Veil models step LeanPi's process with <code>lockStep</code> directly and are cross-checked for config files by standalone <code>tla/ConfigLock.tla</code> in TLC. Unbounded <code>N</code>-process proofs pair concrete Lean simulation systems with abstract Veil SMT invariants replayed inside Lean's kernel.</figcaption>
</figure>
"##

@[directive]
def lockProofArchDiagram : DirectiveExpanderOf Unit
  | _, _ => ``(Verso.Doc.Block.other (Block.svgFigure $(quote lockProofArchDiagramSvg)) #[])

private def twoLeanTimelineDiagramSvg : String := r##"
<figure class="lp_diagram">
  <svg viewBox="0 0 920 340" role="img" aria-label="Timeline of the K11 zero-stall twoLean failure next to Pi's OAuth refresher" xmlns="http://www.w3.org/2000/svg">
    <defs>
      <marker id="t2-arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">
        <path d="M 0 1 L 10 5 L 0 9 z" fill="#334155"/>
      </marker>
      <marker id="t2-red" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">
        <path d="M 0 1 L 10 5 L 0 9 z" fill="#b91c1c"/>
      </marker>
    </defs>

    <!-- Swimlane headers -->
    <rect x="20" y="16" width="175" height="34" rx="6" fill="#fef3c7" stroke="#b45309" stroke-width="1.5"/>
    <text x="107" y="38" text-anchor="middle" font-size="11.5" font-weight="700" fill="#78350f">Pi refresher (2)</text>
    <line x1="107" y1="50" x2="107" y2="322" stroke="#fde68a" stroke-width="1.5" stroke-dasharray="4 4"/>

    <rect x="215" y="16" width="175" height="34" rx="6" fill="#f8fafc" stroke="#64748b" stroke-width="1.5"/>
    <text x="302" y="38" text-anchor="middle" font-size="11.5" font-weight="700" fill="#334155">Starting Pi (3, 10s)</text>
    <line x1="302" y1="50" x2="302" y2="322" stroke="#cbd5e1" stroke-width="1.5" stroke-dasharray="4 4"/>

    <rect x="410" y="16" width="175" height="34" rx="6" fill="#eff6ff" stroke="#1d4ed8" stroke-width="1.5"/>
    <text x="497" y="38" text-anchor="middle" font-size="11.5" font-weight="700" fill="#1e3a8a">LeanPi 0 (victim)</text>
    <line x1="497" y1="50" x2="497" y2="322" stroke="#bfdbfe" stroke-width="1.5" stroke-dasharray="4 4"/>

    <rect x="605" y="16" width="175" height="34" rx="6" fill="#f0fdf4" stroke="#15803d" stroke-width="1.5"/>
    <text x="692" y="38" text-anchor="middle" font-size="11.5" font-weight="700" fill="#14532d">LeanPi 1 (new owner)</text>
    <line x1="692" y1="50" x2="692" y2="322" stroke="#bbf7d0" stroke-width="1.5" stroke-dasharray="4 4"/>

    <rect x="798" y="16" width="106" height="34" rx="6" fill="#f1f5f9" stroke="#334155" stroke-width="1.5"/>
    <text x="851" y="38" text-anchor="middle" font-size="11.5" font-weight="700" fill="#0f172a">Lock dir</text>

    <!-- Row 1: t=0 -->
    <rect x="28" y="64" width="158" height="30" rx="5" fill="#fffbeb" stroke="#f59e0b" stroke-width="1.3"/>
    <text x="107" y="83" text-anchor="middle" font-size="10.5" fill="#78350f">1. mkdir + HTTP (15s timer)</text>
    <text x="851" y="83" text-anchor="middle" font-size="10.5" font-weight="600" fill="#78350f">gen 1 (Pi 2)</text>

    <!-- Row 2: t=11 -->
    <rect x="223" y="106" width="158" height="30" rx="5" fill="#f1f5f9" stroke="#64748b" stroke-width="1.3"/>
    <text x="302" y="125" text-anchor="middle" font-size="10.5" fill="#0f172a">2. t=11s: stale rmdir + read</text>
    <text x="851" y="125" text-anchor="middle" font-size="10.5" fill="#475569">free</text>

    <!-- Row 3: LeanPi 0 acquires -->
    <rect x="418" y="148" width="158" height="30" rx="5" fill="#eff6ff" stroke="#1d4ed8" stroke-width="1.3"/>
    <text x="497" y="167" text-anchor="middle" font-size="10.5" fill="#1e3a8a">3. mkdir + HTTP + polls</text>
    <text x="851" y="167" text-anchor="middle" font-size="10.5" font-weight="600" fill="#1e3a8a">gen 3 (LP 0)</text>

    <!-- Row 4: Pi 2 aborts & unchecked rmdir -->
    <rect x="28" y="190" width="350" height="30" rx="5" fill="#fef2f2" stroke="#dc2626" stroke-width="1.5"/>
    <text x="203" y="209" text-anchor="middle" font-size="10.5" font-weight="700" fill="#991b1b">4. Pi 2 aborts: unchecked rmdir deletes LP 0's lock!</text>
    <text x="851" y="209" text-anchor="middle" font-size="10.5" font-weight="700" fill="#b91c1c">free (stolen)</text>

    <!-- Row 5: LeanPi 1 acquires -->
    <rect x="613" y="232" width="158" height="30" rx="5" fill="#f0fdf4" stroke="#15803d" stroke-width="1.3"/>
    <text x="692" y="251" text-anchor="middle" font-size="10.5" fill="#14532d">5. mkdir (creates gen 4)</text>
    <text x="851" y="251" text-anchor="middle" font-size="10.5" font-weight="600" fill="#14532d">gen 4 (LP 1)</text>

    <!-- Row 6: LeanPi 0 touches & records gen 4, commits -->
    <rect x="418" y="276" width="353" height="36" rx="5" fill="#fef2f2" stroke="#dc2626" stroke-width="1.7"/>
    <text x="594" y="293" text-anchor="middle" font-size="10.5" font-weight="700" fill="#991b1b">6. LP 0 touches &amp; records LP 1's lock (contBroken),</text>
    <text x="594" y="307" text-anchor="middle" font-size="10.5" fill="#7f1d1d">passes pre-verify a tick later, and commits without owning lock</text>
    <text x="851" y="298" text-anchor="middle" font-size="10.5" font-weight="700" fill="#b91c1c">BREACH</text>
  </svg>
  <figcaption>Zero-stall <code>twoLean</code> replay (<code>LeanPiSpec/AuthLockKernel.lean:2640-2643</code>, row K11). Because <code>proper-lockfile</code> removes <code>auth.json.lock</code> without an owner check on release, LeanPi 0 loses its lock and adopts LeanPi 1's replacement lock on its next touch.</figcaption>
</figure>
"##

@[directive]
def twoLeanTimelineDiagram : DirectiveExpanderOf Unit
  | _, _ => ``(Verso.Doc.Block.other (Block.svgFigure $(quote twoLeanTimelineDiagramSvg)) #[])

end LeanPiDocs
