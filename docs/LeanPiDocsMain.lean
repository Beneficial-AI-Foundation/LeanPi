import VersoManual
import LeanPiDocs

open Verso.Genre Manual

def docsCss : String :=
"
table.tabular {
  border-collapse: collapse;
  border-spacing: 0;
  width: 100%;
  margin: 1.25rem 0;
  font-size: 0.88rem;
  line-height: 1.45;
  display: block;
  overflow-x: auto;
}
table.tabular th,
table.tabular td {
  border: 1px solid #d0d7de;
  padding: 0.5rem 0.65rem;
  vertical-align: top;
  text-align: left;
}
table.tabular th {
  background-color: #f6f8fa;
  font-weight: 600;
}
table.tabular tbody tr:nth-child(even) {
  background-color: #fafbfc;
}
"

def config : RenderConfig where
  emitTeX := false
  emitHtmlSingle := .immediately
  emitHtmlMulti := .immediately
  htmlDepth := 2
  destination := "_out/docs"
  extraCss := Std.HashSet.ofList [⟨docsCss⟩]

def main := manualMain (%doc LeanPiDocs) (config := config)
