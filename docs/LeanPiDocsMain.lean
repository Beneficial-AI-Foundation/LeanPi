import VersoManual
import VersoBlueprint.PreviewManifest
import LeanPiDocs

open Verso Doc
open Verso.Genre Manual

def main (args : List String) : IO UInt32 :=
  Informal.PreviewManifest.blueprintMainWithPreviewData
    (%doc LeanPiDocs) args
    (extensionImpls := by exact extension_impls%)
    (config := { htmlDepth := 2, rootTocDepth := some 2 })
