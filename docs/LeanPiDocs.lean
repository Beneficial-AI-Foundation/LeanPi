import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import LeanPiDocs.Chapters.Overview
import LeanPiDocs.Chapters.Binding
import LeanPiDocs.Chapters.LocalGates
import LeanPiDocs.Chapters.TranscriptSession
import LeanPiDocs.Chapters.RunLifecycle
import LeanPiDocs.Chapters.VeilRpc
import LeanPiDocs.Chapters.FileLocks
import LeanPiDocs.Chapters.Boundaries

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "LeanPi verification" =>

LeanPi is a Lean 4.35.0 port of the Pi 1.5.2 coding agent.
This manual explains what LeanPi does, how Lean theorems and Veil transition-system checks attach to the binary, what each verified boundary proves or checks, and what remains assumed or unverified.

Every definition and theorem box in this book pairs a plain-English statement on the left with the Lean declaration, model excerpt, or build check on the right.
Where a property carries hypotheses, runtime assumptions, or a known failure on production, the text states them directly.

{include 0 LeanPiDocs.Chapters.Overview}

{include 0 LeanPiDocs.Chapters.Binding}

{include 0 LeanPiDocs.Chapters.LocalGates}

{include 0 LeanPiDocs.Chapters.TranscriptSession}

{include 0 LeanPiDocs.Chapters.RunLifecycle}

{include 0 LeanPiDocs.Chapters.VeilRpc}

{include 0 LeanPiDocs.Chapters.FileLocks}

{include 0 LeanPiDocs.Chapters.Boundaries}

{blueprint_graph (direction := LR)}

{blueprint_summary}
