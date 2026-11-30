import VersoManual
import LeanPiDocs.Evidence
import LeanPiDocs.Claims
import LeanPiDocs.Areas
import LeanPiDocs.Races
import LeanPiDocs.NotCovered
import LeanPiDocs.CheckYourself

open Verso.Genre Manual

#doc (Manual) "Formal Verification of LeanPi" =>

This manual explains what was formally checked about LeanPi (a Lean 4.35.0 port of the Pi 1.5.2 coding agent) at commit `6c405e4`.
It is written for software engineers who do not use Lean or Veil.
It defines each kind of verification evidence once, lists every verified property and candidate race with its exact repository location and limits, states plainly which rows fail on the production kernel or in the finite models, and records what remains outside verification.

{include 1 LeanPiDocs.Evidence}

{include 1 LeanPiDocs.Claims}

{include 1 LeanPiDocs.Areas}

{include 1 LeanPiDocs.Races}

{include 1 LeanPiDocs.NotCovered}

{include 1 LeanPiDocs.CheckYourself}
