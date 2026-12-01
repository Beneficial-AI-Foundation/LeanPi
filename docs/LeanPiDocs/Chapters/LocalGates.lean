import VersoManual
import VersoBlueprint
import LeanPi.Guard
import LeanPi.Settings
import LeanPi.PackageSource
import LeanPi.Auth
import LeanPiDocs.Code

open Verso.Genre
open Verso.Genre.Manual
open Informal
open LeanPiDocs

#doc (Manual) "Local safety gates" =>

Before multiple threads or competing processes enter, LeanPi enforces four single-call boundaries with pure Lean functions, private-constructor witnesses, and build-time theorems: tool-call authorization, untrusted repository isolation, package source parsing, and byte-exact `auth.json` edits.

# Tool-call permits (P2)

When a language model reply asks to run a tool, LeanPi checks five conditions before calling the tool body: the reply did not hit the output token limit (which could cut off JSON arguments), the run was not aborted before guards ran, the tool matches an active registered name with no namespace, every extension guard returned `none` without throwing, and (when all prior checks pass) the run was not aborted while the guards ran.

`LeanPi/Guard.lean` encodes that gate with an unforgeable `Permit` indexed by the specific `ToolCall`.
Every built-in tool runner in `LeanPi/Tools.lean` and every extension tool `invoke` function requires a `Permit call` argument, and `LeanPi.Audit.run` checks that only `Guard.authorizeCall` can construct one.

::::definition "guard_permit" (lean := "LeanPi.Guard.Permit")
:::LeanPiDocs.pair LeanPi.Guard.Permit -docstrings -comments
For any `call : ToolCall`, `Permit call` is a zero-field structure whose constructor `mk` is `private`.
Passing a `Permit call` proves that `authorizeCall` accepted that exact call, without carrying runtime data.
:::
::::

::::definition "guard_rejection" (lean := "LeanPi.Guard.Rejection")
:::LeanPiDocs.pair LeanPi.Guard.Rejection -docstrings -comments
`Rejection` lists the four reasons a model tool call is refused: `truncated` (output token limit reached), `aborted` (run aborted before or during guards), `unknownTool` (no active tool matches the name, or the call carries a namespace), or `blocked reason` (a guard returned a denial string or threw an exception).
:::
::::

::::definition "guard_first_denial" (lean := "LeanPi.Guard.firstDenial")
:::LeanPiDocs.pair LeanPi.Guard.firstDenial -docstrings -comments
`firstDenial` evaluates a list of monadic guard actions from left to right and returns the first `some reason` result, skipping all later guards.
If every guard returns `none`, it returns `none`.
:::
::::

::::theorem "thm_first_denial_none" (lean := "LeanPi.Guard.firstDenial_none") (uses := "guard_first_denial")
:::LeanPiDocs.pair LeanPi.Guard.firstDenial_none (part := "signature") -docstrings -comments
For any list `os : List (Option String)` of already-obtained guard outcomes lifted into `Id`, `firstDenial` returns `none` if and only if every element of `os` is `none`.
:::
::::

::::proof "thm_first_denial_none"
By structural induction on `os`.
The empty list evaluates to `none`; for `o :: os`, case analysis on `o` returns `some reason` immediately on `some` and applies the induction hypothesis on `none`.
::::

::::definition "guard_check_gate" (lean := "LeanPi.Guard.checkGate") (uses := "guard_rejection")
:::LeanPiDocs.pair LeanPi.Guard.checkGate -docstrings -comments
`checkGate` computes the pure allow-or-reject decision for one call from five inputs: `truncated`, `abortedBefore`, `known`, the optional guard `denial`, and `abortedAfter`.
It returns `.ok ()` only after all five checks pass in order.
:::
::::

::::theorem "thm_check_gate_ok" (lean := "LeanPi.Guard.checkGate_ok") (uses := "guard_check_gate")
:::LeanPiDocs.pair LeanPi.Guard.checkGate_ok (part := "signature") -docstrings -comments
For every `t a k : Bool`, `d : Option String`, and `a' : Bool`, `checkGate t a k d a' = .ok ()` holds if and only if `t = false`, `a = false`, `k = true`, `d = none`, and `a' = false`.
:::
::::

::::proof "thm_check_gate_ok"
Exhaustive case analysis on the four booleans and `Option` (`cases t <;> cases a <;> cases k <;> cases d <;> cases a'`), unfolding `checkGate`.
::::

::::definition "guard_authorize_call" (lean := "LeanPi.Guard.authorizeCall") (uses := "guard_permit, guard_first_denial, guard_check_gate")
:::LeanPiDocs.pair LeanPi.Guard.authorizeCall -docstrings -comments
`authorizeCall` is the sole function allowed to call `Permit.mk`.
It skips the guards when the call is truncated, aborted, or unknown, and catches any exception thrown by an extension guard as `some "Extension <name> tool_call failed: <error>"`.
If no guard denies the call, it re-reads the abort flag after the guards.
It then maps `checkGate`'s `.ok ()` to `Permit.mk`.
:::
::::

`LeanPi/Verified.lean` pins `firstDenial_none` to `[propext, Quot.sound]`, `checkGate_ok` to `[propext]`, and `checkGate` itself to `[]`.
In `Agent.execute`, a rejected call returns an error tool result, and a `.blocked` rejection skips `afterToolCall` hooks.
Two boundaries sit outside these theorems: `authorizeCall` feeding real abort reads and guard results is checked by review and `tests/AgentTests.lean`, and RPC's direct user `bash` command (`LeanPi/Rpc.lean:287-304`) calls `Tools.executeBash` without a `Permit` because the user invokes it directly, not the model.

# Untrusted project isolation (P1)

A cloned repository can contain a `.pi/settings.json` file specifying `shellPath`, `shellCommandPrefix`, `packages`, or `defaultTools`, as well as project skills, prompts, and themes.
Running LeanPi inside an untrusted checkout must not apply those project overrides.

`LeanPi/Settings.lean` puts a repository root and its parsed `.pi/settings.json` object behind a private-constructor witness `ProjectAccess`.
`Settings.load` hands `project.map (·.settings)` to `resolve`, and `LeanPi/Resources.lean` reads project resource roots only through `Option ProjectAccess`.

::::definition "settings_project_access" (lean := "LeanPi.Settings.ProjectAccess")
:::LeanPiDocs.pair LeanPi.Settings.ProjectAccess -docstrings -comments
`ProjectAccess` pairs an absolute project `root : FilePath` (canonicalized with `realPath` when available) with its parsed `settings : Json` behind a private constructor `mk`.
`LeanPi.Audit.run` checks that only private `Settings.mintAccess` constructs a value of this type.
:::
::::

::::definition "settings_project_inputs" (lean := "LeanPi.Settings.projectInputs")
:::LeanPiDocs.pair LeanPi.Settings.projectInputs -docstrings -comments
Given a trust decision `trusted`, a directory `root`, and the parse result `raw : Except ε Json` of `.pi/settings.json`, `projectInputs` returns `raw.map (fun s => some (root, s))` when `trusted = true` and `.ok none` when `trusted = false`.
:::
::::

::::theorem "thm_project_inputs_untrusted" (lean := "LeanPi.Settings.projectInputs_untrusted") (uses := "settings_project_inputs")
:::LeanPiDocs.pair LeanPi.Settings.projectInputs_untrusted (part := "signature") -docstrings -comments
For every `root : FilePath` and every `raw : Except ε Json` (including a parse error), `projectInputs false root raw = .ok none`.
:::
::::

::::proof "thm_project_inputs_untrusted"
Direct definitional equality (`rfl`) from the `false` branch of `projectInputs`.
::::

::::definition "settings_mint_access" (uses := "settings_project_access, settings_project_inputs")
:::LeanPiDocs.sourcePair "LeanPi.Settings.mintAccess" (path := "LeanPi/Settings.lean") (startLine := 213) (endLine := 216) (hash := "ae5d7bfbc2a7c754")
Private `mintAccess` maps the `Option (FilePath × Json)` produced by `projectInputs` through `ProjectAccess.mk`.
Because `mintAccess` is private and pinned in `LeanPi.Audit.witnesses`, no other module can forge a `ProjectAccess`.
:::
::::

::::theorem "thm_mint_access_untrusted" (lean := "LeanPi.Settings.mintAccess_untrusted") (uses := "settings_mint_access")
:::LeanPiDocs.pair LeanPi.Settings.mintAccess_untrusted (part := "signature") -docstrings -comments
For every `root : FilePath` and every `raw : Except ε Json`, `mintAccess false root raw = .ok none`.
:::
::::

::::proof "thm_mint_access_untrusted"
Direct definitional equality (`rfl`), unfolding `mintAccess` and `projectInputs`.
::::

Both theorems are pinned to `[propext, Classical.choice, Quot.sound]` in `LeanPi/Verified.lean`, alongside negative checks that `ProjectAccess` cannot be constructed outside `LeanPi/Settings.lean`.
Four paths sit outside `ProjectAccess`: `Settings.load` still reads `sessionDir` from `.pi/settings.json` regardless of trust to match Pi (`LeanPi/Settings.lean:294-296`), `readConfig` still acquires the config lock when reading an existing `.pi/settings.json`, `Prompt.context` reads `AGENTS.md` and `CLAUDE.md`, and Powerline runs `git` status.
Computing the `trusted` boolean from `trust.json` (`storedTrust`) is `IO` outside P1.

# Package source parsing (P4)

`leanpi install` and `settings.json` accept package strings for `npm`, `git`, or local paths.
Because LeanPi passes parsed `git` and `npm` fields to subprocesses and joins `git` path segments under its managed package directory, a malformed source string could traverse out of the managed directory (`..`, `%2e`, `/`, `\`) or inject a leading-dash option (`-oProxyCommand=...`, `-main`) into `ssh`, `git`, or `npm`.

::::definition "pkg_valid_part" (lean := "LeanPi.PackageSource.validPart")
:::LeanPiDocs.pair LeanPi.PackageSource.validPart -docstrings -comments
A path segment `part` satisfies `validPart` when it is non-empty, is neither `.` nor `..`, contains no `/`, `\`, NUL (`\x00`), or whitespace, and contains none of `%2e`, `%2f`, `%5c`, or `%00` in any ASCII case.
:::
::::

::::definition "pkg_parse" (lean := "LeanPi.PackageSource.parse") (uses := "pkg_valid_part")
:::LeanPiDocs.pair LeanPi.PackageSource.parse -docstrings -comments
`parse` trims a raw package string, rejects empty or NUL-containing input, and parses an `.npm` specifier (rejecting empty or `-`-prefixed specs), a `.git` descriptor validated by `gitSource` and `checkGit`, or a `.local` path when no recognized `npm:` or git/URL prefix matches.
:::
::::

::::theorem "thm_parse_safe" (lean := "LeanPi.PackageSource.parse_safe") (uses := "pkg_parse, pkg_valid_part")
:::LeanPiDocs.pair LeanPi.PackageSource.parse_safe (part := "signature") -docstrings -comments
For every input string `raw`:

1. If `parse raw = .ok (.git g)`, then every segment in `g.segments` satisfies `validPart`, `g.path` equals `g.segments` joined with `/`, `g.repo` starts with one of the six allowed prefixes (`https://`, `http://`, `ssh://`, `git://`, `file://`, `git@`), and any `ref = some r` does not start with `-`.
2. If `parse raw = .ok (.npm s n v)`, then `s` is non-empty and does not start with `-`.
:::
::::

::::proof "thm_parse_safe"
Unfolds `parse` and splits on each branch.
The `.npm` branch follows directly from the guard rejecting empty or `-`-prefixed specs; the `.git` branch delegates to `gitSource_safe`, `gitTail_safe`, and `checkGit_eq_some`, which unpack the conjunction checked by `checkGit` and `validRevision`.
::::

`parse_safe` is pinned to `[propext, Classical.choice, Quot.sound]`, and `LeanPi/PackageSource.lean:179-186` pins `#guard` rejections for traversal and option-injection strings (including `ssh://-oProxyCommand=x@host/a/b` and `git:github.com/o/r@-main`).
The theorem covers parsed text for `.git` and `.npm` results only.
Outside `parse_safe`, `Packages.localPath` resolves `.local` installs, while `Packages.managedPath` and `Packages.gitTarget` handle managed git checkouts and on-disk symlinks.

# Byte-exact `auth.json` splices (P3)

`~/.pi/agent/auth.json` stores credentials for multiple providers shared with Node.js Pi.
Re-parsing the whole file into `Lean.Json` and re-serializing it on an OAuth refresh would rewrite sibling entries, and Lean's JSON parser equates values that JavaScript distinguishes (for example `-0` versus `0`, or a lone UTF-16 surrogate versus `U+FFFD`).

`LeanPi/Auth.lean` therefore edits `auth.json` by splicing only the target provider's entry and checking the resulting text with a proof-carrying runtime checker `checkSplice`.
`Auth.writeEntries` installs a replacement file only when it holds a `CheckedSplice` witness, so no correctness theorem is needed for the edit generator itself.

::::definition "auth_outside_target" (lean := "LeanPi.Auth.outsideTarget")
:::LeanPiDocs.pair LeanPi.Auth.outsideTarget -docstrings -comments
`outsideTarget locked provider text` scans both strings as single JSON objects and compares their raw UTF-8 bytes (including any byte order mark) via longest common prefix and suffix.
It returns `true` only when every byte outside `provider`'s `targetZone` (the entry together with its adjacent comma and whitespace) is byte-for-byte identical, whether `provider` is updated, removed, added, or absent from both texts.
:::
::::

::::theorem "thm_siblings_of_check" (lean := "LeanPi.Auth.siblings_of_check")
:::LeanPiDocs.pair LeanPi.Auth.siblings_of_check (part := "signature") -docstrings -comments
Let `a` and `b` be the scanned raw `(decodedKey, rawKey, rawValue)` member lists of the locked and proposed texts.
If every key appearing in `a` or `b` other than `provider` has equal `rawLookup` slices in `b` and `a`, then for every key `q ≠ provider` (including keys absent from both lists), `rawLookup b q = rawLookup a q`.
:::
::::

::::proof "thm_siblings_of_check"
Case split on whether `q` appears in `a.map (·.1) ++ b.map (·.1)`.
If it does, the boolean `List.all` check gives `rawLookup b q = rawLookup a q`; if it does not, `rawLookup_of_not_mem` shows both lookups return `none`.
::::

::::definition "auth_checked_splice" (lean := "LeanPi.Auth.CheckedSplice") (uses := "auth_outside_target")
:::LeanPiDocs.pair LeanPi.Auth.CheckedSplice -docstrings -comments
`CheckedSplice locked provider value` is a private-constructor witness carrying the candidate `text` together with five proofs: `provider` is ASCII (preventing surrogate decoding collisions), both `text` and `locked` pass `parseDoc` as single duplicate-free JSON objects, every key `q ≠ provider` keeps its exact raw key and raw value text while `provider` holds `value.map Json.compress`, and `outsideTarget locked provider text = true`.
:::
::::

::::definition "auth_check_splice" (lean := "LeanPi.Auth.checkSplice") (uses := "auth_checked_splice, thm_siblings_of_check")
:::LeanPiDocs.pair LeanPi.Auth.checkSplice -docstrings -comments
`checkSplice` runs all checks at run time, calls `siblings_of_check` to construct the universal sibling proof, and returns `some (CheckedSplice.mk ...)` if and only if every condition passes.
When `checkSplice` returns `none`, `Auth.writeEntries` refuses to replace `auth.json`.
:::
::::

`LeanPi/Verified.lean` pins `checkSplice` to `[propext, Classical.choice, Quot.sound]` and `siblings_of_check` to `[propext, Quot.sound]`, and `LeanPi/Auth.lean:340-375` pins build-time `#guard` checks rejecting changes to `-0`, lone surrogates, key order, sibling whitespace, duplicate keys, and byte order marks.
`CheckedSplice` governs edits to an existing locked `auth.json`; initial creation of an absent `auth.json` (`ensureAuthFile` before locking in `storeOAuth`) is a separate path outside `CheckedSplice`, and lock ownership during the rename is checked separately in Chapter 7.
