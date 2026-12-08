# LeanPi design

Goal: a Lean 4.35.0 TUI coding agent equivalent to Pi (@earendil-works/pi-coding-agent 1.5.2, reference at ~/.local/lib/node_modules/@earendil-works/pi-coding-agent).

## Decisions (settled with the user)
1. Scope: everything feasible (core, skills, templates, themes, RPC/JSON modes, extensions, package manager). Build order below; the TUI must not be starved by breadth.
2. Providers: OpenAI OAuth (ChatGPT/Codex backend) first, full PKCE login plus token reuse and refresh; then Anthropic and OpenAI-compatible. Keys: env, then ~/.pi/agent/auth.json.
3. HTTP/SSE: libcurl through a Lake C target (curl_multi pull API; Lean drives the loop, no C-to-Lean callbacks).
4. Terminal: stty raw mode + ANSI + differential renderer; C shim for resize/poll only if flaky.
5. Compatibility: read/write Pi's JSONL sessions, settings.json, AGENTS.md.
6. Plain Lean 4.35, no Mathlib, no proofs. Use Lean.Data.Json and Std (Std.Async TCP exists, so the OAuth callback server needs no C).
7. Extensions: Lean modules compiled in.
8. Autonomous; local commits only; no push or PR without asking.

Building on macOS requires libyaml for skill and prompt template frontmatter (`brew install libyaml`).
The implementation is under `SRC/LEAN/CODE/` and `SRC/LEAN/c/`. See the
[Lean source layout](SRC/LEAN/README.md) for the model and proof directories.

## Safety rules
- Never print or hand to workers the contents of ~/.pi/agent/auth.json.
- Tests use a temporary agent dir (PI_CODING_AGENT_DIR or equivalent); never write to ~/.pi/agent.
- Never refresh real OAuth tokens until write-back (Pi's lock protocol) is tested on a fixture.

## Known parity tradeoffs

- An I/O failure after truncation can leave a partial file when writing files, `settings.json`, or `trust.json` in place. Pi uses the same write strategy.
- An external in-place restore of an open session file to an earlier record can go undetected.
- Settings and trust locks have a 10-second stale threshold and receive no refresh. Pi can reclaim the lock if LeanPi stalls for more than 10 seconds between reading and writing.
- The `auth.json` lock assumes that no process stalls for several seconds inside a locked operation. A starting Pi removes a lock whose mtime is more than 10 seconds old, and once it has seen such an mtime it calls `rmdir` without checking again, so a later touch or check by LeanPi cannot prevent the removal. LeanPi renews before the locked action, at each HTTP poll and before writing. It touches the lock once 2 seconds have passed since the saved pre-touch clock sample (initially sampled after recording the lock mtime). If a poll finds the lock's mtime already 2.1 seconds old after a quick previous touch, a 7.95-second stall before the next touch lets Pi see an mtime older than 10 seconds and remove the lock before LeanPi writes. LeanPi accepts this risk. The Veil model in `SRC/LEAN/SPEC/LeanPiSpec/Definitions/Models/AuthLock.lean` and `SRC/LEAN/SPEC/LeanPiSpec/SECONDARY_SPECS/Slow/AuthLockThreshold.lean` checks these windows in one-second ticks. With LeanPi, Pi's startup reader and Pi's writer, all invariants hold for up to 8 ticks of stall by one process. LeanPi's lock and data checks first fail at 9 ticks. Pi's own lock can fail with no stall: a starting Pi can remove a Pi refresh's lock once its mtime is more than 10 seconds old, before the refresh first updates it at 15 seconds.
- `export_html` refuses the session file and symlinks to it, but not a hard link to it or a path swapped just before the write. Pi checks neither.

## Not yet at parity

- LeanPi registers the extra Codex accounts from `pi-codex-multi`'s global `multi-pass.json` and `MULTI_SUB`. The extension's `/subs`, project account restrictions, pools, rotation, failover, and quota state are still unported.
- TypeScript and JavaScript extensions do not run. LeanPi loads package skills, prompts and themes, and `leanpi list` identifies unsupported extension code. The compiled Powerline footer is enabled by the `npm:pi-powerline-footer` package setting and uses its extension filters.
- Powerline features still to port include Bash mode and its transcript, editor stash, delayed send, Powerline Queue and `/queue`, working vibes and `/vibe`, the welcome overlay, `/cd`, quote-reply, auto-follow-up, currency conversion, the last-prompt widget, editor performance probes, and `theme.json` colour overrides.
- Configured packages that are missing at startup are skipped with a warning, not installed. Run `leanpi install` or `leanpi update-packages`.
- RPC and JSON: bash output is not stripped of control sequences, `export_html` writes a plain transcript, threshold compaction runs before a provider call but not after the response, the retry budget resets only when the prompt settles, `prompt` is acknowledged before preparation, and hook failures go to stderr instead of an `extension_error` record.
- Packages: `file://` URLs are treated as git remotes rather than local paths, git URL identities keep query strings and reject a trailing slash, pnpm's symlinked installs are refused, and remote `.tgz` specs are read as local paths.

## Build order
skeleton (curl link, stream, raw tty, print mode) -> agent loop + tools + sessions -> TUI -> OAuth login -> slash commands/model switching/compaction -> skills/templates/themes -> RPC/JSON -> extensions/package manager.
Done = driven in a pty through a prompt and a tool call.
