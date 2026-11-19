# LeanPi design

Goal: a Lean 4.36.0 TUI coding agent equivalent to Pi (@earendil-works/pi-coding-agent 1.5.2, reference at ~/.local/lib/node_modules/@earendil-works/pi-coding-agent).

## Decisions (settled with the user)
1. Scope: everything feasible (core, skills, templates, themes, RPC/JSON modes, extensions, package manager). Build order below; the TUI must not be starved by breadth.
2. Providers: OpenAI OAuth (ChatGPT/Codex backend) first, full PKCE login plus token reuse and refresh; then Anthropic and OpenAI-compatible. Keys: env, then ~/.pi/agent/auth.json.
3. HTTP/SSE: libcurl through a Lake C target (curl_multi pull API; Lean drives the loop, no C-to-Lean callbacks).
4. Terminal: stty raw mode + ANSI + differential renderer; C shim for resize/poll only if flaky.
5. Compatibility: read/write Pi's JSONL sessions, settings.json, AGENTS.md.
6. Plain Lean 4.36, no Mathlib, no proofs. Use Lean.Data.Json and Std (Std.Async TCP exists, so the OAuth callback server needs no C).
7. Extensions: Lean modules compiled in.
8. Autonomous; local commits only; no push or PR without asking.

Building on macOS requires libyaml for skill and prompt template frontmatter (`brew install libyaml`).

## Safety rules
- Never print or hand to workers the contents of ~/.pi/agent/auth.json.
- Tests use a temporary agent dir (PI_CODING_AGENT_DIR or equivalent); never write to ~/.pi/agent.
- Never refresh real OAuth tokens until write-back (Pi's lock protocol) is tested on a fixture.

## Known parity tradeoffs

- An I/O failure after truncation can leave a partial file when writing files, `settings.json`, or `trust.json` in place. Pi uses the same write strategy.
- An external in-place restore of an open session file to an earlier record can go undetected.
- Settings and trust locks have a 10-second stale threshold and receive no refresh. Pi can reclaim the lock if LeanPi stalls for more than 10 seconds between reading and writing.

## Build order
skeleton (curl link, stream, raw tty, print mode) -> agent loop + tools + sessions -> TUI -> OAuth login -> slash commands/model switching/compaction -> skills/templates/themes -> RPC/JSON -> extensions/package manager.
Done = driven in a pty through a prompt and a tool call.
