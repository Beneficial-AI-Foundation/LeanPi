> [!WARNING]
> **Use with caution: AI was heavily involved in the project.**
> LeanPi is a work in progress.
> AI agents wrote most of the code, proofs, models, and documentation under human direction.
> Other AI models did most of the review, and no independent reviewer has audited the project.
> The formal checks cover only the narrow properties listed in [FV-LEDGER.md](FV-LEDGER.md) and [the manual source](docs/), under stated assumptions.
> Do not rely on LeanPi for anything important.

# LeanPi

LeanPi is a Lean 4 port of the [Pi coding agent](https://www.npmjs.com/package/@earendil-works/pi-coding-agent) (version 1.5.2). It is a terminal coding agent like Pi, Claude Code or Codex. It reads and writes Pi's files, so it shares your Pi login, settings, sessions, skills, prompts and themes. [DESIGN.md](DESIGN.md) lists what is not at parity with Pi yet.

## Install on macOS

These steps are for an Apple Silicon Mac. The build expects Homebrew in `/opt/homebrew`, where it lives on Apple Silicon; Intel Macs are untested.

**For an agent following these steps:** run them in order and check each result before you continue. Two steps can need the user: the Xcode Command Line Tools dialog and the browser sign-in in step 7. Stop at those and ask. Never print or edit `~/.pi/agent/auth.json`.

1. **Xcode Command Line Tools.** `xcode-select -p` must print a path. If it fails, run `xcode-select --install` and wait for the user to finish the dialog. LeanPi links against the macOS 26 SDK in the Command Line Tools, so `ls /Library/Developer/CommandLineTools/SDKs/MacOSX26.sdk` must succeed. Lean's bundled linker cannot read the newer macOS 27 SDK; if only that one is installed, stop and tell the user.
2. **Homebrew and libyaml.** `brew --version` must work (see https://brew.sh). Then run `brew install libyaml`.
3. **elan, the Lean toolchain manager.** If `elan --version` fails, run:
   ```sh
   curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
   source "$HOME/.elan/env"
   ```
   The repository pins Lean 4.35.0 in `SRC/LEAN/lean-toolchain`, and the first build downloads it.
4. **Get the code.** Clone the repository, or use an existing checkout:
   ```sh
   git clone https://github.com/Beneficial-AI-Foundation/LeanPi.git ~/LeanPi
   cd ~/LeanPi && git switch main && git pull
   ```
5. **Build.** In the checkout, run `(cd SRC/LEAN && lake build)`. The first build takes several minutes. The binary is `SRC/LEAN/.lake/build/bin/leanpi`.
6. **Put it on your PATH.**
   ```sh
   mkdir -p ~/.local/bin
   ln -sf "$PWD/SRC/LEAN/.lake/build/bin/leanpi" ~/.local/bin/leanpi
   ```
   Open a new terminal and run `command -v leanpi`. If it prints nothing, add `export PATH="$HOME/.local/bin:$PATH"` to `~/.zshrc`, open another new terminal and check again.
7. **Sign in.** If Pi is already signed in to OpenAI Codex (ChatGPT), skip this step: LeanPi uses the same login. Otherwise run `leanpi --login openai-codex`, and the user completes the sign-in in the browser. To use an API key instead, export `ANTHROPIC_API_KEY` or `OPENAI_API_KEY` in the shell, and in `~/.zshrc` for new terminals, then pass the matching `--provider anthropic` or `--provider openai` to `leanpi`. [Sign in and API keys](#sign-in-and-api-keys) has the details.
8. **Smoke test.** `leanpi -p --no-session "Reply with the single word OK"` must print `OK` (with an API key, add the `--provider` flag from step 7). This sends one short request on the user's account and saves no session. If it prints `Codex credential missing from auth.json`, LeanPi picked Codex and has no Codex sign-in: finish step 7.

Then type `leanpi` in any directory to start the TUI (with an API key, `leanpi --provider anthropic` or `leanpi --provider openai`). macOS file names ignore case, so `LeanPi` works too. Type `/help` for the commands; there is no `--help` flag. `/model`, `/new`, `/resume`, `/tree`, `/settings` and `/login` work as in Pi.

## Sign in and API keys

LeanPi needs credentials for a model provider. It has three built-in providers:

- **OpenAI Codex**, with your ChatGPT plan. You sign in once in the browser (OAuth).
- **Anthropic**, with an API key.
- **OpenAI**, with an API key.

LeanPi and Pi share the OpenAI Codex sign-in and saved API keys. Both keep them in `~/.pi/agent/auth.json`. Set `PI_CODING_AGENT_DIR` to use another directory.

### Sign in to OpenAI Codex

1. Run `leanpi --login openai-codex`. LeanPi prints a sign-in URL and tries to open it in the browser. If the browser does not open, open the printed URL yourself.
2. Sign in to ChatGPT. The browser then returns to LeanPi at `http://localhost:1455/auth/callback`.
3. If the browser cannot reach that address, for example because it runs on another computer, copy the authorization code or the full redirect URL from the browser. Paste it into the terminal and press Enter.

LeanPi prints `Signed in to OpenAI Codex`, saves the tokens and refreshes them when needed. `leanpi --logout openai-codex` removes the sign-in. In the TUI, `/login` and `/logout` do the same.

OpenAI Codex is the only provider with a browser sign-in in LeanPi. For Anthropic and the OpenAI API, use an API key.

### Use an API key

Run only the line for your provider, with your key in place of `...`:

```sh
export ANTHROPIC_API_KEY="..."   # Anthropic
export OPENAI_API_KEY="..."      # OpenAI
```

Add the same line to `~/.zshrc` so that new terminals have it too. If you also have an OpenAI Codex sign-in, start LeanPi with `leanpi --provider anthropic` or `leanpi --provider openai`, because LeanPi tries OpenAI Codex first.

LeanPi also reads an API key that Pi saved in `auth.json`, an entry with `"type": "api_key"`. When `auth.json` and the environment variable both have a key for a provider, LeanPi uses the key in `auth.json`. A saved key can name an environment variable as `$NAME` or `${NAME}`, and LeanPi puts in its value. If a saved key starts with `!` (a Pi command key), LeanPi stops with `Command-valued API key is unsupported`, even when the environment variable has a key. Replace the value of its `key` field with the key itself or with `$NAME`.

### Choose the provider

LeanPi takes the provider from the first of these that is set:

1. `--provider <name>`.
2. The provider part of `--model <provider>/<model-id>`.
3. The model of the session that you continue or resume.
4. `defaultProvider` in Pi's `settings.json`.

Otherwise LeanPi looks for a model with credentials. A `--model` without a provider, or `defaultModel`, picks a matching model: one with credentials if there is one, otherwise the first match. If no model matches, LeanPi tries that model ID with OpenAI Codex. With no model named, LeanPi tries the default models of OpenAI Codex, Anthropic and OpenAI in that order, then the other models. If no model has credentials, it uses OpenAI Codex.

In the TUI, `/model` changes the model and its provider. If LeanPi prints `No API key configured for anthropic` (or `openai`), it chose that provider and found no key for it. `Codex credential missing from auth.json` means that LeanPi chose OpenAI Codex and found no sign-in.

## Update and uninstall

- Update: `leanpi --update` (or `leanpi update`). It runs `scripts/update.sh` in the checkout the binary was built from: `git pull --ff-only`, then `(cd SRC/LEAN && lake build)`. The link in `~/.local/bin` then runs the new build. For an installation that still points to the old root build directory, pull the changes and run `sh scripts/update.sh` from the checkout once. It builds the new executable and forwards the old build path to it.
- Update Pi packages: `leanpi update-packages` updates every installed package, `leanpi update-packages <source>` one. Pi's `leanpi update --extensions` still works.
- Try an unmerged branch: `git switch <branch> && (cd SRC/LEAN && lake build)`. Switch back to `main` and rebuild to return.
- Uninstall: `rm ~/.local/bin/leanpi`, then delete the checkout if you like.

## What LeanPi shares with Pi

LeanPi uses Pi's agent directory, `~/.pi/agent`, or `PI_CODING_AGENT_DIR` when that is set. Sessions from either tool show up in the other's `/resume`. Settings changed in one apply to the other, and `leanpi install` and `leanpi remove` manage the same packages as `pi install` and `pi remove`. Packages that contain TypeScript extensions only work after they are ported to Lean; `leanpi list` shows which ones.

To try LeanPi without touching Pi's data, give it its own directory and sign in there:

```sh
PI_CODING_AGENT_DIR=~/.leanpi-sandbox leanpi --login openai-codex
PI_CODING_AGENT_DIR=~/.leanpi-sandbox leanpi
```

## Linux release

The Linux recipe builds for Debian 12 on x86_64. The binary uses Debian's
`libcurl4`, `libyaml-0-2` and `libutf8proc2`. Install `ca-certificates` for
HTTPS access to providers. Sign-in uses `openssl`. Credential storage,
refresh and logout use `acl`.

`/usr/bin/stty` handles terminal settings. The optional `xdg-utils` package
provides `xdg-open` for browser sign-in. You can open the printed URL yourself.

Linux has no bundled clipboard backend. The copy command uses a compatible
`pbcopy` command if you supply one on your PATH. Git and npm are needed only
for their respective package sources.

## Development

[Lean source layout](SRC/LEAN/README.md) explains where to find the implementation, models and proofs.

`LEANPI_LIVE=0 tests/run.sh` runs the offline test suite. `python3 -I tests/rpc.py --oracle` compares LeanPi with an installed Pi.
