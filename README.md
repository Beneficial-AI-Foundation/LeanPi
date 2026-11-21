# LeanPi

LeanPi is a Lean 4 port of the [Pi coding agent](https://www.npmjs.com/package/@earendil-works/pi-coding-agent) (version 1.5.2). It is a terminal coding agent like Pi, Claude Code or Codex. It reads and writes Pi's files, so it shares your Pi login, settings, sessions, skills, prompts and themes. [DESIGN.md](DESIGN.md) lists what is not at parity with Pi yet.

## Install on macOS

**For an agent following these steps:** run them in order and check each result before you continue. Two steps need the user: the Xcode Command Line Tools dialog and the browser sign-in. Stop at those and ask. Never print or edit `~/.pi/agent/auth.json`.

1. **Xcode Command Line Tools.** `xcode-select -p` must print a path. If it fails, run `xcode-select --install` and wait for the user to finish the dialog. LeanPi links against the macOS 26 SDK in the Command Line Tools, so `ls /Library/Developer/CommandLineTools/SDKs/MacOSX26.sdk` must succeed. Lean 4.36's linker cannot read the newer macOS 27 SDK; if only that one is installed, stop and tell the user.
2. **Homebrew and libyaml.** `brew --version` must work (see https://brew.sh). Then run `brew install libyaml`.
3. **elan, the Lean toolchain manager.** If `elan --version` fails, run:
   ```sh
   curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
   source "$HOME/.elan/env"
   ```
   The repository pins Lean 4.36.0 in `lean-toolchain`, and the first build downloads it.
4. **Get the code.** Clone it, or use an existing checkout:
   ```sh
   git clone https://github.com/Beneficial-AI-Foundation/LeanPi.git ~/LeanPi
   cd ~/LeanPi && git switch main && git pull
   ```
5. **Build.** In the checkout, run `lake build`. The first build takes several minutes. The binary is `.lake/build/bin/leanpi`.
6. **Put it on your PATH.**
   ```sh
   mkdir -p ~/.local/bin
   ln -sf "$PWD/.lake/build/bin/leanpi" ~/.local/bin/leanpi
   ```
   If `echo $PATH` does not include `$HOME/.local/bin`, add `export PATH="$HOME/.local/bin:$PATH"` to `~/.zshrc` and open a new terminal. Run `command -v leanpi` to check.
7. **Sign in.** If Pi is already signed in to OpenAI Codex (ChatGPT), skip this step: LeanPi uses the same login. Otherwise run `leanpi --login openai-codex`, and the user completes the sign-in in the browser.
8. **Smoke test.** `leanpi -p --no-session "Reply with the single word OK"` must print `OK`. This sends one short request on the user's account and saves no session.

Then type `leanpi` in any directory to start the TUI. macOS file names ignore case, so `LeanPi` works too. Type `/help` for the commands. `/model`, `/new`, `/resume`, `/tree`, `/settings` and `/login` work as in Pi.

## Update and uninstall

- Update: `cd ~/LeanPi && git pull && lake build`. The link in `~/.local/bin` then runs the new build.
- Try an unmerged branch: `git switch <branch> && lake build`. Switch back to `main` and rebuild to return.
- Uninstall: `rm ~/.local/bin/leanpi`, then delete the checkout if you like.

## What LeanPi shares with Pi

LeanPi uses Pi's agent directory, `~/.pi/agent`, or `PI_CODING_AGENT_DIR` when that is set. Sessions from either tool show up in the other's `/resume`. Settings changed in one apply to the other, and `leanpi install` and `leanpi remove` manage the same packages as `pi install` and `pi remove`. Packages that contain TypeScript extensions only work after they are ported to Lean; `leanpi list` shows which ones.

To try LeanPi without touching Pi's data, give it its own directory and sign in there:

```sh
PI_CODING_AGENT_DIR=~/.leanpi-sandbox leanpi --login openai-codex
PI_CODING_AGENT_DIR=~/.leanpi-sandbox leanpi
```

## Development

`LEANPI_LIVE=0 tests/run.sh` runs the offline test suite. `python3 -I tests/rpc.py --oracle` compares LeanPi with an installed Pi.
