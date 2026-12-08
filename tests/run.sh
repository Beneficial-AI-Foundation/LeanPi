#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
(cd SRC/LEAN && lake build leanpi LeanPiVerification leanpi-tests leanpi-tui-tests leanpi-agent-tests leanpi-oauth-tests leanpi-resource-tests)
sh scripts/fv-check.sh
SRC/LEAN/.lake/build/bin/leanpi-tui-tests
(cd SRC/LEAN && .lake/build/bin/leanpi-agent-tests)
SRC/LEAN/.lake/build/bin/leanpi-oauth-tests
SRC/LEAN/.lake/build/bin/leanpi-resource-tests
python3 -I tests/datasafety.py
python3 -I tests/mock.py
python3 -I tests/oauth.py
python3 -I tests/tui.py
python3 -I tests/mock.py --interactive
python3 -I tests/rpc.py
python3 -I tests/packages.py
python3 -I tests/extensions.py
python3 -I tests/powerline.py
