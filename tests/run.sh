#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
lake build leanpi leanpi-tests leanpi-tui-tests leanpi-agent-tests
.lake/build/bin/leanpi-tui-tests
.lake/build/bin/leanpi-agent-tests
python3 -I tests/mock.py
python3 -I tests/tui.py
python3 -I tests/mock.py --interactive
