#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
lake build leanpi leanpi-tests leanpi-tui-tests
.lake/build/bin/leanpi-tui-tests
python3 -I tests/mock.py
python3 -I tests/tui.py
