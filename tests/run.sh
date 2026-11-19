#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
lake build leanpi leanpi-tests
python3 -I tests/mock.py
