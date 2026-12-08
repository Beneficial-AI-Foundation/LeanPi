#!/bin/sh
# Update LeanPi: fast-forward this checkout's branch and rebuild. `leanpi --update` runs this.
set -eu
cd "$(dirname "$0")/.."
# A GIT_DIR or GIT_WORK_TREE from the caller would point git at another repository.
unset $(git rev-parse --local-env-vars)
before=$(git rev-parse --short HEAD)
git pull --ff-only
(cd SRC/LEAN && lake build)
after=$(git rev-parse --short HEAD)
if [ "$before" = "$after" ]; then
  echo "LeanPi is up to date: $(git rev-parse --abbrev-ref HEAD) $after"
else
  echo "LeanPi updated: $(git rev-parse --abbrev-ref HEAD) $before -> $after"
fi
