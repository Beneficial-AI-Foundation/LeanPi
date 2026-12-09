#!/bin/sh
# Update LeanPi: fast-forward this checkout's branch and rebuild. `leanpi --update` runs this.
set -eu
cd "$(dirname "$0")/.."
# A GIT_DIR or GIT_WORK_TREE from the caller would point git at another repository.
unset $(git rev-parse --local-env-vars)
before=$(git rev-parse --short HEAD)
git pull --ff-only
(cd SRC/LEAN && lake build)
# Keep an installed symlink to the former build path working after migration.
legacy=.lake/build/bin/leanpi
if [ -f "$legacy" ]; then
  bridge=$(mktemp -d .lake/build/bin/.leanpi-update.XXXXXXXX)
  trap 'rm -rf "$bridge"' EXIT
  ln -s ../../../SRC/LEAN/.lake/build/bin/leanpi "$bridge/leanpi"
  # A build of the pre-migration revision must recreate its own executable.
  rm -f "$legacy.trace" "$legacy.hash"
  mv -f "$bridge/leanpi" "$legacy"
fi
after=$(git rev-parse --short HEAD)
if [ "$before" = "$after" ]; then
  echo "LeanPi is up to date: $(git rev-parse --abbrev-ref HEAD) $after"
else
  echo "LeanPi updated: $(git rev-parse --abbrev-ref HEAD) $before -> $after"
fi
