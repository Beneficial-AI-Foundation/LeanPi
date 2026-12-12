#!/bin/sh
# Build the Linux release from a fresh source archive and pinned inputs.
set -eu

[ "$#" -eq 3 ] || { printf 'Usage: %s LEAN_PREFIX DEPS OUT_ARCHIVE\n' "$0" >&2; exit 2; }
fail() { printf 'build-release.sh: %s\n' "$*" >&2; exit 1; }

ROOT=$(cd "$(dirname "$0")/../../.." && pwd -P)
toolchain=$(cd "$1" && pwd -P)
DEPS=$(cd "$2" && pwd -P)
out_dir=$(cd "$(dirname "$3")" && pwd -P)
OUT="$out_dir/$(basename "$3")"
: "${SOURCE_DATE_EPOCH:?use the release commit time}"
[ "$(uname -s)" = Linux ] || fail "requires Linux"
arch=$(uname -m)
case "$arch" in
  x86_64 | aarch64) ;;
  *) fail "unsupported architecture $arch" ;;
esac
[ "$(basename "$OUT")" = "LeanPi-linux-$arch.tar.gz" ] || fail "the archive name must match $arch"
"$toolchain/bin/lean" --version | grep -q "version 4\.35\.0, $arch-" ||
  fail "requires Lean 4.35.0 for $arch"
[ "$(cat "$ROOT/SRC/LEAN/lean-toolchain")" = leanprover/lean4:v4.35.0 ] || fail "toolchain pin changed"

umask 022
# Use Debian clang for the C shims and cvc5. Lake uses Lean's own compiler for Lean objects.
export PATH="/usr/bin:/bin:$toolchain/bin"
export TZ=UTC LC_ALL=C.UTF-8 LANG=C.UTF-8 PYTHONDONTWRITEBYTECODE=1
export LAKE_NO_CACHE=true LAKE_ARTIFACT_CACHE=false
export LEAN_NUM_THREADS=1
unset CFLAGS CPPFLAGS LDFLAGS CC CXX LEAN_PATH LEAN_SRC_PATH
unset LEANPI_RELEASE_YAML LEANPI_RELEASE_SDK
export LEANPI_RELEASE_ROOT="$ROOT" LEANPI_RELEASE_TOOLCHAIN="$toolchain"

WORK=$(mktemp -d)
temporary=
trap 'rm -rf "$WORK"; if [ -n "$temporary" ]; then rm -f "$temporary"; fi' EXIT
python3 "$ROOT/SRC/packaging/prepare_deps.py" "$ROOT/SRC/LEAN" "$DEPS" "$WORK" "linux-$arch"
. "$ROOT/SRC/packaging/common.sh"
release_build_and_check

STAGE="$WORK/dist/LeanPi"
mkdir -p "$STAGE/bin"
cp "$ROOT/SRC/LEAN/.lake/build/bin/leanpi" "$STAGE/bin/"
release_stage_notices "$STAGE" "$toolchain"
strip "$STAGE/bin/leanpi"

(cd "$WORK/dist" && tar --sort=name --mtime="@$SOURCE_DATE_EPOCH" --owner=0 --group=0 --numeric-owner \
  --mode=a+rX,u+w,go-w --pax-option=exthdr.name=%d/PaxHeaders/%f,delete=atime,delete=ctime \
  -cf "$WORK/LeanPi.tar" LeanPi)
temporary=$(mktemp "$out_dir/.leanpi-release.XXXXXXXX")
gzip -n -9 < "$WORK/LeanPi.tar" > "$temporary"
chmod 644 "$temporary"
mv -f "$temporary" "$OUT"
sha256sum "$OUT"
