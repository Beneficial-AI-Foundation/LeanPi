#!/bin/bash
# Build the macOS arm64 release from a fresh source archive and pinned inputs.
set -euo pipefail

[ "$#" -eq 2 ] || { printf 'Usage: %s DEPS OUT_DIR\n' "$0" >&2; exit 2; }
fail() { printf 'release.sh: %s\n' "$*" >&2; exit 1; }

ROOT=$(cd "$(dirname "$0")/../../.." && pwd -P)
DEPS=$(cd "$1" && pwd -P)
mkdir -p "$2"
OUT=$(cd "$2" && pwd -P)
: "${LEAN_TOOLCHAIN:?point LEAN_TOOLCHAIN at the installed Lean toolchain}"
: "${SOURCE_DATE_EPOCH:?use the release commit time}"
TOOLCHAIN=$(cd "$LEAN_TOOLCHAIN" && pwd -P)

[ "$(uname -s)/$(uname -m)" = Darwin/arm64 ] || fail "requires macOS on Apple silicon"
"$TOOLCHAIN/bin/lean" --version | grep -q 'version 4\.35\.0,' || fail "requires Lean 4.35.0"
[ "$(cat "$ROOT/SRC/LEAN/lean-toolchain")" = leanprover/lean4:v4.35.0 ] || fail "toolchain pin changed"

umask 022
export TZ=UTC LC_ALL=C LANG=C PYTHONDONTWRITEBYTECODE=1
export PATH="/usr/bin:/bin:/usr/sbin:/sbin:$TOOLCHAIN/bin"
export MACOSX_DEPLOYMENT_TARGET=14.0 ZERO_AR_DATE=1
export LAKE_NO_CACHE=true LAKE_ARTIFACT_CACHE=false
export LEAN_NUM_THREADS=1
unset CFLAGS CPPFLAGS LDFLAGS CC CXX LEAN_PATH LEAN_SRC_PATH
export LEANPI_RELEASE_ROOT="$ROOT" LEANPI_RELEASE_TOOLCHAIN="$TOOLCHAIN"
sdk_version=$(xcrun --sdk macosx --show-sdk-version)
sdk_major=${sdk_version%%.*}
case "$sdk_major" in
  ''|*[!0-9]*) fail "cannot read the active macOS SDK version: $sdk_version" ;;
esac
[ "$sdk_major" -ge 14 ] || fail "requires a macOS SDK from 14 through 26"
if [ "$sdk_major" -le 26 ]; then
  LEANPI_RELEASE_SDK=$(xcrun --sdk macosx --show-sdk-path)
else
  # The linker bundled with Lean 4.35.0 cannot read the macOS 27 SDK stubs.
  LEANPI_RELEASE_SDK=/Library/Developer/CommandLineTools/SDKs/MacOSX26.sdk
fi
[ -d "$LEANPI_RELEASE_SDK/usr/lib" ] || fail "requires an available macOS SDK from 14 through 26"
export LEANPI_RELEASE_SDK
export SDKROOT="$LEANPI_RELEASE_SDK"

WORK=$(mktemp -d)
WORK=$(cd "$WORK" && pwd -P)
trap 'rm -rf "$WORK"' EXIT

python3 "$ROOT/SRC/packaging/prepare_deps.py" "$ROOT/SRC/LEAN" "$DEPS" "$WORK" macos-arm64
export LEANPI_RELEASE_YAML="$WORK/yaml"
# The offline package fixture uses npm from the pinned test input.
export PATH="$WORK/node/bin:/usr/bin:/bin:/usr/sbin:/sbin:$TOOLCHAIN/bin"
(
  cd "$WORK/libyaml-src"
  CC=clang CFLAGS="-O2 -g0 -ffile-prefix-map=$WORK=/build" \
    ./configure --prefix="$LEANPI_RELEASE_YAML" --enable-static --disable-shared &&
    make -j1 install
) > "$WORK/yaml.log" 2>&1 || { cat "$WORK/yaml.log"; exit 1; }

. "$ROOT/SRC/packaging/common.sh"
release_build_and_check

STAGE="$WORK/dist/LeanPi"
mkdir -p "$STAGE/bin"
cp "$ROOT/SRC/LEAN/.lake/build/bin/leanpi" "$STAGE/bin/"
release_stage_notices "$STAGE" "$TOOLCHAIN"
cp "$WORK/libyaml-src/License" "$STAGE/licenses/libyaml"
BINARY="$STAGE/bin/leanpi"
strip -S "$BINARY"
lipo -verify_arch arm64 "$BINARY"
otool -l "$BINARY" | awk '$1 == "minos" && $2 == "14.0" { ok = 1 } END { exit !ok }' ||
  fail "binary must target macOS 14.0"
codesign --force --sign - --timestamp=none --identifier leanpi "$BINARY"
codesign --verify --strict "$BINARY"

OUTPUT="$OUT/LeanPi-macos-arm64.zip"
python3 "$ROOT/SRC/packaging/pack_zip.py" "$STAGE" "$OUTPUT"
shasum -a 256 "$OUTPUT"
