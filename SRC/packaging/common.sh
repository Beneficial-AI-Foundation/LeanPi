# Shared by the release scripts. ROOT and WORK point into a disposable source archive and work directory.

release_build_and_check() {
  (
    cd "$ROOT/SRC/LEAN"
    # The authentication proof has its own build so its peak memory cannot overlap
    # with the other model checks.
    (
      lake build +SPEC.LeanPiSpec.Definitions.Models.AuthLockAll &&
        lake build LeanPiSpec &&
        lake build
    ) > "$WORK/build.log" 2>&1 || { cat "$WORK/build.log"; return 1; }
    cat "$WORK/build.log"
    if grep -Fq "declaration uses 'sorry'" "$WORK/build.log"; then
      printf '%s\n' 'A release declaration uses sorry.' >&2
      return 1
    fi
    python3 ../packaging/check_axioms.py ../../specs.csv LeanPiProofs PROOF.LeanPiProofs
  )
  # The suite uses local fixtures and never sends requests to a real provider.
  LEANPI_LIVE=0 sh "$ROOT/tests/run.sh"
}

release_stage_notices() {
  local_stage=$1
  local_toolchain=$2
  mkdir -p "$local_stage/licenses"
  cp "$ROOT/LICENSE" "$local_stage/LICENSE"
  cp "$local_toolchain/LICENSE" "$local_stage/licenses/Lean-LICENSE"
  cp "$local_toolchain/LICENSES" "$local_stage/licenses/Lean-LICENSES"
  cp "$ROOT/SRC/LEAN/CODE/LeanPi/Compat/LICENSE-Lean" "$local_stage/licenses/Lean-UTF8"
  cp "$ROOT/SRC/packaging/licenses/Powerline.txt" "$local_stage/licenses/Powerline.txt"
}
