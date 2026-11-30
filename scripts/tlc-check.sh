#!/bin/sh
# Cross-check the settings.json and trust.json lock runs with TLC.
#
# tla/ConfigLock.tla is LeanPiSpec/ConfigLock.lean written again by hand for TLC. This script
# runs TLC once for every `#model_check` run of the Veil files below, with the same run
# constants, and compares the result that Lean pins for that run:
#   - a run with no violation: TLC finds no error and the same number of distinct states;
#   - a run with a violation: TLC reports one of the violated properties, and a TLC run with
#     only that property for each property Veil names finds a violation too.
#
# It is not part of scripts/fv-check.sh: it needs Java and TLC (D36), which the build does not.
# Usage:
#   JAVA=/path/to/java TLA2TOOLS=/path/to/tla2tools.jar sh scripts/tlc-check.sh
# Without Java or TLC it says so and exits with status 2.
set -eu

cd "$(dirname "$0")/.."

# The files the TLA+ model follows, by checksum (`cksum FILE`). After an edit to one of them,
# re-read tla/ConfigLock.tla against it, then update its line.
PINNED='
LeanPi/Lock.lean 1791443561 8079
LeanPiSpec/ConfigLock.lean 3895953159 26122
LeanPiSpec/ConfigLockTen.lean 1925708564 12160
tla/ConfigLock.tla 3235186554 13224
'

# The Veil files whose runs are paired.
VEIL_FILES='LeanPiSpec/ConfigLock.lean LeanPiSpec/ConfigLockTen.lean'

JAVA=${JAVA:-java}
TLA2TOOLS=${TLA2TOOLS:-tla2tools.jar}

failed=0
fail() {
  printf 'FAIL: %s\n' "$1"
  failed=$((failed + 1))
}

# 1. The followed files have not changed.
while read -r pn_file pn_sum pn_size; do
  if [ -z "$pn_file" ]; then
    continue
  fi
  if [ ! -f "$pn_file" ]; then
    fail "$pn_file is pinned but does not exist"
    continue
  fi
  pn_now=$(cksum < "$pn_file")
  if [ "$pn_now" != "$pn_sum $pn_size" ]; then
    fail "$pn_file changed (cksum now $pn_now); re-read tla/ConfigLock.tla against it, then update PINNED"
  fi
done <<PINS
$PINNED
PINS

if ! command -v "$JAVA" > /dev/null 2>&1 || [ ! -f "$TLA2TOOLS" ]; then
  printf 'tlc-check: no Java (%s) or no TLC (%s); set JAVA and TLA2TOOLS\n' "$JAVA" "$TLA2TOOLS"
  exit 2
fi

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp tla/ConfigLock.tla "$work/"

# 2. Read each run: its pinned message and its constants, one line per run:
#    file line verdict detail trustFile startExists piLockFirst MaxPause attempts ignoreHeldLock
#    checkData checkLock canary
# where verdict is `ok` (detail: the state count) or `fail` (detail: the properties, comma
# separated, no spaces).
runs=$(
  for vf in $VEIL_FILES; do
    awk -v file="$vf" '
      /^\/-- info: ✅ No violation \(explored [0-9]+ states\) -\/$/ {
        msg = $0; sub(/.*explored /, "", msg); sub(/ states.*/, "", msg)
        verdict = "ok"; detail = msg; start = NR; body = ""; next
      }
      /^\/-- error: ❌ Violation: safety_failure \(violates: .*\) -\/$/ {
        msg = $0; sub(/.*violates: /, "", msg); sub(/\) -\/$/, "", msg); gsub(/ /, "", msg)
        verdict = "fail"; detail = msg; start = NR; body = ""; next
      }
      verdict != "" {
        body = body " " $0
        if ($0 ~ /canary := [0-9]+ \}/) {
          n = split("trustFile startExists piLockFirst MaxPause attempts checkData checkLock canary", keys, " ")
          line = file " " start " " verdict " " detail
          for (i = 1; i <= n; i++) {
            v = body; sub(".*" keys[i] " := ", "", v); sub(/[ ,}].*/, "", v)
            if (i == 6) {
              ih = (body ~ /ignoreHeldLock := true/) ? "true" : ((body ~ /LockVariant\.real/) ? "false" : "?")
              line = line " " ih
            }
            line = line " " v
          }
          print line
          verdict = ""
        }
      }
    ' "$vf"
  done
)

if [ -z "$runs" ]; then
  fail "no #model_check runs found in $VEIL_FILES"
fi

tlc_bool() {
  case $1 in
    true) printf 'TRUE' ;;
    false) printf 'FALSE' ;;
    *) printf '%s' "$1" ;;
  esac
}

# The properties of ConfigLock.lean, and its deadlock policy (`termination [quiet]`).
ALL_INVARIANTS='data_kept distrust_kept lean_commit_owned lean_release_own canary_both_commit canary_takeover canary_pi_overwrites probe_changes_stat probe_changes_record quiet_at_deadlock'

# run_tlc NAME INVARIANTS CONSTANTS... : run TLC and print its output.
run_tlc() {
  rt_name=$1 rt_invs=$2
  shift 2
  {
    printf 'SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\nCONSTANTS\n'
    printf '  TrustFile = %s\n  StartExists = %s\n  PiLockFirst = %s\n' \
      "$(tlc_bool "$1")" "$(tlc_bool "$2")" "$(tlc_bool "$3")"
    printf '  MaxPause = %s\n  Attempts = %s\n  IgnoreHeldLock = %s\n' "$4" "$5" "$(tlc_bool "$6")"
    printf '  CheckData = %s\n  CheckLock = %s\n  Canary = %s\n' \
      "$(tlc_bool "$7")" "$(tlc_bool "$8")" "$9"
    printf 'INVARIANTS %s\n' "$rt_invs"
  } > "$work/$rt_name.cfg"
  (cd "$work" && "$JAVA" -XX:+UseParallelGC -cp "$TLA2TOOLS" tlc2.TLC -workers 1 \
    -metadir "$work/meta-$rt_name" -config "$rt_name.cfg" ConfigLock.tla 2>&1) || true
}

# 3. Run and compare.
count=0
while read -r r_file r_line r_verdict r_detail r_tf r_se r_plf r_mp r_att r_ih r_cd r_cl r_can; do
  if [ -z "$r_file" ]; then
    continue
  fi
  count=$((count + 1))
  name="run$count"
  where="$r_file:$r_line"
  case "$r_ih" in
    true|false) ;;
    *) fail "$where: cannot read the run's lock variant"; continue ;;
  esac
  out=$(run_tlc "$name" "$ALL_INVARIANTS" "$r_tf" "$r_se" "$r_plf" "$r_mp" "$r_att" "$r_ih" "$r_cd" "$r_cl" "$r_can")
  states=$(printf '%s\n' "$out" | sed -n 's/.* \([0-9][0-9]*\) distinct states found.*/\1/p' | tail -n 1)
  violated=$(printf '%s\n' "$out" | sed -n 's/^Error: Invariant \([a-z_]*\) is violated\.$/\1/p' | head -n 1)
  if printf '%s\n' "$out" | grep -q 'Model checking completed. No error has been found.'; then
    tlc_verdict=ok
  elif [ -n "$violated" ]; then
    tlc_verdict=fail
  else
    fail "$where: TLC gave no verdict"
    printf '%s\n' "$out" | tail -n 20
    continue
  fi
  case "$r_verdict:$tlc_verdict" in
    ok:ok)
      if [ "$states" = "$r_detail" ]; then
        printf 'ok   %s: no violation, %s distinct states in both\n' "$where" "$states"
      else
        fail "$where: Veil explored $r_detail states, TLC found $states distinct states"
      fi ;;
    fail:fail)
      case ",$r_detail," in
        *",$violated,"*) ;;
        *) fail "$where: TLC reports $violated, Veil reports $r_detail" ;;
      esac
      for prop in $(printf '%s' "$r_detail" | tr ',' ' '); do
        one=$(run_tlc "$name-$prop" "$prop" "$r_tf" "$r_se" "$r_plf" "$r_mp" "$r_att" "$r_ih" "$r_cd" "$r_cl" "$r_can")
        if ! printf '%s\n' "$one" | grep -q "^Error: Invariant $prop is violated\.$"; then
          fail "$where: TLC finds no violation of $prop alone"
        fi
      done
      printf 'ok   %s: violates %s in both\n' "$where" "$r_detail" ;;
    ok:fail) fail "$where: Veil finds no violation, TLC reports $violated" ;;
    fail:ok) fail "$where: Veil reports $r_detail, TLC finds no violation" ;;
  esac
done <<RUNS
$runs
RUNS

printf 'tlc-check: %s runs compared, %s failed\n' "$count" "$failed"
if [ "$failed" -gt 0 ]; then
  exit 1
fi
