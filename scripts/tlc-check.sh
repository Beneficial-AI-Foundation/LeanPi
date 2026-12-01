#!/bin/sh
# Cross-check the settings.json and trust.json lock runs with TLC.
#
# tla/ConfigLock.tla is LeanPiSpec/ConfigLock.lean written again by hand for TLC. This script
# runs TLC once for every `#model_check` run of the Veil files below, with the same run
# constants, and compares the result that Lean pins for that run:
#   - a run with no violation: TLC finds no error and the same number of distinct states;
#   - a run with a violation: the first property TLC reports is one that Veil names, and a TLC
#     run with only that property, for each property Veil names, finds a violation too.
# The check of violated properties goes one way: a property that TLC alone would violate, in a
# state Veil does not reach because it stops at its first violating state, is not detected.
# `lake build LeanPiSpec` checks each pinned message against Veil (`#guard_msgs`); this script
# checks the same messages against TLC. Every `#model_check` must give exactly one run.
#
# It is not part of scripts/fv-check.sh: it needs Java and TLC (D36), which the build does not.
# Usage:
#   JAVA=/path/to/java TLA2TOOLS=/path/to/tla2tools.jar sh scripts/tlc-check.sh
# Relative paths are read from the directory the script is run in. Without Java or TLC it says
# so and exits with status 2.
set -eu

JAVA=${JAVA:-java}
TLA2TOOLS=${TLA2TOOLS:-tla2tools.jar}
# Resolve both before changing directory: TLC runs from a scratch directory.
case $JAVA in
  /*) ;;
  */*) JAVA="$(pwd)/$JAVA" ;;
esac
case $TLA2TOOLS in
  /*) ;;
  *) TLA2TOOLS="$(pwd)/$TLA2TOOLS" ;;
esac

cd "$(dirname "$0")/.."

# The files the TLA+ model follows, by checksum (`cksum FILE`): the kernel, the Veil files and
# `LockModel.lean`, which gives the Veil runs `configStep`. After an edit to one of them, re-read
# tla/ConfigLock.tla against it, then update its line.
PINNED='
LeanPi/Lock.lean 1791443561 8079
LeanPiSpec/ConfigLock.lean 3895953159 26122
LeanPiSpec/ConfigLockTen.lean 2018066962 12242
LeanPiSpec/LockModel.lean 626880557 896
tla/ConfigLock.tla 3235186554 13224
'

# The Veil files whose runs are paired.
VEIL_FILES='LeanPiSpec/ConfigLock.lean LeanPiSpec/ConfigLockTen.lean'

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

# 2. Read each run: its pinned message and its constants, one line per `#model_check`:
#    file line verdict detail trustFile startExists piLockFirst MaxPause attempts ignoreHeldLock
#    checkData checkLock canary
# where line is the message's, verdict is `ok` (detail: the state count) or `fail` (detail: the
# properties, comma separated, no spaces). Only live Lean text counts: a pinned message must sit
# on the line before a live `#guard_msgs ... in`, which must sit on the line before a live
# `#model_check`. A command the parser cannot read gives a line `ERR file line reason` instead,
# and a pinned message with no command `ERRMSG file line reason`. Every occurrence of
# `#model_check` in a Veil file, live or commented out, must give one run or one ERR line.
runs=$(
  for vf in $VEIL_FILES; do
    awk -v file="$vf" '
      function finish(   n, i, v, line, ih, keys) {
        n = split("trustFile startExists piLockFirst MaxPause attempts checkData checkLock canary", keys, " ")
        line = file " " start " " verdict " " detail
        for (i = 1; i <= n; i++) {
          if (body !~ (keys[i] " := [A-Za-z0-9]+")) {
            print "ERR " file " " cmd " the run does not set " keys[i]; inrun = 0; verdict = ""; return
          }
          v = body; sub(".*" keys[i] " := ", "", v); sub(/[^A-Za-z0-9].*/, "", v)
          if (i == 6) {
            ih = (body ~ /ignoreHeldLock := true/) ? "true" : ((body ~ /LockVariant\.real/) ? "false" : "?")
            line = line " " ih
          }
          line = line " " v
        }
        print line
        inrun = 0; verdict = ""
      }
      # Lean comments: a line that starts inside a block comment is dead, and so is a line
      # comment. `depth` is the block-comment nesting at the start of the next line.
      {
        live = (depth == 0)
        rest = $0
        while (rest != "") {
          if (depth == 0 && substr(rest, 1, 2) == "--") break
          if (substr(rest, 1, 2) == "/-") { depth++; rest = substr(rest, 3); continue }
          if (depth > 0 && substr(rest, 1, 2) == "-/") { depth--; rest = substr(rest, 3); continue }
          rest = substr(rest, 2)
        }
      }
      !live { if (inrun) finish(); next }
      inrun && (/^[[:space:]]*$/ || /^--/ || /^\/-/ || /^#/) { finish() }
      inrun { body = body " " $0; next }
      want == "guard" {
        want = ""
        if ($0 ~ /^#guard_msgs( .*)? in$/) { want = "check"; next }
        print "ERRMSG " file " " start " the pinned message is not on a live #guard_msgs ... in"
        verdict = ""
      }
      want == "check" {
        want = ""
        if ($0 !~ /^#model_check([[:space:]]|$)/) {
          print "ERRMSG " file " " start " the #guard_msgs does not wrap a live #model_check"
          verdict = ""
        }
      }
      /^\/-- info: ✅ No violation \(explored [0-9]+ states\) -\/$/ {
        if (verdict != "") print "ERRMSG " file " " start " the pinned message has no #model_check"
        msg = $0; sub(/.*explored /, "", msg); sub(/ states.*/, "", msg)
        verdict = "ok"; detail = msg; start = NR; want = "guard"; next
      }
      /^\/-- error: ❌ Violation: safety_failure \(violates: .*\) -\/$/ {
        if (verdict != "") print "ERRMSG " file " " start " the pinned message has no #model_check"
        msg = $0; sub(/.*violates: /, "", msg); sub(/\) -\/$/, "", msg); gsub(/ /, "", msg)
        verdict = "fail"; detail = msg; start = NR; want = "guard"; next
      }
      /#model_check/ {
        cmd = NR
        if (verdict == "") { print "ERR " file " " NR " the #model_check has no pinned message"; next }
        inrun = 1; body = $0; next
      }
      END {
        if (inrun) finish()
        if (verdict != "") print "ERRMSG " file " " start " the pinned message has no #model_check"
      }
    ' "$vf"
  done
)

# Exactly one run, or one error, per `#model_check`, so a run commented out fails here.
for vf in $VEIL_FILES; do
  vf_commands=$(grep -c '#model_check' "$vf" || true)
  vf_runs=$(printf '%s\n' "$runs" | awk -v f="$vf" '$1 == f || ($1 == "ERR" && $2 == f)' | wc -l | tr -d ' ')
  if [ "$vf_commands" != "$vf_runs" ]; then
    fail "$vf has $vf_commands #model_check commands but $vf_runs parsed runs"
  fi
done
errs=$(printf '%s\n' "$runs" | grep -E '^ERR(MSG)? ' || true)
if [ -n "$errs" ]; then
  while read -r _ e_file e_line e_reason; do
    fail "$e_file:$e_line: $e_reason"
  done <<ERRS
$errs
ERRS
  runs=$(printf '%s\n' "$runs" | grep -vE '^ERR(MSG)? ' || true)
fi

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
