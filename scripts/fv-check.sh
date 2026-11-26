#!/bin/sh
# Source checks for the verified parts of LeanPi.
#
#   sh scripts/fv-check.sh              run every check
#
# Every check prints "fv-check: <name>: ok", or one "FAIL" line per problem
# that names the file and line. All checks run; the script exits 1 if any
# check failed. Plain POSIX sh, grep, sed, find, sort, tr and wc, so it runs
# on Linux and macOS.
#
# File lists and allow-lists are space or newline separated and expanded
# unquoted on purpose; globbing is off (set -f).
# shellcheck disable=SC2086
set -eu
set -f
cd "$(dirname "$0")/.."

# ---------------------------------------------------------------------------
# Allow-lists. Each rule is one line; to change a rule, edit or add a line.
# ---------------------------------------------------------------------------

# Words that may not appear (whole word) in LeanPi.lean, Main.lean or LeanPi/.
FORBIDDEN_WORDS='sorry admit axiom unsafe native_decide implemented_by csimp'

# The only files that may use the `extern` attribute (any form: `@[extern ...]`,
# `@[inline, extern ...]`, `attribute [extern ...]`); matched as a whole word.
EXTERN_FILES='
LeanPi/Curl.lean
LeanPi/Rpc.lean
LeanPi/Resources.lean
LeanPi/Terminal.lean
LeanPi/Frontmatter.lean
LeanPi/FileIO.lean
LeanPi/Tui/Input.lean
LeanPi/Tools/Edit.lean
LeanPi/Tui/Renderer.lean
LeanPi/Tools/Bash.lean
'

# Witness structures with a private constructor `mk`. `<Name>.mk` must be
# written exactly once in LeanPi/ and Main.lean. This backs up the constructor
# audit over elaborated terms that runs when LeanPi.lean is built.
WITNESSES='
AuditCanary
Permit
ProjectAccess
CheckedSplice
'

# Files that may write a witness constructor without counting (the audit
# itself and the build-time tests that try to forge one).
WITNESS_EXEMPT_FILES='
LeanPi.lean
LeanPi/Verified.lean
'

# Call-site limits, one row per identifier: "identifier: allowed files".
# The identifier may appear (whole word) only in the allowed files under
# LeanPi/ and Main.lean. Files under tests/ are not scanned.
CALL_SITE_LIMITS='
executeBash: LeanPi/Tools/Bash.lean LeanPi/Rpc.lean
authorizeCall: LeanPi/Guard.lean LeanPi/Agent.lean
projectInputs: LeanPi/Settings.lean
'

# Number of lines per file that contain the string literal ".pi" or
# ".agents" (project and user configuration directories): "file count".
PROJECT_DIR_LITERALS='
LeanPi/Auth.lean 1
LeanPi/Packages.lean 4
LeanPi/Prompt.lean 1
LeanPi/Settings.lean 4
LeanPi/Powerline.lean 1
LeanPi/Resources.lean 4
'
PROJECT_DIR_PATTERN='"\.pi"|"\.agents"'

# ---------------------------------------------------------------------------
# Files to scan.
# ---------------------------------------------------------------------------

# Every module under LeanPi/.
tree_files=$(find LeanPi -type f -name '*.lean' | LC_ALL=C sort)
# LeanPi/ and Main.lean.
source_files="$tree_files Main.lean"
# LeanPi/, Main.lean and the root module LeanPi.lean (when it exists).
all_files=$source_files
if [ -f LeanPi.lean ]; then
  all_files="LeanPi.lean $all_files"
fi

# ---------------------------------------------------------------------------
# Helpers. POSIX sh has no `local`, so helper variables use their own names.
# ---------------------------------------------------------------------------

failed_checks=0
check_name=
check_ok=1

begin_check() {
  check_name=$1
  check_ok=1
}

fail() {
  printf 'fv-check: %s: FAIL: %s\n' "$check_name" "$1" >&2
  check_ok=0
}

end_check() {
  if [ "$check_ok" -eq 1 ]; then
    printf 'fv-check: %s: ok\n' "$check_name"
  else
    failed_checks=$((failed_checks + 1))
  fi
}

# grep where "no match" is not an error (exit 1 becomes 0; real errors stay).
search() {
  grep "$@" || [ $? -eq 1 ]
}

# in_list ITEM WORD... : succeed if ITEM is one of the WORDs.
in_list() {
  il_item=$1
  shift
  for il_word in "$@"; do
    if [ "$il_word" = "$il_item" ]; then
      return 0
    fi
  done
  return 1
}

# count_lines TEXT : number of lines in TEXT (0 when empty).
count_lines() {
  if [ -z "$1" ]; then
    printf '0\n'
  else
    printf '%s\n' "$1" | wc -l | tr -d ' '
  fi
}

# show_hit HIT : print a `grep -nH` hit as an indented "file:line: code" line.
show_hit() {
  sh_file=${1%%:*}
  sh_rest=${1#*:}
  sh_line=${sh_rest%%:*}
  sh_code=${sh_rest#*:}
  sh_code=${sh_code#"${sh_code%%[! 	]*}"}
  printf '    %s:%s: %s\n' "$sh_file" "$sh_line" "$sh_code" >&2
}

# fail_hits ALLOWED MESSAGE HITS : one failure per `grep -nH` hit whose file
# is not in the space-separated list ALLOWED.
fail_hits() {
  fh_allowed=$1
  fh_message=$2
  if [ -z "$3" ]; then
    return 0
  fi
  while IFS= read -r fh_hit; do
    fh_file=${fh_hit%%:*}
    fh_rest=${fh_hit#*:}
    if ! in_list "$fh_file" $fh_allowed; then
      fail "$fh_file:${fh_rest%%:*}: $fh_message"
      show_hit "$fh_hit"
    fi
  done <<EOF
$3
EOF
}

# ---------------------------------------------------------------------------
# Checks.
# ---------------------------------------------------------------------------

# 1. The root module LeanPi.lean audits constructor use while it elaborates,
#    so building it is itself a check.
check_build() {
  begin_check build
  if ! lake build LeanPi; then
    fail 'lake build LeanPi failed (see the output above)'
  fi
  end_check
}

# 2. No proof holes, new axioms or unchecked code.
check_forbidden_words() {
  begin_check forbidden-words
  for fw_word in $FORBIDDEN_WORDS; do
    fw_hits=$(search -nwH -F -e "$fw_word" $all_files)
    fail_hits '' "forbidden word '$fw_word'" "$fw_hits"
  done
  end_check
}

# 3. Foreign functions only in the files that already bind C code.
check_extern() {
  begin_check extern
  ex_hits=$(search -nwH -F -e 'extern' $all_files)
  fail_hits "$EXTERN_FILES" \
    'extern is allowed only in the files listed in EXTERN_FILES (scripts/fv-check.sh)' \
    "$ex_hits"
  end_check
}

# 4. Each witness constructor is written exactly once.
check_witnesses() {
  begin_check witnesses
  wi_files=
  for wi_file in $source_files; do
    if ! in_list "$wi_file" $WITNESS_EXEMPT_FILES; then
      wi_files="$wi_files $wi_file"
    fi
  done
  for wi_name in $WITNESSES; do
    wi_hits=$(search -nowH -F -e "$wi_name.mk" $wi_files)
    wi_count=$(count_lines "$wi_hits")
    if [ "$wi_count" -eq 0 ]; then
      fail "$wi_name.mk is never written; it must be written exactly once"
    elif [ "$wi_count" -gt 1 ]; then
      while IFS= read -r wi_hit; do
        wi_rest=${wi_hit#*:}
        fail "${wi_hit%%:*}:${wi_rest%%:*}: $wi_name.mk is written $wi_count times; it must be written exactly once"
      done <<EOF
$wi_hits
EOF
    fi
  done
  end_check
}

# 5. Identifiers that may be used only in some files.
check_call_sites() {
  begin_check call-sites
  while IFS= read -r cs_row; do
    if [ -z "$cs_row" ]; then
      continue
    fi
    cs_name=${cs_row%%:*}
    cs_allowed=${cs_row#*:}
    cs_hits=$(search -nwH -F -e "$cs_name" $source_files)
    fail_hits "$cs_allowed" \
      "'$cs_name' may be used only in:$cs_allowed (CALL_SITE_LIMITS in scripts/fv-check.sh)" \
      "$cs_hits"
  done <<EOF
$CALL_SITE_LIMITS
EOF
  end_check
}

# expected_literals FILE : the count listed for FILE in PROJECT_DIR_LITERALS,
# or nothing when FILE is not listed.
expected_literals() {
  while read -r el_file el_count; do
    if [ "$el_file" = "$1" ]; then
      printf '%s\n' "$el_count"
      return 0
    fi
  done <<EOF
$PROJECT_DIR_LITERALS
EOF
}

# 6. Every place that names the ".pi" or ".agents" directory is known.
check_project_dirs() {
  begin_check project-dirs
  for pd_file in $source_files; do
    pd_hits=$(search -nH -E -e "$PROJECT_DIR_PATTERN" "$pd_file")
    pd_count=$(count_lines "$pd_hits")
    pd_expected=$(expected_literals "$pd_file")
    if [ -z "$pd_expected" ] && [ "$pd_count" -gt 0 ]; then
      fail "$pd_file has $pd_count line(s) with a \".pi\" or \".agents\" literal but is not in PROJECT_DIR_LITERALS; review the new site and add \"$pd_file $pd_count\" to the list in scripts/fv-check.sh"
    elif [ -n "$pd_expected" ] && [ "$pd_count" -ne "$pd_expected" ]; then
      fail "$pd_file has $pd_count line(s) with a \".pi\" or \".agents\" literal, the list says $pd_expected; review the changed site and update PROJECT_DIR_LITERALS in scripts/fv-check.sh"
    else
      continue
    fi
    if [ -n "$pd_hits" ]; then
      while IFS= read -r pd_hit; do
        show_hit "$pd_hit"
      done <<EOF
$pd_hits
EOF
    fi
  done
  while read -r pd_file pd_count; do
    if [ -n "$pd_file" ] && [ ! -f "$pd_file" ]; then
      fail "$pd_file is listed in PROJECT_DIR_LITERALS but does not exist; update the list in scripts/fv-check.sh"
    fi
  done <<EOF
$PROJECT_DIR_LITERALS
EOF
  end_check
}

# 7. The root module imports every module and Main, so the audit sees all of them.
check_root_imports() {
  begin_check root-imports
  if [ ! -f LeanPi.lean ]; then
    fail 'LeanPi.lean is missing; it must import every module under LeanPi/'
    end_check
    return 0
  fi
  # Module names from lines such as `import LeanPi.Tools` or
  # `public import LeanPi.Tools`.
  ri_imports=$(sed -n -E 's/^[[:space:]]*(public[[:space:]]+)?(meta[[:space:]]+)?import[[:space:]]+(all[[:space:]]+)?([^[:space:]]+).*/\4/p' LeanPi.lean)
  for ri_file in $tree_files Main.lean; do
    ri_module=$(printf '%s\n' "${ri_file%.lean}" | tr / .)
    if ! printf '%s\n' "$ri_imports" | grep -qxF -e "$ri_module"; then
      fail "LeanPi.lean does not import $ri_module ($ri_file)"
    fi
  done
  end_check
}

check_build
check_forbidden_words
check_extern
check_witnesses
check_call_sites
check_project_dirs
check_root_imports

if [ "$failed_checks" -gt 0 ]; then
  printf 'fv-check: %s check(s) failed\n' "$failed_checks" >&2
  exit 1
fi
printf 'fv-check: all checks passed\n'
