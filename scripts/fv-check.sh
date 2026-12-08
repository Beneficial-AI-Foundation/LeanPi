#!/bin/sh
# Source checks for the verified parts of LeanPi.
#
#   sh scripts/fv-check.sh              run every check
#
# Every check prints "fv-check: <name>: ok", or one "FAIL" line per problem
# that names the file and line. All checks run; the script exits 1 if any
# check failed. Plain POSIX sh, awk, grep, sed, find, sort, tr and wc, so it runs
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

# Words that may not appear (whole word) in SRC/LEAN/PROOF/LeanPiProofs/Code/ConstructorAudit.lean, SRC/LEAN/CODE/LeanPi/Main.lean or LeanPi/.
FORBIDDEN_WORDS='sorry admit axiom unsafe native_decide implemented_by csimp'

# The only files that may use the `extern` attribute (any form: `@[extern ...]`,
# `@[inline, extern ...]`, `attribute [extern ...]`); matched as a whole word.
EXTERN_FILES='
SRC/LEAN/CODE/LeanPi/Curl.lean
SRC/LEAN/CODE/LeanPi/Rpc.lean
SRC/LEAN/CODE/LeanPi/Resources.lean
SRC/LEAN/CODE/LeanPi/Terminal.lean
SRC/LEAN/CODE/LeanPi/Frontmatter.lean
SRC/LEAN/CODE/LeanPi/FileIO.lean
SRC/LEAN/CODE/LeanPi/Tui/Input.lean
SRC/LEAN/CODE/LeanPi/Tools/Edit.lean
SRC/LEAN/CODE/LeanPi/Tui/Renderer.lean
SRC/LEAN/CODE/LeanPi/Tools/Bash.lean
'

# Witness structures with a private constructor `mk`. `<Name>.mk` must be
# written exactly once in LeanPi/ and SRC/LEAN/CODE/LeanPi/Main.lean. This backs up the constructor
# audit over elaborated terms that runs when SRC/LEAN/PROOF/LeanPiProofs/Code/ConstructorAudit.lean is built.
WITNESSES='
AuditCanary
Permit
ProjectAccess
CheckedSplice
LifecycleState
LockClient
'

# Files that may write a witness constructor without counting (the audit
# itself and the build-time tests that try to forge one).
WITNESS_EXEMPT_FILES='
SRC/LEAN/PROOF/LeanPiProofs/Code/ConstructorAudit.lean
SRC/LEAN/PROOF/LeanPiProofs/Code/Verified.lean
'

# Call-site limits, one row per identifier: "identifier: allowed files".
# The identifier may appear (whole word) only in the allowed files under
# LeanPi/ and SRC/LEAN/CODE/LeanPi/Main.lean. Files under tests/ are not scanned.
CALL_SITE_LIMITS='
executeBash: SRC/LEAN/CODE/LeanPi/Tools/Bash.lean SRC/LEAN/CODE/LeanPi/Rpc.lean
authorizeCall: SRC/LEAN/CODE/LeanPi/Guard.lean SRC/LEAN/CODE/LeanPi/Agent.lean
projectInputs: SRC/LEAN/CODE/LeanPi/Settings.lean
lifecycleStep: SRC/LEAN/CODE/LeanPi/Lifecycle.lean SRC/LEAN/SPEC/LeanPiSpec/Definitions/Runtime/Lifecycle.lean SRC/LEAN/PROOF/LeanPiProofs/Code/LifecycleTheorems.lean SRC/LEAN/PROOF/LeanPiProofs/Code/LifecycleTraces.lean SRC/LEAN/CODE/LeanPi/Agent.lean
closePending: SRC/LEAN/CODE/LeanPi/Transcript.lean SRC/LEAN/PROOF/LeanPiProofs/Code/TranscriptTheorems.lean SRC/LEAN/CODE/LeanPi/Agent.lean
lockStep: SRC/LEAN/CODE/LeanPi/Lock.lean SRC/LEAN/SPEC/LeanPiSpec/Definitions/Runtime/Lock.lean SRC/LEAN/PROOF/LeanPiProofs/Code/LockTheorems.lean SRC/LEAN/PROOF/LeanPiProofs/Code/LockTraces.lean SRC/LEAN/CODE/LeanPi/Auth.lean SRC/LEAN/CODE/LeanPi/Settings.lean
closeTrailing: SRC/LEAN/CODE/LeanPi/Transcript.lean SRC/LEAN/PROOF/LeanPiProofs/Code/TranscriptTheorems.lean
keepUnmatched: SRC/LEAN/CODE/LeanPi/Transcript.lean SRC/LEAN/PROOF/LeanPiProofs/Code/TranscriptTheorems.lean
checkParent: SRC/LEAN/CODE/LeanPi/Session.lean
keepIneligible: SRC/LEAN/CODE/LeanPi/Session.lean
fromCompactionOnly: SRC/LEAN/CODE/LeanPi/Session.lean
'

# Kernel modules, which own their state, and the files where production applies each
# kernel's step function. In those files every call passes `.real`, the production variant.
KERNEL_FILES='
SRC/LEAN/CODE/LeanPi/Lock.lean
SRC/LEAN/CODE/LeanPi/Lifecycle.lean
SRC/LEAN/PROOF/LeanPiProofs/Code/LifecycleTheorems.lean
SRC/LEAN/PROOF/LeanPiProofs/Code/LifecycleTraces.lean
'
KERNEL_CALLS='
lifecycleStep: SRC/LEAN/CODE/LeanPi/Agent.lean
lockStep: SRC/LEAN/CODE/LeanPi/Auth.lean SRC/LEAN/CODE/LeanPi/Settings.lean
'

# Words that may not appear (whole word) in a specification under SPEC/ or the model proofs: proof holes,
# depth-bounded searches and assumed invariants. An SMT invariant check (#check_invariants) is
# allowed only in a file that sets `veil.smt.trust false`, so that Veil rebuilds each answer as
# a kernel-checked proof.
SPEC_FORBIDDEN='sorry admit maxDepth trusted'

# The verification ledger and the decisions file. Every row is listed from the first stage;
# the parts of a row are enforced once its stage is in LEDGER_STAGES.
LEDGER=FV-LEDGER.md
DECISIONS=FV-DECISIONS.md
LEDGER_STAGES='A B C D'
# The rows the ledger must have, so that no row is dropped or added unnoticed.
STAGE_A_ROWS='L1 L2 L3 L4 L5 L6 L7 L8 L9 R1 R2 R3 R4 R6 R7 R8'
STAGE_B_ROWS='R5 T1 T2 T3 T4'
STAGE_C_ROWS='K1 K2 K3 K4 K5 K6 K7'
STAGE_D_ROWS='K8 K9 K10 K11'
LEDGER_ROWS="$STAGE_A_ROWS $STAGE_B_ROWS $STAGE_C_ROWS $STAGE_D_ROWS"

# Stage D's tagged checks, pinned by checksum as K7's boundary runs are, so that a weakened
# replay, an edited schedule or a pin replaced by another command fails here and not only in the
# build: one line per tag, "row part file checksum size", where the last two fields are `cksum`
# of the source that `SRC/LEAN/PROOF/LeanPiProofs/Audit/CheckStageD.lean` delimits with Lean's parser: from the end of the
# previous registered stage-D command in the file through the end of the tagged command. Only
# registered tags are boundaries, and a tagged check must be a standalone command. Every stage-D
# tag must match a line and every line a tag. After an edit to one of these checks or to the
# definitions above it, re-read it, then update its line. The system the replays run (`step`)
# and the theorems are checked by `project_lake build LeanPiVerificationSpec`, not here: fv-check builds only
# `LeanPi` and parses, as `tests/run.sh` runs it (D42).
STAGE_D_PINS='
K10 canary SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockRefines.lean 2026033940 1293
K10 canary SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockRefines.lean 3230072645 494
K10 canary SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockRefines.lean 89871487 1107
K10 mutant SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockRefines.lean 443048303 1202
K10 verdict SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockRefines.lean 1727273888 187
K11 canary SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockKernel.lean 815658693 771
K11 failing SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockKernel.lean 3203984880 129
K11 failing SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockKernel.lean 467502658 3465
K11 failing SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockKernel.lean 56901436 136
K11 mutant SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockKernel.lean 1181470178 920
K11 passing SRC/LEAN/PROOF/LeanPiProofs/Models/AuthLockKernel.lean 2338495624 199
K8 canary SRC/LEAN/PROOF/LeanPiProofs/Code/LockTraces.lean 1393701917 708
K8 mutant SRC/LEAN/PROOF/LeanPiProofs/Code/LockTraces.lean 1926910415 382
K8 verdict SRC/LEAN/PROOF/LeanPiProofs/Code/Verified.lean 2300620621 175
K8 verdict SRC/LEAN/PROOF/LeanPiProofs/Code/Verified.lean 2822682844 183
K8 verdict SRC/LEAN/PROOF/LeanPiProofs/Code/Verified.lean 371068035 177
K8 verdict SRC/LEAN/PROOF/LeanPiProofs/Code/Verified.lean 3962057065 163
K8 verdict SRC/LEAN/PROOF/LeanPiProofs/Code/Verified.lean 3968913674 175
K8 verdict SRC/LEAN/PROOF/LeanPiProofs/Code/Verified.lean 959957321 167
K9 canary SRC/LEAN/PROOF/LeanPiProofs/Models/ConfigLockKernel.lean 1033063749 1400
K9 canary SRC/LEAN/PROOF/LeanPiProofs/Models/ConfigLockKernel.lean 3707126179 966
K9 canary SRC/LEAN/PROOF/LeanPiProofs/Models/ConfigLockKernel.lean 3711943013 1810
K9 canary SRC/LEAN/PROOF/LeanPiProofs/Models/ConfigLockKernel.lean 3745074811 621
K9 mutant SRC/LEAN/PROOF/LeanPiProofs/Models/ConfigLockKernel.lean 1604145277 697
K9 verdict SRC/LEAN/PROOF/LeanPiProofs/Models/ConfigLockKernel.lean 2666033861 190
'

# Spans of this repository that a model follows by hand: "file first last checksum size", where
# the last two fields are the output of: sed -n 'FIRST,LASTp' FILE | cksum
# After an edit to a span, re-read the model that cites it, then update the line.
CITED_SPANS='
SRC/LEAN/CODE/LeanPi/Agent.lean 171 234 1010245137 3108
SRC/LEAN/CODE/LeanPi/Rpc.lean 35 39 533986317 182
SRC/LEAN/CODE/LeanPi/Rpc.lean 52 72 2017113107 733
SRC/LEAN/CODE/LeanPi/Rpc.lean 106 135 664428216 1551
SRC/LEAN/CODE/LeanPi/Rpc.lean 200 202 52708475 94
SRC/LEAN/CODE/LeanPi/Rpc.lean 272 304 3522143190 1612
SRC/LEAN/CODE/LeanPi/RpcSession.lean 59 64 1503454651 216
SRC/LEAN/CODE/LeanPi/RpcSession.lean 71 81 1387862223 525
SRC/LEAN/CODE/LeanPi/RpcSession.lean 87 104 4086900709 844
SRC/LEAN/CODE/LeanPi/RpcSession.lean 134 138 3313793070 155
SRC/LEAN/CODE/LeanPi/RpcSession.lean 178 190 4161302763 451
SRC/LEAN/CODE/LeanPi/RpcSession.lean 216 257 1398650540 2520
SRC/LEAN/CODE/LeanPi/RpcSession.lean 269 377 1057622713 6114
SRC/LEAN/CODE/LeanPi/InteractiveProvider.lean 68 70 2961065805 229
SRC/LEAN/CODE/LeanPi/InteractiveProvider.lean 243 253 2088931259 686
SRC/LEAN/CODE/LeanPi/InteractiveCompaction.lean 163 163 3562035476 75
SRC/LEAN/CODE/LeanPi/Auth.lean 426 472 3113138943 2165
SRC/LEAN/CODE/LeanPi/Auth.lean 477 521 2875775311 1985
SRC/LEAN/CODE/LeanPi/Auth.lean 635 645 2249391993 584
SRC/LEAN/CODE/LeanPi/Auth.lean 658 659 1236839976 111
SRC/LEAN/CODE/LeanPi/Auth.lean 670 671 4106996838 117
SRC/LEAN/CODE/LeanPi/Auth.lean 685 691 4134799122 417
SRC/LEAN/CODE/LeanPi/OAuth.lean 125 158 773484173 1814
SRC/LEAN/CODE/LeanPi/OAuth.lean 172 178 34370288 481
SRC/LEAN/c/shim.c 244 279 1064587327 1498
SRC/LEAN/CODE/LeanPi/Settings.lean 42 90 3551122886 2171
SRC/LEAN/CODE/LeanPi/Settings.lean 92 94 4103929448 197
SRC/LEAN/CODE/LeanPi/Settings.lean 123 129 3446560812 353
SRC/LEAN/CODE/LeanPi/Settings.lean 134 143 805639721 529
SRC/LEAN/CODE/LeanPi/Interactive.lean 295 301 3259942911 393
SRC/LEAN/CODE/LeanPi/Interactive.lean 303 307 521786498 410
SRC/LEAN/CODE/LeanPi/Interactive.lean 471 480 1531324133 621
SRC/LEAN/CODE/LeanPi/Interactive.lean 490 495 1640833879 218
SRC/LEAN/CODE/LeanPi/Interactive.lean 512 517 834928993 360
SRC/LEAN/CODE/LeanPi/Interactive.lean 518 528 292325160 694
'

# Number of lines per file that contain the string literal ".pi" or
# ".agents" (project and user configuration directories): "file count".
PROJECT_DIR_LITERALS='
SRC/LEAN/CODE/LeanPi/Auth.lean 1
SRC/LEAN/CODE/LeanPi/Packages.lean 4
SRC/LEAN/CODE/LeanPi/Prompt.lean 1
SRC/LEAN/CODE/LeanPi/Settings.lean 4
SRC/LEAN/CODE/LeanPi/Powerline.lean 1
SRC/LEAN/CODE/LeanPi/Resources.lean 4
'
PROJECT_DIR_PATTERN='"\.pi"|"\.agents"'

# ---------------------------------------------------------------------------
# Files to scan.
# ---------------------------------------------------------------------------

lean_src=SRC/LEAN
project_lake() (
  cd "$lean_src"
  lake "$@"
)
code_src=$lean_src/CODE
proof_src=$lean_src/PROOF/LeanPiProofs
spec_src=$lean_src/SPEC
code_root=$code_src/LeanPi.lean
audit_file=$proof_src/Code/ConstructorAudit.lean

code_modules=$(find "$code_src/LeanPi" -type f -name '*.lean' | LC_ALL=C sort)
code_proofs=$(find "$proof_src/Code" -type f -name '*.lean' ! -path "$audit_file" | LC_ALL=C sort)
runtime_specs=$(find "$spec_src/LeanPiSpec/Definitions/Runtime" -type f -name '*.lean' | LC_ALL=C sort)
source_files="$code_modules $code_proofs $runtime_specs $code_src/App.lean"
all_files="$code_root $audit_file $source_files"
spec_files=$(find "$spec_src" "$proof_src/Models" "$proof_src/Claims" -type f -name '*.lean' | LC_ALL=C sort)
ledger_files=$(printf '%s\n' $code_modules $code_proofs $spec_files | LC_ALL=C sort -u)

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

LEAN_CODE='
# Remove Lean comments and string literals before matching source tokens.
function code(line, out, token, pos) {
  while (length(line)) {
    if (closing != "") {
      pos = index(line, closing)
      if (!pos) return out
      line = substr(line, pos + length(closing))
      closing = ""
      continue
    }
    if (quoted) {
      if (!match(line, /^([^"\\]|\\.)*"/)) return out
      line = substr(line, RLENGTH + 1)
      quoted = 0
      continue
    }
    if (!(depth ? match(line, /\/-|-\//) : match(line, /--|\/-|\047([^\047\\]|\\.)\047|r#*"|"|«/))) break
    token = substr(line, RSTART, RLENGTH)
    if (!depth) out = out substr(line, 1, RSTART - 1) " "
    line = substr(line, RSTART + RLENGTH)
    if (token == "--") return out
    if (token == "/-") depth++
    else if (token == "-/") depth--
    else {
      out = out "\"\""
      if (token == "\"") quoted = 1
      else if (token == "«") closing = "»"
      else if (token ~ /^r/) closing = "\"" substr(token, 2, length(token) - 2)
    }
  }
  return depth ? out : out line
}
'

# ---------------------------------------------------------------------------
# Checks.
# ---------------------------------------------------------------------------

# 1. The root module SRC/LEAN/PROOF/LeanPiProofs/Code/ConstructorAudit.lean audits constructor use while it elaborates,
#    so building it is itself a check.
check_build() {
  begin_check build
  if ! project_lake build LeanPiVerification; then
    fail 'building LeanPiVerification failed (see the output above)'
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

# 7. The constructor audit imports the code root and every code proof and predicate.
#    The code root in turn imports every implementation module.
require_imports() {
  ri_importer=$1
  shift
  if [ ! -f "$ri_importer" ]; then
    fail "$ri_importer is missing"
    return 0
  fi
  ri_imports=$(sed -n -E 's/^[[:space:]]*(public[[:space:]]+)?(meta[[:space:]]+)?import[[:space:]]+(all[[:space:]]+)?([^[:space:]]+).*/\4/p' "$ri_importer")
  for ri_file do
    ri_stem=${ri_file#"$lean_src/"}
    ri_module=$(printf '%s\n' "${ri_stem%.lean}" | tr / .)
    if ! printf '%s\n' "$ri_imports" | grep -qxF -e "$ri_module"; then
      fail "$ri_importer does not import $ri_module ($ri_file)"
    fi
  done
}

check_root_imports() {
  begin_check root-imports
  require_imports "$code_root" $code_modules
  require_imports "$audit_file" "$code_root" $code_proofs $runtime_specs
  if [ ! -f "$code_src/App.lean" ] ||
      [ "$(cat "$code_src/App.lean")" != 'import CODE.LeanPi.Main' ]; then
    fail "$code_src/App.lean must contain only the import of CODE.LeanPi.Main"
  fi
  end_check
}

# 8. Specifications have no proof holes, depth bounds, assumed invariants or SMT answers taken
#    on trust.
check_spec_words() {
  begin_check spec-words
  for sw_word in $SPEC_FORBIDDEN; do
    sw_hits=$(search -nwH -F -e "$sw_word" $spec_files)
    fail_hits '' "forbidden word '$sw_word' in a specification" "$sw_hits"
  done
  sw_hits=$(search -nHF -e 'Trusting SMT solver' $spec_files)
  fail_hits '' 'a specification may not trust the SMT solver' "$sw_hits"
  if ! FV_SPEC_FILES="$spec_files" project_lake run check-smt-trust; then
    fail 'SMT trust option check failed'
  fi
  end_check
}

# 9. Production code does not depend on Veil.
check_no_veil() {
  begin_check no-veil
  nv_hits=$(search -nH -E -e '^[[:space:]]*(public[[:space:]]+)?(meta[[:space:]]+)?import[[:space:]]+(all[[:space:]]+)?Veil' $all_files)
  fail_hits '' 'LeanPi may not import Veil' "$nv_hits"
  end_check
}

# The executable and implementation load only the code layer.
check_source_layers() {
  begin_check source-layers
  sl_import='^[[:space:]]*(public[[:space:]]+)?(meta[[:space:]]+)?import[[:space:]]+(all[[:space:]]+)?'
  sl_code=$(find "$code_src" -type f -name '*.lean' | LC_ALL=C sort)
  sl_specs=$(find "$spec_src" -type f -name '*.lean' | LC_ALL=C sort)
  sl_hits=$(search -nH -E -e "${sl_import}(SPEC|PROOF)([.]|[[:space:]]|$)" $sl_code)
  fail_hits '' 'code may not import a specification or proof' "$sl_hits"
  sl_hits=$(search -nH -E -e "${sl_import}PROOF([.]|[[:space:]]|$)" $sl_specs)
  fail_hits '' 'a specification may not import a proof' "$sl_hits"
  end_check
}

# 10. The run state lives only in the lifecycle kernel: no busy flag, held bash records or
#     message queue outside it.
check_kernel_state() {
  begin_check kernel-state
  ks_files=
  for ks_file in $source_files; do
    if ! in_list "$ks_file" $KERNEL_FILES; then
      ks_files="$ks_files $ks_file"
    fi
  done
  ks_hits=$(search -nH -E -e '(^|[^A-Za-z0-9_.])(busy|pendingBash)[[:space:]]*:([^=]|$)' $ks_files)
  fail_hits '' 'busy and pendingBash belong to the lifecycle kernel state' "$ks_hits"
  ks_hits=$(search -nwH -E -e '(steering|followUp)[[:space:]]*:[[:space:]]*(Array|List|IO\.Ref|ST\.Ref|Std\.Mutex)' $ks_files)
  fail_hits '' 'the message queues belong to the lifecycle kernel state' "$ks_hits"
  ks_hits=$(search -nH -E -e '(IO\.Ref|ST\.Ref|Std\.Mutex)[[:space:]]*\((Array|List)[[:space:]]+(UserMessage|BashExecutionMessage)\)' $ks_files)
  fail_hits '' 'queued messages and held bash records belong to the lifecycle kernel state' "$ks_hits"
  end_check
}

# 11. Production applies each kernel with the production variant.
check_kernel_calls() {
  begin_check kernel-calls
  while IFS= read -r kc_row; do
    if [ -z "$kc_row" ]; then
      continue
    fi
    kc_name=${kc_row%%:*}
    for kc_file in ${kc_row#*:}; do
      kc_hits=$(search -nwH -F -e "$kc_name" "$kc_file")
      if [ -z "$kc_hits" ]; then
        fail "$kc_file never calls $kc_name; production must change the kernel state through it"
        continue
      fi
      kc_bad=$(printf '%s\n' "$kc_hits" | search -v -F -e "$kc_name .real")
      fail_hits '' "$kc_name must be called with .real in production" "$kc_bad"
    done
  done <<ROWS
$KERNEL_CALLS
ROWS
  end_check
}

# ledger_tag ID PART : the `-- ledger: ID PART` tags, as `grep -nH` hits.
ledger_tag() {
  search -nH -E -e "^-- ledger: $1 $2\$" $ledger_files
}

# Read one tagged command. A message pin has an expected diagnostic followed by
# #guard_msgs ... in and its command (on the same line or the next).
tagged_command() {
  awk -v tag="$2" "$LEAN_CODE"'
    NR < tag { code($0); next }
    NR == tag { if (depth || quoted || closing != "") exit; next }
    /^-- ledger:/ { exit }
    {
      if (NR == tag + 1 && /^\/--[[:space:]]+(info|warning|error):/) doc = 1
      if (doc) {
        if (NR == tag + 1 && split($0, quote, "\047") >= 3) declaration = quote[2]
        if (/-\/[[:space:]]*$/) { doc = 0; expected = 1 }
        next
      }
      if (expected && !wrapped) {
        if (!sub(/^#guard_msgs([[:space:]]+\([^()]*\))?[[:space:]]+in([[:space:]]+|$)/, "")) exit
        wrapped = 1
        if ($0 == "") next
      }
      sub(/^[[:space:]]+/, "")
      $0 = code($0)
      if (wrapped) {
        if ($0 !~ /^#(model_check|temporal_check)[[:space:]]+[^[:space:]]/ &&
            $0 !~ /^#print axioms [[:alnum:]_.]+$/) exit
        if (/^#print axioms / && declaration != $3 &&
            substr(declaration, length(declaration) - length($3)) != "." $3) exit
      } else if ($0 !~ /^#guard[[:space:]]+[^[:space:]]/) exit
      print
      exit
    }
  ' "$1"
}

# Check every occurrence in the calling shell so failures reach end_check.
# Collect only the declarations of valid axiom pins for the theorem row.
check_tag() {
  ct_pins=
  ct_hits=$(ledger_tag "$1" "$2")
  if [ -z "$ct_hits" ]; then
    fail "$LEDGER row $1 has no '$2' part: no '-- ledger: $1 $2' tag in the audited Lean sources"
    return
  fi
  while IFS= read -r ct_hit; do
    ct_file=${ct_hit%%:*}
    ct_rest=${ct_hit#*:}
    ct_line=${ct_rest%%:*}
    ct_command=$(tagged_command "$ct_file" "$ct_line")
    case "$3:$ct_command" in
      "axioms:#print axioms "*)
        ct_pins="$ct_pins
${ct_command#\#print axioms }" ;;
      "guard:#print axioms "*)
        case $2 in
          verdict|passing) ;;
          *) fail "$ct_file:$ct_line: '$1 $2' needs a guard or checker run" ;;
        esac ;;
      "checker:#model_check"[[:space:]]*|"checker:#temporal_check"[[:space:]]*|guard:?*) ;;
      *) fail "$ct_file:$ct_line: '$1 $2' must bind its own command ($3)"; continue ;;
    esac
    if [ "$1" = K7 ] && [ "$3" = checker ]; then
      # Pin the diagnostic, #guard_msgs and full #model_check instance for this tag.
      # Ignore blank lines and line comments between this guard and the next tag.
      ct_sum=$(awk -v tag="$ct_line" '
        NR <= tag { next }
        /^-- ledger:/ { exit }
        NF && !/^--/ { print }
      ' "$ct_file" | cksum)
      case $2 in
        verdict)                    ct_expected='1876750464 299' ;;
        settings-lock-failure)      ct_expected='4255563353 341' ;;
        settings-data-failure)      ct_expected='2287726650 333' ;;
        trust-present-passing)      ct_expected='4280849915 298' ;;
        trust-present-lock-failure) ct_expected='457502786 340' ;;
        trust-present-data-failure) ct_expected='1376897373 347' ;;
        trust-absent-passing)       ct_expected='2411763681 299' ;;
        trust-absent-lock-failure)  ct_expected='610859296 341' ;;
        trust-absent-data-failure)  ct_expected='227489520 348' ;;
        *) fail "$ct_file:$ct_line: unknown K7 boundary case '$2'"; continue ;;
      esac
      if [ "$ct_sum" != "$ct_expected" ]; then
        fail "$ct_file:$ct_line: 'K7 $2' boundary guard changed (cksum now $ct_sum, expected $ct_expected)"
      fi
    fi
    if [ "$2" = mutant ]; then
      lg_mutant_tags="$lg_mutant_tags
$ct_file $ct_line $1 $4"
    fi
  done <<HITS
$ct_hits
HITS
}

# Stage D's tagged checks match STAGE_D_PINS one for one. `SRC/LEAN/PROOF/LeanPiProofs/Audit/CheckStageD.lean` parses each
# file with Lean's parser and writes, per registered tag, the source from the end of the previous
# registered tag's command through the end of the tagged command; the checksum is taken of that.
check_stage_d_pins() {
  sd_tags=
  for sd_row in $STAGE_D_ROWS; do
    sd_hits=$(ledger_tag "$sd_row" '[a-z-]+')
    while IFS= read -r sd_hit; do
      if [ -z "$sd_hit" ]; then
        continue
      fi
      sd_file=${sd_hit%%:*}
      sd_rest=${sd_hit#*:}
      sd_line=${sd_rest%%:*}
      sd_part=${sd_hit##* }
      sd_tags="$sd_tags
$sd_file $sd_line $sd_row $sd_part"
    done <<HITS
$sd_hits
HITS
  done
  sd_tags=$(printf '%s\n' "$sd_tags" | grep -v '^$' | LC_ALL=C sort -k1,1 -k2,2n)
  sd_dir=$(mktemp -d)
  if ! FV_STAGE_D_TAGS="$sd_tags" FV_STAGE_D_OUT="$sd_dir" project_lake run check-stage-d; then
    fail 'stage-D pin check failed (see the output above)'
  fi
  sd_found=
  sd_index=0
  while IFS=' ' read -r sd_file sd_line sd_row sd_part; do
    if [ -z "$sd_file" ]; then
      continue
    fi
    sd_index=$((sd_index + 1))
    if [ ! -f "$sd_dir/$sd_index" ]; then
      continue
    fi
    sd_entry="$sd_row $sd_part $sd_file $(cksum < "$sd_dir/$sd_index")"
    if ! printf '%s\n' "$STAGE_D_PINS" | grep -qxF -e "$sd_entry"; then
      fail "$sd_file:$sd_line: '$sd_row $sd_part' changed or is not pinned (now: $sd_entry); re-read it, then update STAGE_D_PINS"
    fi
    sd_found="$sd_found
$sd_entry"
  done <<TAGS
$sd_tags
TAGS
  if [ -n "$sd_dir" ] && [ -d "$sd_dir" ]; then
    rm -r "$sd_dir"
  fi
  while IFS= read -r sd_pin; do
    if [ -z "$sd_pin" ]; then
      continue
    fi
    if ! printf '%s\n' "$sd_found" | grep -qxF -e "$sd_pin"; then
      fail "STAGE_D_PINS has '$sd_pin', which no tagged check matches"
    fi
  done <<PINS
$STAGE_D_PINS
PINS
}

# 12. Each ledger row has every part its verdict needs, each a build-time check:
#     theorem: a pinned #print axioms;
#     checker: a pinned checker run, and evidence that states the instance, the state
#       constraints, the state count and the fingerprint;
#     failing: the pinned failure on production and the passing variant;
#     fixed: the old behaviour's pinned failure and the verdict on production;
#     refuted: the verdict that rules the race out.
#     Every row needs a canary, a mutant whose check names the variant, its binding kind and
#     what stays trusted; failing, fixed and refuted rows also need a decisions entry.
check_ledger() {
  begin_check ledger
  lg_mutant_tags=
  if [ ! -f "$LEDGER" ]; then
    fail "$LEDGER is missing"
    end_check
    return 0
  fi
  lg_rows=$(search -E -e '^\| [A-Z][0-9]+ \|' "$LEDGER")
  if [ -z "$lg_rows" ]; then
    fail "$LEDGER has no rows"
  fi
  lg_ids=$(printf '%s\n' "$lg_rows" | cut -d'|' -f2 | tr -d ' ')
  lg_dups=$(printf '%s\n' "$lg_ids" | LC_ALL=C sort | uniq -d)
  for lg_dup in $lg_dups; do
    fail "$LEDGER lists row $lg_dup more than once"
  done
  for lg_want in $LEDGER_ROWS; do
    if ! printf '%s\n' "$lg_ids" | grep -q -x -F -e "$lg_want"; then
      fail "$LEDGER has no row $lg_want (LEDGER_ROWS in scripts/fv-check.sh)"
    fi
  done
  for lg_have in $lg_ids; do
    if ! in_list "$lg_have" $LEDGER_ROWS; then
      fail "$LEDGER row $lg_have is not in LEDGER_ROWS (scripts/fv-check.sh)"
    fi
  done
  while IFS= read -r lg_row; do
    if [ -z "$lg_row" ]; then
      continue
    fi
    lg_id=$(printf '%s' "$lg_row" | cut -d'|' -f2 | tr -d ' ')
    lg_stage=$(printf '%s' "$lg_row" | cut -d'|' -f3 | tr -d ' ')
    lg_verdict=$(printf '%s' "$lg_row" | cut -d'|' -f5)
    lg_evidence=$(printf '%s' "$lg_row" | cut -d'|' -f6)
    lg_canary=$(printf '%s' "$lg_row" | cut -d'|' -f7 | tr -d ' ')
    lg_mutant=$(printf '%s' "$lg_row" | cut -d'|' -f8)
    lg_binding=$(printf '%s' "$lg_row" | cut -d'|' -f9 | tr -d ' ')
    lg_trusted=$(printf '%s' "$lg_row" | cut -d'|' -f10 | tr -d ' ')
    if in_list "$lg_id" $STAGE_A_ROWS; then lg_expected=A
    elif in_list "$lg_id" $STAGE_B_ROWS; then lg_expected=B
    elif in_list "$lg_id" $STAGE_C_ROWS; then lg_expected=C
    else lg_expected=D
    fi
    if [ "$lg_stage" != "$lg_expected" ]; then
      fail "$LEDGER row $lg_id has stage '$lg_stage'; expected $lg_expected"
      continue
    fi
    if ! in_list "$lg_stage" $LEDGER_STAGES; then
      continue
    fi
    if [ -z "$lg_canary" ] || [ -z "$lg_binding" ] || [ -z "$lg_trusted" ]; then
      fail "$LEDGER row $lg_id needs its canary, its binding kind and what stays trusted"
    fi
    lg_kind=$(printf '%s' "$lg_verdict" | sed -E 's/^[[:space:]]*([a-z]+).*/\1/')
    case $lg_kind in
      theorem)
        check_tag "$lg_id" verdict axioms
        for lg_thm in $(printf '%s' "$lg_verdict" | grep -o -E '`[A-Za-z][A-Za-z0-9_.]*`' | tr -d '`'); do
          if ! printf '%s\n' "$ct_pins" | grep -qxF -e "$lg_thm"; then
            fail "$LEDGER row $lg_id names theorem $lg_thm, but no '$lg_id verdict' tag pins its axioms"
          fi
        done ;;
      checker)
        check_tag "$lg_id" verdict checker
        for lg_word in instance constraints states fingerprint; do
          if ! printf '%s' "$lg_evidence" | grep -q -i -e "$lg_word"; then
            fail "$LEDGER row $lg_id has a checker verdict; its evidence must state the $lg_word"
          fi
        done ;;
      failing)
        check_tag "$lg_id" failing guard
        check_tag "$lg_id" passing guard ;;
      fixed)
        check_tag "$lg_id" failing guard
        check_tag "$lg_id" verdict guard ;;
      refuted) check_tag "$lg_id" verdict guard ;;
      *) fail "$LEDGER row $lg_id has verdict '$lg_kind'; use theorem, checker, failing, fixed or refuted" ;;
    esac
    if [ "$lg_id" = K7 ]; then
      # The settings pass is the verdict. Each other boundary run needs its own pin.
      for lg_case in trust-present trust-absent; do
        check_tag K7 "$lg_case-passing" checker
      done
      for lg_case in settings trust-present trust-absent; do
        check_tag K7 "$lg_case-lock-failure" checker
        check_tag K7 "$lg_case-data-failure" checker
      done
    fi
    case $lg_kind in
      failing|fixed|refuted)
        lg_decision=$(printf '%s' "$lg_evidence" | grep -o -E 'D[0-9]+' | head -n 1)
        if [ -z "$lg_decision" ]; then
          fail "$LEDGER row $lg_id needs a decisions entry (D<n>) in its evidence"
        elif ! grep -q -E "^## $lg_decision\." "$DECISIONS" 2>/dev/null; then
          fail "$LEDGER row $lg_id cites $lg_decision, which $DECISIONS does not have"
        fi ;;
    esac
    check_tag "$lg_id" canary guard
    lg_name=$(printf '%s' "$lg_mutant" | grep -o -E '`[A-Za-z][A-Za-z0-9_.]*`' | head -n 1 | tr -d '`')
    if [ -z "$lg_name" ]; then
      fail "$LEDGER row $lg_id needs a named mutant, in backticks"
    else
      check_tag "$lg_id" mutant guard "$lg_name"
    fi
  done <<ROWS
$lg_rows
ROWS
  if ! FV_MUTANT_TAGS="$lg_mutant_tags" project_lake run check-mutants; then
    fail "mutant guard check failed"
  fi
  check_stage_d_pins
  end_check
}

# 13. The spans that a model follows by hand have not changed since it was last checked.
check_cited_spans() {
  begin_check cited-spans
  while read -r cs_file cs_first cs_last cs_sum cs_size; do
    if [ -z "$cs_file" ]; then
      continue
    fi
    if [ ! -f "$cs_file" ]; then
      fail "$cs_file is listed in CITED_SPANS but does not exist"
      continue
    fi
    cs_now=$(sed -n "${cs_first},${cs_last}p" "$cs_file" | cksum)
    if [ "$cs_now" != "$cs_sum $cs_size" ]; then
      fail "$cs_file:$cs_first-$cs_last changed (cksum now $cs_now); re-read the model that cites it, then update CITED_SPANS"
    fi
  done <<SPANS
$CITED_SPANS
SPANS
  end_check
}

check_build
check_forbidden_words
check_extern
check_witnesses
check_call_sites
check_project_dirs
check_root_imports
check_spec_words
check_no_veil
check_source_layers
check_kernel_state
check_kernel_calls
check_ledger
check_cited_spans

if [ "$failed_checks" -gt 0 ]; then
  printf 'fv-check: %s check(s) failed\n' "$failed_checks" >&2
  exit 1
fi
printf 'fv-check: all checks passed\n'
