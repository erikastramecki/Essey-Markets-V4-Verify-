#!/bin/bash
# The mutant and probe phase of formal/run.sh, <jobs> audits at a time. Same audit copy and verdict rules as run.sh's
# serial phase (audit_copy, proof_error_files and the loops after them); `run.sh --parallel N` calls this instead of
# that phase. Logs are named <pkg_dir>-<patch name>, so same-named patches in two packages never share a log.
# usage (from formal/): PROVER=<sui-prover-essey> [MUTANT_TIMEOUT=s] tools/patchrun.sh <logdir> <jobs> <patch>...
#   FOOTPRINT_SHARE must be set as run.sh sets it. Exit 1 if a true spec times out, a mutant is not rejected at a
#   proof line or times out, or a probe is accepted or times out; 2 on bad arguments.
set -uo pipefail
logs=${1:?logdir}
jobs=${2:?jobs}
shift 2
[[ $jobs =~ ^[1-9][0-9]*$ ]] || { echo "patchrun: jobs must be a positive integer"; exit 2; }
[ "$#" -gt 0 ] || { echo "patchrun: no patches"; exit 2; }
prover=${PROVER:?sui-prover-essey binary}
mutant_timeout=${MUTANT_TIMEOUT:-3000}
cd "$(dirname "$0")/.."
mkdir -p "$logs"

pkg_dir_of() {
  case "$1" in
    pool) echo pool_specs ;;
    loan) echo loan_specs ;;
    price) echo price_specs ;;
    membership) echo membership_specs ;;
    *) echo "$1" ;;
  esac
}
name_of() { echo "$(pkg_dir_of "$(basename "$(dirname "$1")")")-$(basename "$1" .patch)"; }

# One audit of a copy of specs/<pkg_dir>, <patch> applied when given; writes <name>.audit.log and <name>.rc
# ("<audit rc> <footprint rc>"). The Move.lock an earlier audit left in specs/<pkg_dir> is dropped from the copy.
audit_copy() {
  local pkg_dir=$1 name=$2 patch=${3:-} work=run_$2 rc fp="not run"
  rm -rf "$work" && mkdir "$work" && cp -r "specs/$pkg_dir" "$work/" && rm -rf "$work/$pkg_dir/output" "$work/$pkg_dir/Move.lock"
  if [ -n "$patch" ] && ! (cd "$work/$pkg_dir" && patch -s -p4 < "../../$patch"); then
    echo "patch-failed $fp" > "$logs/$name.rc"
    rm -rf "$work"
    return
  fi
  (cd "$work/$pkg_dir" && timeout "$mutant_timeout" "$prover" --backend lean --audit-proofs \
    --skip-fetch-latest-git-deps > "$logs/$name.audit.log" 2>&1)
  rc=$?
  if [ "$rc" -eq 0 ]; then
    tools/check-footprints.sh "$work/$pkg_dir/output" > "$logs/$name.footprint.log" 2>&1
    fp=$?
  fi
  echo "$rc $fp" > "$logs/$name.rc"
  rm -rf "$work"
}
proof_error_files() {
  [ -f "$1" ] || return 0
  grep -E 'error: \.\./lean/([^ ]*_Proofs|Proofs)/[^ ]*\.lean:[0-9]+:[0-9]+: ' "$1" |
    grep -v -E 'unknown module|bad import|object file' |
    sed -E 's/^.*error: (\.\.\/lean\/([^ ]*_Proofs|Proofs)\/[^ ]*\.lean):[0-9]+:[0-9]+: .*$/\1/' | sort -u || true
}
throttle() { while [ "$(jobs -rp | wc -l)" -ge "$jobs" ]; do wait -n; done; }

pkgs=$(for p in "$@"; do pkg_dir_of "$(basename "$(dirname "$p")")"; done | sort -u)
for d in $pkgs; do throttle; audit_copy "$d" "true-$d" & done
wait
failed=0
declare -A open_proofs
for d in $pkgs; do
  read -r rc _ < "$logs/true-$d.rc"
  if [ "$rc" = 124 ]; then echo "true spec $d: TIMEOUT"; failed=1; open_proofs[$d]=TIMEOUT
  else
    open_proofs[$d]=$(proof_error_files "$logs/true-$d.audit.log")
    echo "true spec $d: audit rc $rc, open proofs: $(echo "${open_proofs[$d]:-none}" | tr '\n' ' ')"
  fi
done

for p in "$@"; do throttle; audit_copy "$(pkg_dir_of "$(basename "$(dirname "$p")")")" "$(name_of "$p")" "$p" & done
wait
rejected=0
untested=0
refused=0
for p in "$@"; do
  name=$(name_of "$p")
  d=$(pkg_dir_of "$(basename "$(dirname "$p")")")
  read -r rc fp < "$logs/$name.rc"
  case "$p" in
    probes/*)
      if [ "$rc" = 124 ]; then echo "probe $p: TIMEOUT (not a rejection)"; failed=1
      elif [ "$rc" = patch-failed ]; then echo "probe $p: patch does not apply"; failed=1
      elif [ "$rc" != 0 ] || [ "$fp" != 0 ]; then echo "probe $p: refused (audit rc $rc, footprint rc $fp)"
        refused=$((refused + 1))
      else echo "probe $p: ACCEPTED"; failed=1; fi ;;
    *)
      errors=$(proof_error_files "$logs/$name.audit.log")
      closed=""
      [ "${open_proofs[$d]}" = TIMEOUT ] ||
        closed=$(comm -23 <(echo "$errors" | sed '/^$/d') <(echo "${open_proofs[$d]}" | sed '/^$/d'))
      if [ "$rc" = 124 ]; then echo "mutant $p: TIMEOUT (not a rejection)"; failed=1
      elif [ -n "$closed" ]; then echo "mutant $p: rejected by Lean in $(echo "$closed" | tr '\n' ' ')"
        rejected=$((rejected + 1))
      elif [ -n "$errors" ]; then echo "mutant $p: not tested (true spec open)"; untested=$((untested + 1))
      else echo "mutant $p: NOT rejected at a proof line (rc $rc)"; failed=1; fi ;;
  esac
done
echo "mutants: $rejected rejected by Lean, $untested not tested (true spec open); probes: $refused refused"
exit "$failed"
