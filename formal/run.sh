#!/bin/bash
# P4 formal entry point (Lean track). Runs the spec packages through the Essey fork of sui-prover
# (formal/tools/README.md), checks every proof's axiom footprint against TRUST-LEDGER.md, checks the standalone
# Poseidon copy against the fork's bundle, then requires every seeded mutant to fail in a proof that closes on the
# unpatched package.
# usage: FORK=<work dir of tools/sui-prover/build-fork.sh> SUI_BIN=<sui> bash formal/run.sh [--parallel N]
#   (from the repo root). --parallel N judges the mutants and probes with tools/patchrun.sh, N audits at a time;
#   without it they run one at a time below.
set -euo pipefail
parallel=""
case "$*" in
  "") ;;
  --parallel\ *) [ "$#" -eq 2 ] && [[ $2 =~ ^[1-9][0-9]*$ ]] && parallel=$2 ;;
esac
[ -n "$parallel" ] || [ "$#" -eq 0 ] || { echo "usage: run.sh [--parallel N]"; exit 2; }
cd "$(dirname "$0")"
# The proof covers a pool only while its Step relation and frame specs name every open function of the compiled
# pool module that can change a Pool (tools/README.md).
tools/check-step-complete.sh || exit 1
tools/check-step-complete-tests.sh > /dev/null || { echo "step-complete: its own tests fail"; exit 1; }
# The coin ledger covers a pool only while `Moved` is `Step` with a flow per constructor.
tools/check-flow-complete.sh || exit 1
# The market parameter invariant covers a market only while MStep names every public &mut Market function.
tools/check-market-step-complete.sh || exit 1
tools/check-market-step-complete-tests.sh > /dev/null || { echo "market-step-complete: its own tests fail"; exit 1; }
# The membership theorems cover the membership package only while its Step relation names every open function
# that can change a PassKey and the other facts they assume hold in the compiled package. The check builds the
# membership package: sui on PATH or SUI_BIN.
tools/check-step-complete-membership.sh || exit 1
tools/check-step-complete-membership-tests.sh > /dev/null ||
  { echo "step-complete(membership): its own tests fail"; exit 1; }
# The capacity proof covers every insertion only while its Inserts relation names every function that inserts.
tools/check-inserts-complete.sh || exit 1
tools/check-inserts-complete-tests.sh > /dev/null || { echo "inserts-complete: its own tests fail"; exit 1; }
fork=${FORK:?work dir of tools/sui-prover/build-fork.sh}
prover="$fork/bin/sui-prover-essey"
lemmas="$fork/share/sui-lean/lemmas"
# check-footprints.sh accepts a token-bearing file only when it is this bundle's file, and `require` only from here.
export FOOTPRINT_SHARE="$fork/share/sui-lean"
want_version="sui-prover 3.1.1"
want_prover_main=d4a6a9ede3f0334cccb265ce17034bf3e6a7f537
want_sui_next=a30b3efcfaa333241c1864581753128eedc5dbf1
mutant_timeout=${MUTANT_TIMEOUT:-3000}
logs=${LOG_DIR:-$(mktemp -d)}
mkdir -p "$logs"
echo "logs: $logs"
# The fee-config invariant (FeeCfg.lean `Inv`) covers a config only while its step theorems name every function of
# fee_config.move that can change one.
tools/check-feecfg-step-complete.sh || exit 1
tools/check-feecfg-step-complete-tests.sh > /dev/null || { echo "feecfg-step-complete: its own tests fail"; exit 1; }
# The loan proof covers a state book only while its Step relation and frame specs name every non-private
# state_book function that takes a StateBook. The check builds the loan package: sui on PATH or SUI_BIN.
tools/check-book-step-complete.sh || exit 1
tools/check-book-step-complete-tests.sh > /dev/null || { echo "book-step-complete: its own tests fail"; exit 1; }

[ "$("$prover" --version)" = "$want_version" ] || { echo "toolchain: want $want_version from $prover"; exit 2; }
# lake for the footprint check: the Lean toolchain the fork's wrapper runs with.
export PATH="$(sed -n 's/.* PATH="\([^:"]*\):.*/\1/p' "$prover"):$PATH"
lake --version > /dev/null
head_of() { git -c safe.directory='*' -C "$HOME/.move/$1" rev-parse HEAD 2>/dev/null || echo absent; }
# A first run has no clone yet (absent is accepted here); the prover fetches it, and check_deps after the audits
# requires every clone at its pin.
check_deps() {
  for pair in "https___github_com_asymptotic-code_sui-prover_git_main $want_prover_main" \
    "https___github_com_asymptotic-code_sui_git_next $want_sui_next"; do
    set -- $pair
    got=$(head_of "$1")
    [ "$got" = "$2" ] || [ "$got:$allow_absent" = absent:yes ] || { echo "prover dep $1 at $got, want $2"; return 1; }
  done
}
allow_absent=yes check_deps || exit 2

# The live-pool roots in lean/poseidon/ are rebuilt with the standalone copy; it must be the bundle's model.
body() { grep -v -e '^import' -e '^--' "$1" | sed -E 's/(namespace|end) (EsseyPoseidon|PoseidonBn254)$/\1 P/'; }
cmp -s <(body lean/poseidon/PoseidonBn254Constants.lean) <(body "$lemmas/Prelude/PoseidonBn254Constants.lean") ||
  { echo "poseidon: constants differ from the fork bundle"; exit 1; }
cmp -s <(body lean/poseidon/PoseidonBn254.lean) <(body "$lemmas/Prelude/PoseidonBn254.lean") ||
  { echo "poseidon: permutation differs from the fork bundle"; exit 1; }
# fault_specs reads the book's Step relation and the spent-IMT frame from byte copies of the loan proofs.
for f in BookSpend ImtFrame; do
  cmp -s "specs/loan_specs/lean/Proofs/$f.lean" "specs/fault_specs/lean/Proofs/$f.lean" ||
    { echo "fault_specs: Proofs/$f.lean differs from loan_specs"; exit 1; }
done

# Run from inside each package: `--path specs/<pkg>` resolves local dependency paths differently ("conflicting
# versions of package essey_v3_config", 2026-12-14), and the Move.lock a run writes breaks later runs.
# Every step runs; a proof outside the ledger is reported and fails the run at the end.
failed=0
# output/ goes first: the generator keeps an existing output/.lake (PRESERVED_ROOTS, fork
# crates/lean-pipeline/src/render/materialize.rs:12), and check-footprints.sh trusts the top-level .lake unscanned.
for pkg in smoke pool_specs loan_specs digest_specs seal_specs loan_math_specs fault_specs price_specs membership_specs \
  circuit_glue_specs; do
  echo "== $pkg (lean audit, clean room)"
  (cd "specs/$pkg" && rm -rf Move.lock output &&
    "$prover" --backend lean --audit-proofs --audit-clean-room --skip-fetch-latest-git-deps) || failed=1
  tools/check-footprints.sh "specs/$pkg/output" || failed=1
done
allow_absent=no check_deps || failed=1

# The loan arithmetic vectors are the output of the Lean reference model (specs/loan_math_specs/lean/Proofs/
# LoanArith.lean), and sdk-v4's witness arithmetic must reproduce every row. Run from a full checkout, or with
# SDK_WITNESS_DIR naming packages/sdk-v4/src/witness: a missing SDK source fails the run, it does not skip.
lean/loan/gen-vectors.sh --check || failed=1
if node --test vectors/loan-arith.test.mjs > "$logs/loan-arith.test.log" 2>&1; then
  echo "loan-arith: sdk-v4 reproduces the vectors ($(grep -c '^ok ' "$logs/loan-arith.test.log") tests;" \
    "$(sed -n 's/^# seizure: //p' "$logs/loan-arith.test.log"))"
else echo "loan-arith: sdk-v4 check FAILED ($logs/loan-arith.test.log)"; failed=1; fi

# The circuit cuts in specs/circuit_glue_specs are generated from the circom sources; a stale cut proves nothing about
# today's circuit. Needs circuits/v3/node_modules (circomlib 2.0.5) in a full checkout.
(cd .. && python3 formal/circuits/glue-lean.py --check) || failed=1

# The footprint check must fail closed when its Lean query prints nothing (a `lake env` that exits 0 silently).
mkdir -p "$logs/silent-lake"
printf '#!/bin/bash\n[ "$1" = env ] && exit 0\nexec %s "$@"\n' "$(command -v lake)" > "$logs/silent-lake/lake"
chmod 755 "$logs/silent-lake/lake"
if PATH="$logs/silent-lake:$PATH" tools/check-footprints.sh specs/pool_specs/output > "$logs/silent-lake.log" 2>&1; then
  echo "footprint: ACCEPTED an empty query output"; failed=1
else echo "footprint: empty query output refused ($(tail -n1 "$logs/silent-lake.log"))"; fi

if [ -n "$parallel" ]; then
  PROVER="$prover" MUTANT_TIMEOUT="$mutant_timeout" tools/patchrun.sh "$logs" "$parallel" mutants/*/*.patch \
    probes/*/*.patch || failed=1
  exit "$failed"
fi

pkg_dir_of() {
  case "$1" in
    pool) echo pool_specs ;;
    loan) echo loan_specs ;;
    price) echo price_specs ;;
    membership) echo membership_specs ;;
    *) echo "$1" ;;
  esac
}
# Audits a copy of formal/specs/<pkg_dir> at the same depth (so the local dependency paths still resolve), with
# <patch> applied when one is given. The log is $logs/<name>.audit.log. A timeout is never a rejection.
audit_copy() {
  local pkg_dir=$1 name=$2 patch=${3:-} work=run_$2
  rm -rf "$work" && mkdir "$work" && cp -r "specs/$pkg_dir" "$work/" && rm -rf "$work/$pkg_dir/output"
  [ -z "$patch" ] || (cd "$work/$pkg_dir" && patch -s -p4 < "../../$patch")
  set +e
  (cd "$work/$pkg_dir" && timeout "$mutant_timeout" "$prover" --backend lean --audit-proofs \
    --skip-fetch-latest-git-deps > "$logs/$name.audit.log" 2>&1)
  audit_rc=$?
  footprint_rc="not run"
  [ "$audit_rc" -eq 0 ] && { tools/check-footprints.sh "$work/$pkg_dir/output" > "$logs/$name.footprint.log" 2>&1; footprint_rc=$?; }
  set -e
  rm -rf "$work"
}
try_patch() {
  audit_copy "$(pkg_dir_of "$(basename "$(dirname "$1")")")" "$(basename "$1" .patch)" "$1"
}
# The proof files with a Lean error in an audit log, sorted. A proof file is an obligation shard (<module>_Proofs/) or
# a module of the package's Proofs/ library, where the theorems the spec language cannot state live.
proof_error_files() {
  grep -E 'error: \.\./lean/([^ ]*_Proofs|Proofs)/[^ ]*\.lean:[0-9]+:[0-9]+: ' "$1" |
    grep -v -E 'unknown module|bad import|object file' |
    sed -E 's/^.*error: (\.\.\/lean\/([^ ]*_Proofs|Proofs)\/[^ ]*\.lean):[0-9]+:[0-9]+: .*$/\1/' | sort -u || true
}

# A mutant (a false spec, or a false statement of a Lean-only theorem) is rejected only by a Lean error in a proof
# file that the true spec closes. A proof file that already fails on the unpatched package is open, so a mutant
# failing only there is not tested and not counted.
declare -A open_proofs
for pkg_dir in $(for patch in mutants/*/*.patch; do pkg_dir_of "$(basename "$(dirname "$patch")")"; done | sort -u); do
  audit_copy "$pkg_dir" "true-$pkg_dir"
  if [ "$audit_rc" -eq 124 ]; then echo "true spec $pkg_dir: TIMEOUT"; failed=1; open_proofs[$pkg_dir]=TIMEOUT
  else
    open_proofs[$pkg_dir]=$(proof_error_files "$logs/true-$pkg_dir.audit.log")
    echo "true spec $pkg_dir: audit rc $audit_rc, open proofs: $(echo "${open_proofs[$pkg_dir]:-none}" | tr '\n' ' ')"
  fi
done
rejected=0
untested=0
for patch in mutants/*/*.patch; do
  try_patch "$patch"
  pkg_dir=$(pkg_dir_of "$(basename "$(dirname "$patch")")")
  errors=$(proof_error_files "$logs/$(basename "$patch" .patch).audit.log")
  closed=""
  [ "${open_proofs[$pkg_dir]}" = TIMEOUT ] ||
    closed=$(comm -23 <(echo "$errors" | sed '/^$/d') <(echo "${open_proofs[$pkg_dir]}" | sed '/^$/d'))
  if [ "$audit_rc" -eq 124 ]; then echo "mutant $patch: TIMEOUT (not a rejection)"; failed=1
  elif [ -n "$closed" ]; then echo "mutant $patch: rejected by Lean in $(echo "$closed" | tr '\n' ' ')"
    rejected=$((rejected + 1))
  elif [ -n "$errors" ]; then echo "mutant $patch: not tested (true spec open)"; untested=$((untested + 1))
  else echo "mutant $patch: NOT rejected at a proof line (rc $audit_rc)"; failed=1; fi
done
echo "mutants: $rejected rejected by Lean, $untested not tested (true spec open)"

# A probe (a proof that cheats) must not count: the audit refuses it or the footprint check does.
for patch in probes/*/*.patch; do
  try_patch "$patch"
  if [ "$audit_rc" -eq 124 ]; then echo "probe $patch: TIMEOUT (not a rejection)"; failed=1
  elif [ "$audit_rc" -ne 0 ] || [ "$footprint_rc" != 0 ]; then
    echo "probe $patch: refused (audit rc $audit_rc, footprint rc $footprint_rc)"
  else echo "probe $patch: ACCEPTED"; failed=1; fi
done
exit "$failed"
