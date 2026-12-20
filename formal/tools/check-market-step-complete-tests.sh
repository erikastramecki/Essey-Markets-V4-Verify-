#!/bin/bash
# Tests for check-market-step-complete.sh. Each case edits a copy of the real market.move and ParamsFacts.lean; an
# edit whose anchor is not found fails the case instead of testing the unedited copy.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
real_market=$here/../../move/v3/market/sources/market.move
real_lean=$here/../specs/price_specs/lean/Proofs/ParamsFacts.lean
pass=0
fail=0

# usage: run <name> <pass|fail> <file: market|lean|none> <perl substitution>
run() {
  local name=$1 expect=$2 target=$3 edit=$4 work rc
  work=$(mktemp -d)
  cp "$real_market" "$work/market"
  cp "$real_lean" "$work/lean"
  if [ "$target" != none ] && ! perl -0pi -e "$edit or die" "$work/$target"; then
    echo "FAIL $name: edit anchor not found"; fail=$((fail + 1)); rm -rf "$work"; return
  fi
  set +e
  "$here/check-market-step-complete.sh" "$work/market" "$work/lean" > "$work/log" 2>&1
  rc=$?
  set -e
  if { [ "$expect" = pass ] && [ "$rc" -eq 0 ]; } || { [ "$expect" = fail ] && [ "$rc" -eq 1 ]; }; then
    echo "ok   $name (rc $rc): $(tail -n1 "$work/log")"; pass=$((pass + 1))
  else
    echo "FAIL $name: want $expect, rc $rc"; sed 's/^/     /' "$work/log"; fail=$((fail + 1))
  fi
  rm -rf "$work"
}

anchor='public fun cancel<C, L>\(_admin: &MarketAdminCap, m: &mut Market<C, L>\) \{\n'
run real-tree pass none ''
run setter-added fail market "s/$anchor/public fun set_ltv<C, L>(_admin: &MarketAdminCap, m: &mut Market<C, L>, v: u64) {\n    m.params.ltv_bps = v;\n}\n\n\$&/"
run constructor-removed fail lean 's/\n  \| cancel \(admin : Market.MarketAdminCap\).*\n.*\n.*\n/\n/'
run test-only-ignored pass market "s/$anchor/#[test_only]\npublic fun zap<C, L>(m: &mut Market<C, L>) { m.effective_at_ms = 0 }\n\n\$&/"
run private-ignored pass market "s/$anchor/fun zap<C, L>(m: &mut Market<C, L>) { m.effective_at_ms = 0 }\n\n\$&/"
run package-caught fail market "s/$anchor/public(package) fun zap<C, L>(m: &mut Market<C, L>) {}\n\n\$&/"
run params-escape-refused fail market "s/$anchor/public fun params_mut<C, L>(m: &Market<C, L>): &mut Params { abort 0 }\n\n\$&/"

echo "market-step-complete tests: $pass passed, $fail failed"
[ "$fail" -eq 0 ]
