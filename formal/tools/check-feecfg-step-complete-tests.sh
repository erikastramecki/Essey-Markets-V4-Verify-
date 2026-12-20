#!/bin/bash
# Tests for check-feecfg-step-complete.sh. Each case edits a copy of the real fee_config.move and FeeCfg.lean; an edit
# whose anchor is not found fails the case instead of testing the unedited copy.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
real_cfg=$here/../../move/v3/config/sources/fee_config.move
real_lean=$here/../specs/loan_math_specs/lean/Proofs/FeeCfg.lean
pass=0
fail=0

# usage: run <name> <pass|fail> <file: cfg|lean|none> <perl substitution>
run() {
  local name=$1 expect=$2 target=$3 edit=$4 work rc
  work=$(mktemp -d)
  cp "$real_cfg" "$work/cfg"
  cp "$real_lean" "$work/lean"
  if [ "$target" != none ] && ! perl -0pi -e "$edit or die" "$work/$target"; then
    echo "FAIL $name: edit anchor not found"; fail=$((fail + 1)); rm -rf "$work"; return
  fi
  set +e
  "$here/check-feecfg-step-complete.sh" "$work/cfg" "$work/lean" > "$work/log" 2>&1
  rc=$?
  set -e
  if { [ "$expect" = pass ] && [ "$rc" -eq 0 ]; } || { [ "$expect" = fail ] && [ "$rc" -eq 1 ]; }; then
    echo "ok   $name (rc $rc): $(tail -n1 "$work/log")"; pass=$((pass + 1))
  else
    echo "FAIL $name: want $expect, rc $rc"; sed 's/^/     /' "$work/log"; fail=$((fail + 1))
  fi
  rm -rf "$work"
}

anchor='public fun version<C>\(cfg: &FeeConfig<C>\): u64 \{ cfg.version \}\n'
run real-tree pass none ''
run setter-added fail cfg "s/$anchor/public fun set_version<C>(_cap: &FeeAdminCap, cfg: &mut FeeConfig<C>, v: u64) { cfg.version = v }\n\n\$&/"
run private-setter-caught fail cfg "s/$anchor/fun reset<C>(cfg: &mut FeeConfig<C>) { cfg.version = 0 }\n\n\$&/"
run multi-line-caught fail cfg "s/$anchor/public(package) fun zap<C>(\n    cfg: &mut\n        FeeConfig<C>,\n) {\n    cfg.version = 0\n}\n\n\$&/"
run theorem-removed fail lean 's/\ntheorem update_keeps_inv /\ntheorem update_step /'
run theorem-for-nothing fail lean 's/\ntheorem update_keeps_inv /\ntheorem rotate_keeps_inv : True := trivial\n\ntheorem update_keeps_inv /'
run second-constructor fail cfg "s/$anchor/public fun blank<C>(ctx: &mut TxContext): ID {\n    let cfg = FeeConfig<C> { id: object::new(ctx), version: 0, fee_commit: 0, prev_commit: 0, prev_valid_until_ms: 0 };\n    let id = object::id(&cfg);\n    transfer::share_object(cfg);\n    id\n}\n\n\$&/"
run by-value-refused fail cfg "s/$anchor/public fun take<C>(cfg: FeeConfig<C>): FeeConfig<C> { cfg }\n\n\$&/"
run mut-ref-refused fail cfg "s/$anchor/public fun commit_mut<C>(cfg: &mut FeeConfig<C>): &mut u256 { &mut cfg.fee_commit }\n\n\$&/"
run test-only-ignored pass cfg "s/$anchor/#[test_only]\npublic fun zap<C>(cfg: &mut FeeConfig<C>) { cfg.version = 0 }\n\n\$&/"
run comment-ignored pass cfg "s/$anchor/\/\/ public fun zap<C>(cfg: &mut FeeConfig<C>) {}\n\/* fun zop<C>(\n    cfg: &mut FeeConfig<C>) {} *\/\n\$&/"

echo "feecfg-step-complete tests: $pass passed, $fail failed"
[ "$fail" -eq 0 ]
