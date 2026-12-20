#!/bin/bash
# Tests for check-inserts-complete.sh. Each case edits a copy of the real pool.move and PoolInv.lean; an edit whose
# anchor is not found fails the case instead of testing the unedited copy.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
real_pool=$here/../../move/v4/pool/sources/pool.move
real_lean=$here/../specs/pool_specs/lean/Proofs/PoolInv.lean
pass=0
fail=0

# usage: run <name> <pass|fail> <file: pool|lean|none> <perl substitution>
run() {
  local name=$1 expect=$2 target=$3 edit=$4 work rc
  work=$(mktemp -d)
  cp "$real_pool" "$work/pool"
  cp "$real_lean" "$work/lean"
  if [ "$target" != none ] && ! perl -0pi -e "$edit or die" "$work/$target"; then
    echo "FAIL $name: edit anchor not found"; fail=$((fail + 1)); rm -rf "$work"; return
  fi
  set +e
  "$here/check-inserts-complete.sh" "$work/pool" "$work/lean" > "$work/log" 2>&1
  rc=$?
  set -e
  if { [ "$expect" = pass ] && [ "$rc" -eq 0 ]; } || { [ "$expect" = fail ] && [ "$rc" -eq 1 ]; }; then
    echo "ok   $name (rc $rc): $(tail -n1 "$work/log")"; pass=$((pass + 1))
  else
    echo "FAIL $name: want $expect, rc $rc"; sed 's/^/     /' "$work/log"; fail=$((fail + 1))
  fi
  rm -rf "$work"
}

anchor='public fun roll_tree<T>\(p: &mut Pool<T>\) \{\n'
run real-tree pass none ''
run direct-caller-added fail pool "s/$anchor/public fun zap<T>(p: &mut Pool<T>, l: vector<u256>, e: vector<vector<u8>>) {\n    insert_leaves(p, &l, &e);\n}\n\n\$&/"
run helper-caller-added fail pool "s/$anchor/fun zip<T>(p: &mut Pool<T>, l: &vector<u256>, e: &vector<vector<u8>>) { insert_leaves(p, l, e) }\n\npublic fun zap<T>(p: &mut Pool<T>, l: vector<u256>, e: vector<vector<u8>>) {\n    zip<T>(p, &l, &e);\n}\n\n\$&/"
run package-caller-added fail pool "s/$anchor/public(package) fun zap<T>(p: &mut Pool<T>, l: vector<u256>, e: vector<vector<u8>>) {\n    insert_leaves(p, &l, &e);\n}\n\n\$&/"
run constructor-removed fail lean 's/\n  \| room_heartbeat \(w : Type\)/\n  | room_heartbeat_gone (w : Type)/'
run comment-ignored pass pool "s/$anchor/public fun zap<T>(p: &mut Pool<T>) {\n    \/\/ insert_leaves(p, &l, &e);\n}\n\n\$&/"
run test-only-ignored pass pool "s/$anchor/#[test_only]\npublic fun zap<T>(p: &mut Pool<T>, l: vector<u256>, e: vector<vector<u8>>) {\n    insert_leaves(p, &l, &e);\n}\n\n\$&/"
run non-inserting-ignored pass pool "s/$anchor/public fun zap<T>(p: &mut Pool<T>) { live(p) }\n\n\$&/"

echo "inserts-complete tests: $pass passed, $fail failed"
[ "$fail" -eq 0 ]
