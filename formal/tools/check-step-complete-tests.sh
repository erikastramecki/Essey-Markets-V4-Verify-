#!/bin/bash
# Tests for check-step-complete.sh. Each case of fixtures/pool-step/mutate.py edits a copy of the real Move tree,
# PoolSpend.lean, spent_frame.move or the frame proof files; the gate then builds that copy. A pass case must give
# rc 0, a fail case rc 1, and a nobuild case rc 2 (the compiler itself refuses the edit); any other rc fails.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mutate=$here/fixtures/pool-step/mutate.py
specs=$here/../specs/pool_specs
pass=0
fail=0
while read -r name expect; do
  work=$(mktemp -d)
  mkdir "$work/move"
  cp -r "$here/../../move/v3" "$here/../../move/v4" "$work/move/"
  cp "$specs/lean/Proofs/PoolSpend.lean" "$work/lean"
  cp "$specs/sources/spent_frame.move" "$work/frame"
  cp -r "$specs/lean/essey_v4_pool_specs/Spent_frame_Proofs" "$work/proofs"
  if ! python3 -I "$mutate" "$name" "$work/move" "$work/lean" "$work/frame" "$work/proofs" 2> "$work/log"; then
    echo "FAIL $name: edit anchor not found"; sed 's/^/     /' "$work/log"; fail=$((fail + 1)); rm -rf "$work"; continue
  fi
  set +e
  "$here/check-step-complete.sh" "$work/move" "$work/lean" "$work/frame" "$work/proofs" > "$work/log" 2>&1
  rc=$?
  set -e
  if { [ "$expect" = pass ] && [ "$rc" -eq 0 ]; } || { [ "$expect" = fail ] && [ "$rc" -eq 1 ]; } ||
    { [ "$expect" = nobuild ] && [ "$rc" -eq 2 ]; }; then
    echo "ok   $name (rc $rc): $(grep -m1 -E '^step-complete: |^[-+][a-z_]' "$work/log" | sed "s|$work/||" | cut -c1-110)"
    pass=$((pass + 1))
  else
    echo "FAIL $name: want $expect, rc $rc"; sed 's/^/     /' "$work/log"; fail=$((fail + 1))
  fi
  rm -rf "$work"
done < <(python3 -I "$mutate" list)
echo "step-complete tests: $pass passed, $fail failed"
[ "$fail" -eq 0 ]
