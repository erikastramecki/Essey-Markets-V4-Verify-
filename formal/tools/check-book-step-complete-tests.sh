#!/bin/bash
# Tests for check-book-step-complete.sh. Each case of fixtures/book-step/mutate.py edits a copy of the real Move
# tree, BookSpend.lean, book_frame.move, the frame proof files, LoanBook.lean or FaultRing.lean; the gate then builds that copy. A pass case must
# give rc 0, a fail case rc 1, and a nobuild case rc 2 (the compiler itself refuses the edit); any other rc fails.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mutate=$here/fixtures/book-step/mutate.py
specs=$here/../specs/loan_specs
pass=0
fail=0
while read -r name expect; do
  work=$(mktemp -d)
  mkdir "$work/move"
  cp -r "$here/../../move/v3" "$here/../../move/v4" "$work/move/"
  cp "$specs/lean/Proofs/BookSpend.lean" "$work/lean"
  cp "$specs/sources/book_frame.move" "$work/frame"
  cp -r "$specs/lean/essey_v4_loan_specs/Book_frame_Proofs" "$work/proofs"
  cp "$specs/lean/Proofs/LoanBook.lean" "$work/relation"
  cp "$here/../specs/fault_specs/lean/Proofs/FaultRing.lean" "$work/fault"
  if ! python3 -I "$mutate" "$name" "$work/move" "$work/lean" "$work/frame" "$work/proofs" "$work/relation" \
    "$work/fault" 2> "$work/log"; then
    echo "FAIL $name: edit anchor not found"; sed 's/^/     /' "$work/log"; fail=$((fail + 1)); rm -rf "$work"; continue
  fi
  set +e
  "$here/check-book-step-complete.sh" "$work/move" "$work/lean" "$work/frame" "$work/proofs" "$work/relation" \
    "$work/fault" > "$work/log" 2>&1
  rc=$?
  set -e
  if { [ "$expect" = pass ] && [ "$rc" -eq 0 ]; } || { [ "$expect" = fail ] && [ "$rc" -eq 1 ]; } ||
    { [ "$expect" = nobuild ] && [ "$rc" -eq 2 ]; }; then
    echo "ok   $name (rc $rc): $(grep -m1 -E '^book-step-complete: |^[-+][a-z_]' "$work/log" | sed "s|$work/||" | cut -c1-110)"; pass=$((pass + 1))
  else
    echo "FAIL $name: want $expect, rc $rc"; sed 's/^/     /' "$work/log"; fail=$((fail + 1))
  fi
  rm -rf "$work"
done < <(python3 -I "$mutate" list)
echo "book-step-complete tests: $pass passed, $fail failed"
[ "$fail" -eq 0 ]
