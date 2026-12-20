#!/bin/bash
# Tests for check-step-complete-membership.sh. Each case of fixtures/membership-step/mutate.py edits a copy of the
# real membership package, MembershipKey.lean, MembershipMint.lean or MembershipIssuer.lean; the gate then builds that copy. A pass case
# must give rc 0, a fail case rc 1 and a norun case rc 2, each with the case's text in the output. rc 2 on a pass or
# fail case (the edited copy did not build) fails the case.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mutate=$here/fixtures/membership-step/mutate.py
proofs=$here/../specs/membership_specs/lean/Proofs
pass=0
fail=0
while read -r name expect text; do
  work=$(mktemp -d)
  cp -r "$here/../../move/v4/membership" "$work/pkg"
  cp "$proofs/MembershipKey.lean" "$work/key"
  cp "$proofs/MembershipMint.lean" "$work/mint"
  cp "$proofs/MembershipIssuer.lean" "$work/issuer"
  if ! python3 -I "$mutate" "$name" "$work/pkg" "$work/key" "$work/mint" "$work/issuer" 2> "$work/log"; then
    echo "FAIL $name: edit anchor not found"; sed 's/^/     /' "$work/log"; fail=$((fail + 1)); rm -rf "$work"; continue
  fi
  set +e
  "$here/check-step-complete-membership.sh" "$work/pkg" "$work/key" "$work/mint" "$work/issuer" > "$work/log" 2>&1
  rc=$?
  set -e
  if { [ "$expect" = pass ] && [ "$rc" -eq 0 ]; } || { [ "$expect" = fail ] && [ "$rc" -eq 1 ]; } ||
    { [ "$expect" = norun ] && [ "$rc" -eq 2 ]; }; then
    if grep -q -F -- "$text" "$work/log"; then echo "ok   $name (rc $rc)"; pass=$((pass + 1))
    else echo "FAIL $name: rc $rc but no \"$text\""; sed 's/^/     /' "$work/log"; fail=$((fail + 1)); fi
  else
    echo "FAIL $name: want $expect, rc $rc"; sed 's/^/     /' "$work/log"; fail=$((fail + 1))
  fi
  rm -rf "$work"
done < <(python3 -I "$mutate" list)
echo "step-complete(membership) tests: $pass passed, $fail failed"
[ "$fail" -eq 0 ]
