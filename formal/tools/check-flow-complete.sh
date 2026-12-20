#!/bin/bash
# Fails when the coin ledger stops covering every constructor of `Step` (tools/check-step-complete.sh ties `Step`
# to pool.move). `Moved` in PoolConserve.lean must be `Step` with one flow per constructor: the same constructors
# in the same order with the same arguments, and the theorems that tie the two must be present.
# usage: check-flow-complete.sh [PoolSpend.lean PoolConserve.lean]   (defaults: this repo's files)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
spend=${1:-$here/../specs/pool_specs/lean/Proofs/PoolSpend.lean}
conserve=${2:-$here/../specs/pool_specs/lean/Proofs/PoolConserve.lean}
for f in "$spend" "$conserve"; do [ -f "$f" ] || { echo "flow-complete: missing $f"; exit 2; }; done
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# The body of `inductive <name>`: its constructor lines, up to the next line that starts in column one.
body() {
  awk -v name="$1" '
    $0 ~ "^inductive " name "[ :]" { n++; on = 1; next }
    on && /^[^ \t]/ { on = 0 }
    on { print }
    END { if (n != 1) { print "flow-complete: want one inductive " name ", found " n+0 > "/dev/stderr"; exit 1 } }
  ' "$2"
}
body Step "$spend" > "$work/step" || exit 1
body Moved "$conserve" > "$work/moved" || exit 1
[ -s "$work/step" ] || { echo "flow-complete: no Step constructors parsed"; exit 1; }

# A constructor of `Moved` ends `Moved p.val <flow> (<call>)`; without the flow it must be the `Step` constructor.
sed -E 's/^( *)Moved p\.val (Flow\.quiet|⟨[^⟩]*⟩)( |$)/\1Step p.val\3/' "$work/moved" > "$work/unflowed"
if grep -q 'Moved p\.val' "$work/unflowed"; then
  echo "flow-complete: a Moved constructor whose flow is neither Flow.quiet nor a literal ⟨…⟩:"
  grep -n 'Moved p\.val' "$work/unflowed"
  exit 1
fi
if ! diff -u --label "Step ($spend)" --label "Moved without flows ($conserve)" "$work/step" "$work/unflowed" \
  > "$work/diff"; then
  echo "flow-complete: Moved differs from Step (- Step, + Moved)"
  tail -n +3 "$work/diff"
  exit 1
fi
for thm in step_moved moved_step moved_settles conservation; do
  grep -q "^theorem $thm " "$conserve" || { echo "flow-complete: theorem $thm is missing"; exit 1; }
done
echo "flow-complete: $(grep -c '^  | ' "$work/step") constructors of Step carry a flow"
