#!/bin/bash
# Writes formal/vectors/loan-arith.json from the Lean reference model (Proofs/LoanArith.lean), or with --check
# compares the committed file with a fresh run. Needs `lean` on PATH (formal/run.sh puts the fork's toolchain there).
# usage: bash formal/lean/loan/gen-vectors.sh [--check]
set -euo pipefail
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/Proofs"
lean -o "$tmp/Proofs/LoanArith.olean" specs/loan_math_specs/lean/Proofs/LoanArith.lean
LEAN_PATH="$tmp" lean --run lean/loan/GenVectors.lean > "$tmp/loan-arith.json"
[ -s "$tmp/loan-arith.json" ] || { echo "loan-arith: the generator printed nothing"; exit 1; }
if [ "${1:-}" = --check ]; then
  cmp "$tmp/loan-arith.json" vectors/loan-arith.json ||
    { echo "loan-arith: vectors differ from the Lean model"; exit 1; }
  echo "loan-arith: vectors match the Lean model ($(grep -c '^    {' vectors/loan-arith.json) rows)"
else
  cp "$tmp/loan-arith.json" vectors/loan-arith.json
fi
