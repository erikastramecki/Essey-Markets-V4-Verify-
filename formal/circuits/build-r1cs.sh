#!/bin/bash
# Compile circuits and Picus pieces with the pinned circom at --O0 (P4.2.2) into <out>/<name>/<name>.r1cs (+ .sym),
# and append "<sha256>  <name>.r1cs <constraints>" to <out>/r1cs.sha256.
# A name is a wrapper in circuits/v4/picus/<name>.circom, or one of the six whole circuits below.
# usage: ROOT=<repo checkout> build-r1cs.sh <out dir> <name>...
set -uo pipefail
ROOT=${ROOT:-$(git rev-parse --show-toplevel)}; OUT=$(readlink -f "$1"); shift
CIRCOM_SHA=f3d8d1fdbc123779b80e210c909ee941d7a1e130c70365524646b48b8b0fe9d5
[ "$(sha256sum "$(command -v circom)" | cut -d' ' -f1)" = $CIRCOM_SHA ] || { echo "circom is not $CIRCOM_SHA"; exit 2; }
SNARKJS="node $ROOT/circuits/v3/node_modules/snarkjs/build/cli.cjs"
declare -A WHOLE=(
  [membership_v4]=circuits/v4/membership/membership_v4.circom
  [deposit]=circuits/v3/deposit/deposit.circom
  [funds_read]=circuits/v3/funds_read/funds_read.circom
  [js4]=circuits/v3/joinsplit/js4.circom
  [js4c]=circuits/v4/joinsplit/js4c.circom
  [loan_action]=circuits/v4/loan_action/loan_action.circom
)
mkdir -p "$OUT"
for n in "$@"; do
  src=${WHOLE[$n]:-circuits/v4/picus/$n.circom}
  mkdir -p "$OUT/$n"
  if ! circom "$ROOT/$src" --r1cs --sym --O0 -l "$ROOT/circuits/v3/node_modules" -o "$OUT/$n" > "$OUT/$n/compile.log" 2>&1
  then echo "$n COMPILE FAIL (see $OUT/$n/compile.log)"; continue; fi
  base=$(basename "$src" .circom)
  [ "$base" = "$n" ] || { mv "$OUT/$n/$base.r1cs" "$OUT/$n/$n.r1cs"; mv "$OUT/$n/$base.sym" "$OUT/$n/$n.sym"; }
  c=$($SNARKJS r1cs info "$OUT/$n/$n.r1cs" 2>&1 | sed -n 's/.*# of Constraints: //p')
  echo "$(cd "$OUT/$n" && sha256sum "$n.r1cs") $c" | tee -a "$OUT/r1cs.sha256"
done
