#!/bin/bash
# Run Picus in default and --strong mode on a tier of pieces, <jobs> containers at a time, via run-picus.sh.
# Tier membership and wall caps are read from circuits/v4/picus/run-pieces.sh (A 600 s, B 3600 s, cut 1800 s);
# `list <cap s>` takes the names after it. The r1cs must already be built by build-r1cs.sh into <r1cs dir>.
# usage: run-tier.sh <A|B|cut|list> [cap] <jobs> <memory> <r1cs dir> <verdict dir> [names...]
set -uo pipefail
HERE=$(dirname "$(readlink -f "$0")"); ROOT=${ROOT:-$(cd "$HERE/../.." && pwd)}
TIER=$1; shift
eval "$(sed -n '/^TIER_A=/,/^TIER_CUT=/p' "$ROOT/circuits/v4/picus/run-pieces.sh")"
case $TIER in A) LIST=$TIER_A; CAP=600;; B) LIST=$TIER_B; CAP=3600;; cut) LIST=$TIER_CUT; CAP=1800;;
  list) CAP=$1; shift;; *) echo "tier?"; exit 2;; esac
JOBS=$1; MEM=$2; R=$(readlink -f "$3"); V=$(readlink -f "$4"); shift 4
[ "$TIER" = list ] && LIST="$*"
for t in $LIST; do echo "$t default"; echo "$t strong"; done \
  | xargs -P "$JOBS" -L 1 sh -c "'$HERE/run-picus.sh' \"$R/\$0/\$0.r1cs\" \$0 \$1 $CAP $MEM '$V'"
