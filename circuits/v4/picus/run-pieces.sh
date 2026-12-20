#!/bin/bash
# Picus per-template pieces of loan_action (glue argument: streams X-v4batch/ARG-GLUE.md). Server only. Needs: the
# worktree archive at $ROOT (default ~/proto) with circuits/v3 `npm ci` done, docker image veridise/picus:v1.0.3.
# usage: bash run-pieces.sh <tier: A|B|cut|all> [parallel jobs, default 6]
set -uo pipefail
TIER=${1:?}; JOBS=${2:-6}; ROOT=${ROOT:-$HOME/proto}
R=$ROOT/picus/r1cs; O=$ROOT/out/picus
mkdir -p $R $O && chmod 777 $R
SNARKJS="node $ROOT/circuits/v3/node_modules/snarkjs/build/cli.cjs"
TIER_A="poseidon1 poseidon2 poseidon3 poseidon4 poseidon5 poseidon6 poseidon7 poseidon8 poseidon9 poseidon10 poseidon12
  poseidon14 poseidon16 poseidonex16 poseidonex5 merkle20 note notepk padleaf dummynull lock5 lockv4 colllock termsrest termsouter
  stround stcover stcfg stleaf outblind0 outblind1 joinsplit2 isequal iszero lt14 lt64 le64 le65 n2b32 n2b55 n2b253 interest
  valueat collfor overline min184 deadline ratesum capid capparams capstate capnul capstep capct joinsplitc"
TIER_B="babydbl babyadd e2m m2e mdouble maddsafe bitmulsafe babypbk segmul105 segmul148 escmulsafe253 ecdh feeflat"
TIER_CUT="ecdh_cut feeflat_cut"
case $TIER in A) LIST=$TIER_A; LIM=600;; B) LIST=$TIER_B; LIM=3600;; cut) LIST=$TIER_CUT; LIM=1800;;
  all) LIST="$TIER_A $TIER_CUT $TIER_B"; LIM=3600;; *) echo "tier?"; exit 2;; esac
docker run --rm veridise/picus:v1.0.3 bash -c 'cd /Picus && ./run-picus --help' > $O/help.txt 2>&1
# --precondition takes a json whose format help.txt does not give: keep the code that reads it for the next round.
docker run --rm veridise/picus:v1.0.3 bash -c 'cd /Picus && grep -rn -i -A12 precondition --include=*.rkt . | head -300' \
  > $O/precondition-source.txt 2>&1
cd $ROOT/circuits/v4/picus
for t in $LIST; do
  ( circom $t.circom --r1cs --sym --O0 -l ../../v3/node_modules -o $R ) > $O/compile.$t.log 2>&1 || echo "$t COMPILE FAIL"
  echo "$t $($SNARKJS r1cs info $R/$t.r1cs 2>&1 | grep -E '# of Constraints' | sed 's/.*: //')"
done | tee $O/counts.$TIER.txt
# The limit is held on the container: `docker wait` runs under `timeout`, and on expiry the container is killed. The
# old form timed the docker client, and maddsafe and bitmulsafe ran past 3600 s on server 179014475.
one() { t=$1; mode=$2; lim=$3; name=pv4-$t-$mode; t0=$(date +%s); rc=
  docker rm -f $name > /dev/null 2>&1
  echo "start $(date -u +%FT%TZ) $t $mode limit=${lim}s" > $O/$t.$mode.log
  docker run -d --name $name --memory=4g -v $R:/r1cs veridise/picus:v1.0.3 \
    bash -c "cd /Picus && ./run-picus --solver cvc5 --timeout 5000 $( [ $mode = strong ] && echo --strong ) /r1cs/$t.r1cs" \
    >> $O/$t.$mode.log 2>&1
  rc=$(timeout $lim docker wait $name) || { docker kill $name > /dev/null 2>&1; rc="TIMEOUT after ${lim}s, killed"; }
  { docker logs $name 2>&1; echo "exit=$rc wall=$(( $(date +%s) - t0 ))s end $(date -u +%FT%TZ)"; } >> $O/$t.$mode.log
  docker rm -f $name > /dev/null 2>&1
  # The first line names the piece (maddsafe, bitmulsafe), so the verdict is read from the lines after it.
  local v; v=$(tail -n +2 $O/$t.$mode.log | grep -m1 -E 'properly constrained|underconstrained|Cannot determine|unknown' \
    || echo NO-VERDICT)
  case $rc in TIMEOUT*) v="TIMEOUT after ${lim}s, no verdict";; esac
  printf '%s\t%s\t%s\n' $t $mode "$v"; }
export -f one; export R O
for t in $LIST; do echo "$t default $LIM"; echo "$t strong $LIM"; done \
  | xargs -P $JOBS -L 1 bash -c 'one $0 $1 $2' | tee $O/verdicts.$TIER.tsv
