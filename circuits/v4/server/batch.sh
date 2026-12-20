#!/bin/bash
# V4 loan_action server batch, one function per step of streams/X-v4w/RUNBOOK.md, run in that order.
# usage: ROOT=~/proto bash circuits/v4/server/batch.sh <step>     (ROOT = the extracted `git archive` of the worktree)
# Every key made here is a one-party dev key on a throwaway box. Copy back $ROOT/out only: no zkey, wasm, wtns, ptau.
set -uo pipefail
ROOT=${ROOT:-$HOME/proto}
V4=$ROOT/circuits/v4
O=$ROOT/out
B=$V4/build
PT18=$ROOT/ptau/ppot_0080_18.ptau
PT17=$ROOT/ptau/ppot_0080_17.ptau
S="node --max-old-space-size=24000 $ROOT/circuits/v3/node_modules/snarkjs/build/cli.cjs"
T="/usr/bin/time -v"
ACTS="noop open settle repay release heartbeat topup liquidate default refi_open refi_settle refi_cancel cancel
  reclaim_coll reclaim keeper_read fault"
# The actions the unpriced lane must carry (2026-12-06 §2), proved at the zero price: inputs/zp/<action>.json.
ZP_ACTS="noop repay release topup cancel reclaim_coll reclaim"
ZERO_PX='.pDown="0" | .pUpSpot="0" | .pUpEma="0" | .floorPub=["0","0","0"] | .expo="0"'
CAP=262144
# Measured on server 179014475, 2026-12-04 (streams/X-v4run/out/out/la.fit.txt): KDEL with the enc hash, before (W).
KDEL_BASE=152336
mkdir -p "$O" "$B"
export PATH=$ROOT/node-v22.23.5-linux-x64/bin:$HOME/.cargo/bin:$PATH

setup() {
  export DEBIAN_FRONTEND=noninteractive
  apt-get update && apt-get install -y build-essential git curl xz-utils jq time coreutils xxd tmux python3 docker.io
  cd "$ROOT"
  curl -fsSLO https://nodejs.org/dist/v22.23.5/node-v22.23.5-linux-x64.tar.xz
  curl -fsSLO https://nodejs.org/dist/v22.23.5/SHASUMS256.txt
  grep ' node-v22.23.5-linux-x64.tar.xz$' SHASUMS256.txt | sha256sum -c - || return 1
  tar -xJf node-v22.23.5-linux-x64.tar.xz
  node --version | tee "$O/node.version"
  mkdir -p "$ROOT/ptau" && cd "$ROOT/ptau"
  for p in 18 17; do curl -fSsLO "https://pse-trusted-setup-ppot.s3.eu-central-1.amazonaws.com/pot28_0080/ppot_0080_$p.ptau"; done
  printf '%s  %s\n' 9693220206afab749e3d88d4ab5fdf5d36120ea102e7e587ccea0e7a5208e711 ppot_0080_18.ptau \
    f807e065fde53f72f4bf4d57140fab85b26daa6cc95bdfec7cce93622b3a367c ppot_0080_17.ptau | sha256sum -c - \
    | tee "$O/ptau.sha256.check" || return 1
  cd "$ROOT/circuits/v3" && npm ci && ./node_modules/.bin/snarkjs --version | head -1 | tee "$O/snarkjs.version"
  curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal
  git clone https://github.com/iden3/circom.git "$ROOT/circom-src"
  git -C "$ROOT/circom-src" checkout e410b0d5cd2948a15931df0bc50d79ce56fa8c32
  (cd "$ROOT/circom-src" && "$HOME/.cargo/bin/cargo" build --release --locked) || return 1
  install -m 755 "$ROOT/circom-src/target/release/circom" "$HOME/.cargo/bin/circom"
  circom --version | tee "$O/circom.version"
  docker pull veridise/picus:v1.0.3 > "$O/picus-pull.log" 2>&1
}

compile_one() { # <source dir under circuits/v4> <out dir>
  mkdir -p "$2"
  $T circom "$1/loan_action.circom" --r1cs --wasm --sym -l ../v3/node_modules -o "$2" > "$2/compile.log" 2>&1 || return 1
  echo '{"type":"commonjs"}' > "$2/loan_action_js/package.json"
  $S r1cs info "$2/loan_action.r1cs" > "$2/r1cs.info" 2>&1
}

constraints_of() { grep -E '# of Constraints' "$1/r1cs.info" | sed 's/.*: //'; }

compile() {
  cd "$V4"
  compile_one loan_action "$B/la" || { echo "COMPILE FAIL: source defect, see $B/la/compile.log"; return 1; }
  cp "$B/la/compile.log" "$O/la.compile.log"
  cp "$B/la/r1cs.info" "$O/la.r1cs.info"
  sha256sum "$B/la/loan_action.r1cs" > "$O/la.r1cs.sha256"
  mkdir -p "$B/inspect"
  circom loan_action/loan_action.circom --inspect -l ../v3/node_modules -o "$B/inspect" > "$O/la.inspect.log" 2>&1
  local n; n=$(constraints_of "$B/la")
  echo "total $n, cap $CAP, share $(( n * 1000 / CAP ))/1000, (W) vs KDEL base $KDEL_BASE: $(( n - KDEL_BASE ))" \
    | tee "$O/la.fit.txt"
  if [ $((n + 7)) -ge $CAP ]; then echo "STOP: $n + 7 >= 2^18; bring the numbers to the reviewer" | tee -a "$O/la.fit.txt"; return 3; fi
}

inputs() {
  cd "$V4"
  node loan_action/gen-inputs.mjs "$B/inputs" > "$O/la.inputs.log" 2>&1 || return 1
  ls "$B/inputs"/*.json | wc -l | tee "$O/la.inputs.count"
  sha256sum "$B"/inputs/*.json "$B"/inputs/neg/*.json "$B"/inputs/zp/*.json > "$O/la.inputs.sha256"
}

witness_of() { # <wasm dir> <input> <wtns> <log>
  node "$1/loan_action_js/generate_witness.js" "$1/loan_action_js/loan_action.wasm" "$2" "$3" > "$4" 2>&1
}

witnesses() {
  cd "$V4"
  for a in $ACTS; do
    $T node "$B/la/loan_action_js/generate_witness.js" "$B/la/loan_action_js/loan_action.wasm" "$B/inputs/$a.json" \
      "$B/la/$a.wtns" > "$O/la.witness.$a.log" 2>&1 && echo "$a OK" || echo "$a FAIL"
    $S wtns check "$B/la/loan_action.r1cs" "$B/la/$a.wtns" >> "$O/la.wtnscheck.log" 2>&1
  done | tee "$O/la.witness.summary"
  for a in $ZP_ACTS; do
    witness_of "$B/la" "$B/inputs/zp/$a.json" "$B/la/zp.$a.wtns" "$O/la.witness.zp.$a.log" && echo "zp.$a OK" \
      || echo "zp.$a FAIL"
  done | tee -a "$O/la.witness.summary"
}

# A refusal must be at the named line ("Error in template LoanAction_<n> line: N"); any other line is a FAIL.
check() { # <input> <name> <want line> <wasm dir> <log prefix>
  local log="$O/$5.$2.log"
  if witness_of "$4" "$1" "$B/neg.wtns" "$log"; then echo "$2 PASS (accepted)"; return; fi
  local got; got=$(grep -o 'Error in template LoanAction_[0-9]* line: [0-9]*' "$log" | head -1 | grep -o '[0-9]*$')
  [ "$got" = "$3" ] && echo "$2 refused at :$got" || echo "$2 refused at :$got, WANT :$3 (FAIL)"
}

neg() { # <action> <jq edit> <name> <want line> [wasm dir] [log prefix]
  jq "$2" "$B/inputs/$1.json" > "$B/neg.$3.json" && check "$B/neg.$3.json" "$3" "$4" "${5:-$B/la}" "${6:-la.neg}"
}

negatives() {
  cd "$V4"
  {
    neg settle '.act="3"' N1 420
    neg settle '.act="18"' N2 225
    neg keeper_read '.relayerField="2222"' N3 942
    neg noop '.relayerField="479088691650462442938724"' N4 942
    neg heartbeat '.hbK="2"' N5 636
    neg open '.kWin="2"' N6 881
    neg noop '.e3="0"' N7 1029
    neg settle '.kX="0" | .kY="1"' N8 1029
    neg reclaim '.authSk="1"' N9 555
    neg settle '.authSk="1"' N10 440
    check "$B/inputs/neg/N11.json" N11 422 "$B/la" la.neg
    neg repay '.cAmt="8000000"' N12 781
    check "$B/inputs/neg/N13.json" N13 676 "$B/la" la.neg
    check "$B/inputs/neg/N14.json" N14 691 "$B/la" la.neg
    neg refi_settle '.act="2"' N15 418
    neg topup '.addAmt="100000000001"' N16 781
    neg noop '.act="17"' N17 225
    neg release '.act="99"' N18 225
    neg refi_open '.owed="1"' N19 459
    neg refi_cancel '.collBlind="1"' N20 450
    neg fault '.collAmt="2000000000001"' N24 450
    check "$B/inputs/neg/N25.json" N25 440 "$B/la" la.neg
    neg heartbeat '.authSk="2"' N26 440
    neg topup '.authSk="2"' N27 440
    neg open "$ZERO_PX" N28 276
    neg settle "$ZERO_PX" N29 276
    neg refi_settle "$ZERO_PX" N30 276
    neg liquidate "$ZERO_PX" N31 276
    neg default "$ZERO_PX" N32 276
    neg heartbeat "$ZERO_PX" N33 276
    neg keeper_read "$ZERO_PX" N34 276
    neg refi_open "$ZERO_PX" N35 276
    neg refi_cancel "$ZERO_PX" N36 276
    # HIGH-1: the settle's offer locked under V3's `lock_field` is not a V4 lock.
    check "$B/inputs/neg/N37.json" N37 555 "$B/la" la.neg
    # LockV4: the same opening as a V3 Lock5 leaf under the V4 field is not a V4 lock (settle, refi_settle, reclaim).
    check "$B/inputs/neg/N38.json" N38 555 "$B/la" la.neg
    check "$B/inputs/neg/N39.json" N39 555 "$B/la" la.neg
    check "$B/inputs/neg/N40.json" N40 555 "$B/la" la.neg
    # P2.1: FAULT's old leaf must be in the fault tree; P2.2: the direction is a bit (loan_action/checks.mjs F1, D5).
    neg fault '.faultRoot="0"' N41 386
    neg settle '.dir="2"' N42 837
  } | tee "$O/la.neg.summary"
}

# The deployed V3 circuits (sources unchanged, circuits/v3/manifest.testnet-dev.json) refuse a V4 lock at their root
# line, and accept the same opening as a V3 Lock5 leaf. Inputs: loan_action/gen-v3-negs.mjs.
v3negs() {
  cd "$ROOT/circuits/v3" && mkdir -p build/v3n
  node "$V4/loan_action/gen-v3-negs.mjs" build/v3n/inputs > "$O/v3n.inputs.log" 2>&1 || return 1
  {
    v3neg sale_settle/sale_settle.circom sale_settle SaleSettle 83
    v3neg reclaim/reclaim.circom reclaim Reclaim 84
  } | tee "$O/v3n.summary"
}

v3neg() { # <entry> <name> <template> <want line>
  local d=build/v3n/$2 log
  circom "$1" --wasm -l node_modules -o "$d" > "$O/v3n.$2.compile.log" 2>&1 || { echo "$2 COMPILE FAIL"; return; }
  echo '{"type":"commonjs"}' > "$d/$2_js/package.json"
  for kind in control v4lock; do
    log="$O/v3n.$2.$kind.log"
    if node "$d/$2_js/generate_witness.js" "$d/$2_js/$2.wasm" "build/v3n/inputs/$2.$kind.json" "$d/w.wtns" > "$log" 2>&1
    then echo "$2.$kind accepted"
    else echo "$2.$kind refused at :$(grep -o "Error in template $3_[0-9]* line: [0-9]*" "$log" | head -1 | grep -o '[0-9]*$')"
    fi
  done
  echo "$2 want: control accepted, v4lock refused at :$4"
}

# 2026-12-05-B §3.2 condition 1 on the membership_v4 lane, isolated: test/range64_lane.circom holds
# membership_v4.circom's expiry/horizon lines verbatim (checked by the coordinator before shipping, RUNBOOK §5b).
range64() {
  cd "$V4/test"
  circom range64_lane.circom --r1cs --wasm -l ../../v3/node_modules -o "$B/r64" > "$O/r64.compile.log" 2>&1 || return 1
  echo '{"type":"commonjs"}' > "$B/r64/range64_lane_js/package.json"
  local h=1796860800000
  {
    r64 "expiry=2^64" "$h" 18446744073709551616 "refused in Num2Bits"
    r64 "horizon=expiry" "$h" "$h" "refused in Range64Lane line: 21"
    r64 "expiry=horizon+1" "$h" $((h + 1)) accepted
  } | tee "$O/r64.summary"
}

r64() { # <name> <horizon_ms> <expiry> <want>
  printf '{"horizon_ms":"%s","expiry":"%s"}' "$2" "$3" > "$B/r64/in.json"
  local log="$O/r64.$(echo "$1" | tr -c 'a-z0-9' _).log" got=accepted
  node "$B/r64/range64_lane_js/generate_witness.js" "$B/r64/range64_lane_js/range64_lane.wasm" "$B/r64/in.json" \
    "$B/r64/w.wtns" > "$log" 2>&1 || got="refused in $(grep -o 'template [A-Za-z0-9_]* line: [0-9]*' "$log" | head -1)"
  echo "$1 $got (want $4)"
}

prove() {
  cd "$V4"
  $T $S groth16 setup "$B/la/loan_action.r1cs" "$PT18" "$B/la/la_0.zkey" > "$O/la.setup.log" 2>&1 || return 1
  $S zkey contribute "$B/la/la_0.zkey" "$B/la/la_1.zkey" --name=dev -e="$(head -c 32 /dev/urandom | xxd -p -c 64)" \
    > "$O/la.contribute.log" 2>&1 || return 1
  $S zkey export verificationkey "$B/la/la_1.zkey" "$B/la/vk.json"
  for a in refi_settle settle repay open liquidate noop; do for i in 1 2 3 4 5; do
    $T $S groth16 prove "$B/la/la_1.zkey" "$B/la/$a.wtns" "$B/la/$a.proof.json" "$B/la/$a.public.json" \
      > "$O/la.prove.$a.$i.log" 2>&1
  done; done
  for a in $ACTS; do
    [ -f "$B/la/$a.proof.json" ] || $T $S groth16 prove "$B/la/la_1.zkey" "$B/la/$a.wtns" "$B/la/$a.proof.json" \
      "$B/la/$a.public.json" > "$O/la.prove.$a.1.log" 2>&1
    echo "$a $($S groth16 verify "$B/la/vk.json" "$B/la/$a.public.json" "$B/la/$a.proof.json" 2>&1 | tail -1)"
    cp "$B/la/$a.public.json" "$O/la.public.$a.json"
  done | tee "$O/la.verify.summary"
  grep -h 'Elapsed (wall clock)' "$O"/la.prove.*.log | sort | uniq -c > "$O/la.prove.walls.txt"
}

crosscheck() {
  cd "$V4"
  node loan_action/ref.mjs "$B/inputs" "$O" > "$O/la.crosscheck.txt" 2>&1
  echo "exit=$?" >> "$O/la.crosscheck.txt"
  tail -2 "$O/la.crosscheck.txt"
}

# The seven publics of a witness: wires 1..7 (six outputs, then stRoot), the order of la.public.<action>.json.
publics_of() { # <wtns> <out json>
  $S wtns export json "$1" "$1.json" > /dev/null 2>&1
  node -e 'const w = require(process.argv[1]); console.log(JSON.stringify(w.slice(1, 8)))' "$1.json" > "$2"
}

# N21: a settle proved to another keeper point (Base8) is a valid witness, but its hCtx is not the one Move builds over
# the pinned point, so the entry refuses it. Want: settle hCtx=MISMATCH and nothing else.
keeper_pin() { keeper_pin_run 2>&1 | tee "$O/la.n21.txt"; }

keeper_pin_run() {
  cd "$V4"
  jq '.kX="5299619240641551281634865583518297030282874472190772894086521144482721001553"
    | .kY="16950150798460657717958625567821834550301663161624707787222815936182638968203"' \
    "$B/inputs/settle.json" > "$B/n21.json"
  witness_of "$B/la" "$B/n21.json" "$B/n21.wtns" "$O/la.n21.witness.log" || { echo "N21 witness FAIL"; return 1; }
  publics_of "$B/n21.wtns" "$B/n21.public.json"
  publics_of "$B/la/noop.wtns" "$B/noop.public.json"
  cmp -s <(tr -d ' \n' < "$B/noop.public.json") <(tr -d ' \n' < "$O/la.public.noop.json") \
    && echo "wtns export order matches la.public.noop.json" || echo "wtns export order DIFFERS: check publics_of"
  node --input-type=module -e '
    import { readFileSync } from "node:fs";
    const { PUBLICS, publicsOf } = await import(process.argv[1] + "/loan_action/ref.mjs");
    const got = JSON.parse(readFileSync(process.argv[3], "utf8"));
    const { publics } = await publicsOf(JSON.parse(readFileSync(process.argv[2], "utf8")));
    console.log("N21 " + PUBLICS.map((k, i) => `${k}=${publics[k].toString() === got[i] ? "ok" : "MISMATCH"}`).join(" "));
  ' "$V4" "$B/inputs/settle.json" "$B/n21.public.json"
}

patched() { # <seed> <python edit>: circuits/v4/mut_<seed>/loan_action.circom, includes resolve as in loan_action/
  mkdir -p "$V4/mut_$1"
  python3 - "$V4/loan_action/loan_action.circom" "$V4/mut_$1/loan_action.circom" <<< "$2" || return 1
  diff -u "$V4/loan_action/loan_action.circom" "$V4/mut_$1/loan_action.circom" > "$O/mut.$1.diff" || true
}

patched_lock() { # <seed> <python edit>: also a mutant lib/lock_v4.circom, included from mut_<seed>/
  mkdir -p "$V4/mut_$1"
  python3 - "$V4/lib/lock_v4.circom" "$V4/mut_$1/lock_v4.circom" <<< "$2" || return 1
  python3 - "$V4/mut_$1/loan_action.circom" <<< '
import sys; p = sys.argv[1]; s = open(p).read(); old = "include \"../lib/lock_v4.circom\";\n"
assert s.count(old) == 1, "lock include anchor"; open(p, "w").write(s.replace(old, "include \"lock_v4.circom\";\n"))' \
    || return 1
  diff -u "$V4/lib/lock_v4.circom" "$V4/mut_$1/lock_v4.circom" >> "$O/mut.$1.diff" || true
}

LOCK_TAG_BACK='
import sys; src, dst = sys.argv[1:]; s = open(src).read()
for old, new in (("include \"domains_v4.circom\";\n", "include \"../lib/domains_v4.circom\";\n"),
                 ("    pk.inputs[0] <== DOM_V4LOCK();\n", "    pk.inputs[0] <== DOM_LOCK();\n")):
    assert s.count(old) == 1, "KL anchor: " + old
    s = s.replace(old, new)
open(dst, "w").write(s)'
ROUND_TAG_BACK='
import sys; src, dst = sys.argv[1:]; s = open(src).read(); old = "    lf.inputs[0] <== DOM_V4ROUND();\n"
assert s.count(old) == 1, "KR anchor"; open(dst, "w").write(s.replace(old, "    lf.inputs[0] <== DOM_ROUND();\n"))'

# Each separation tag closes X1 (N37, a V3 lock) alone: KR reverts only DOM_V4ROUND, KL only DOM_V4LOCK; KRL reverts
# both and must accept N37, so the refusals under KR and KL are the remaining tag's.
lock_tags() {
  cd "$V4"
  patched KR "$ROUND_TAG_BACK" || return 1
  patched KL 'import sys, shutil; shutil.copy(sys.argv[1], sys.argv[2])' && patched_lock KL "$LOCK_TAG_BACK" || return 1
  patched KRL "$ROUND_TAG_BACK" && patched_lock KRL "$LOCK_TAG_BACK" || return 1
  for m in KR KL KRL; do compile_one "mut_$m" "$B/mut/$m" || { echo "MUTANT $m COMPILE FAIL"; return 1; }; done
  {
    echo "want: KR and KL refuse N37 at :555, KRL accepts it"
    for m in KR KL KRL; do check "$B/inputs/neg/N37.json" "N37@$m" 555 "$B/mut/$m" mut.$m.neg; done
  } 2>&1 | tee "$O/mut.locktags.summary"
}

# F3 (c): seed S1 deletes `selSum === 1`; seed S3 drops `act` from mask m1. Each must be caught.
mutants() {
  cd "$V4"
  patched S1 '
import sys; src, dst = sys.argv[1:]; s = open(src).read(); old = "    selSum === 1;\n"
assert s.count(old) == 1, "S1 anchor"; open(dst, "w").write(s.replace(old, ""))' || return 1
  patched S3 '
import sys; src, dst = sys.argv[1:]; s = open(src).read()
old = "    component m1 = Poseidon(4);\n    m1.inputs[0] <== DOM_V4MASK();\n    m1.inputs[1] <== act;\n    m1.inputs[2] <== d1.Sx;\n    m1.inputs[3] <== 1;\n"
new = "    component m1 = Poseidon(3);\n    m1.inputs[0] <== DOM_V4MASK();\n    m1.inputs[1] <== d1.Sx;\n    m1.inputs[2] <== 1;\n"
assert s.count(old) == 1, "S3 anchor"; open(dst, "w").write(s.replace(old, new))' || return 1
  patched Z1 '
import sys; src, dst = sys.argv[1:]; s = open(src).read(); old = "    needsPrice * noPrice.out === 0;\n"
assert s.count(old) == 1, "Z1 anchor"; open(dst, "w").write(s.replace(old, ""))' || return 1
  compile_one mut_S1 "$B/mut/S1" && compile_one mut_S3 "$B/mut/S3" && compile_one mut_Z1 "$B/mut/Z1" \
    || { echo "MUTANT COMPILE FAIL"; return 1; }
  {
    echo "S1 (want: N2, N17, N18 accepted by the mutant, so the real circuit's refusals catch it)"
    neg settle '.act="18"' N2 225 "$B/mut/S1" mut.S1.neg
    neg noop '.act="17"' N17 225 "$B/mut/S1" mut.S1.neg
    neg release '.act="99"' N18 225 "$B/mut/S1" mut.S1.neg
    echo "Z1 (want: N28-N36 each refused at a later line or accepted by the mutant, none at :276)"
    for n in "open N28" "settle N29" "refi_settle N30" "liquidate N31" "default N32" "heartbeat N33" \
      "keeper_read N34" "refi_open N35" "refi_cancel N36"; do
      set -- $n; neg "$1" "$ZERO_PX" "$2" 276 "$B/mut/Z1" mut.Z1.neg
    done
    echo "S3 (want: exactly settle hDel=MISMATCH and refi_settle hDel=MISMATCH, exit=1)"
    mkdir -p "$O/mut-S3"
    for a in $ACTS; do
      witness_of "$B/mut/S3" "$B/inputs/$a.json" "$B/mut/S3/$a.wtns" "$O/mut.S3.witness.$a.log" || echo "$a FAIL"
      publics_of "$B/mut/S3/$a.wtns" "$O/mut-S3/la.public.$a.json"
    done
    node loan_action/ref.mjs "$B/inputs" "$O/mut-S3" | grep -E 'MISMATCH|mismatches'; echo "exit=${PIPESTATUS[0]}"
  } 2>&1 | tee "$O/mut.summary"
}

# Item 14 proxy: the state nullifier keyed by a second secret, so a reader holding stKey cannot see the spend. Compile
# only; the constraint delta against compile() is the measured cost.
sale_end_proxy() {
  cd "$V4"
  patched H14 '
import sys; src, dst = sys.argv[1:]; s = open(src).read()
a = "    signal input stKeyNew;\n"; b = "    signal nullKeyA <== hasOld * stKey;\n"
assert s.count(a) == 1 and s.count(b) == 1, "item-14 anchors"
s = s.replace(a, a + "    signal input nullSecret;\n")
s = s.replace(b, "    component nk = Poseidon(3);\n    nk.inputs[0] <== DOM_STNULL();\n    nk.inputs[1] <== stKey;\n    nk.inputs[2] <== nullSecret;\n    signal nullKeyA <== hasOld * nk.out;\n")
open(dst, "w").write(s)' || return 1
  compile_one mut_H14 "$B/mut/H14" || { echo "PROXY COMPILE FAIL"; return 1; }
  echo "base $(constraints_of "$B/la") hidden-end proxy $(constraints_of "$B/mut/H14")" | tee "$O/item14.counts.txt"
}

# 2026-12-05 §3 item 1: the enc hash's share of the one total. ENC0 drops extHash from hCtx (Poseidon12 to 11);
# compile() minus ENC0 is what binding every ciphertext costs in the circuit. Compile only.
enc_cost() {
  cd "$V4"
  patched ENC0 '
import sys; src, dst = sys.argv[1:]; s = open(src).read()
old = ("    component hc2 = Poseidon(12);\n", "    hc2.inputs[5] <== extHash;\n    hc2.inputs[6] <== relayerField;\n    hc2.inputs[7] <== kX;\n    hc2.inputs[8] <== kY;\n    hc2.inputs[9] <== hk3.out;\n    hc2.inputs[10] <== faultRoot;\n    hc2.inputs[11] <== AGENT_LIMITS_DIGEST_ON_HOLD();\n")
new = ("    component hc2 = Poseidon(11);\n", "    hc2.inputs[5] <== relayerField;\n    hc2.inputs[6] <== kX;\n    hc2.inputs[7] <== kY;\n    hc2.inputs[8] <== hk3.out;\n    hc2.inputs[9] <== faultRoot;\n    hc2.inputs[10] <== AGENT_LIMITS_DIGEST_ON_HOLD();\n")
for o, n in zip(old, new):
    assert s.count(o) == 1, "ENC0 anchor: " + o
    s = s.replace(o, n)
open(dst, "w").write(s)' || return 1
  compile_one mut_ENC0 "$B/mut/ENC0" || { echo "ENC0 COMPILE FAIL"; return 1; }
  local n e; n=$(constraints_of "$B/la"); e=$(constraints_of "$B/mut/ENC0")
  echo "total $n, without enc hash $e, enc hash $(( n - e )), (W) vs KDEL base $KDEL_BASE: $(( n - KDEL_BASE ))" \
    | tee "$O/w.counts.txt"
}

refi_baseline() {
  cd "$ROOT/circuits/v3" && mkdir -p build/refi
  $T circom loan_refi/loan_refi.circom --r1cs --wasm -l node_modules -o build/refi > "$O/refi.compile.log" 2>&1 || return 1
  $S r1cs info build/refi/loan_refi.r1cs > "$O/refi.r1cs.info" 2>&1
  jq '.cases.flat_fee.input' loan_refi/fixtures.json > build/refi/input.json
  echo '{"type":"commonjs"}' > build/refi/loan_refi_js/package.json
  node build/refi/loan_refi_js/generate_witness.js build/refi/loan_refi_js/loan_refi.wasm build/refi/input.json \
    build/refi/refi.wtns > "$O/refi.witness.log" 2>&1 || return 1
  $T $S groth16 setup build/refi/loan_refi.r1cs "$PT17" build/refi/refi_dev.zkey > "$O/refi.setup.log" 2>&1 || return 1
  for i in 1 2 3 4 5; do
    $T $S groth16 prove build/refi/refi_dev.zkey build/refi/refi.wtns build/refi/p$i.json build/refi/pub$i.json \
      > "$O/refi.prove$i.log" 2>&1
  done
  grep -h 'Elapsed (wall clock)' "$O"/refi.prove*.log | tee "$O/refi.prove.walls.txt"
}

# WAVE-P2: every loan_action check (one-market, pair, zero price, negatives, P2 input mutants) on the compiled circuit,
# then each circuit mutant of loan_action/mutants.mjs. One compile at a time.
p2mutants() {
  cd "$ROOT" && CIRCOM=$(command -v circom) LA_MUT_SCRATCH="$B/p2mut" node circuits/v4/loan_action/mutants.run.mjs \
    2>&1 | tee "$O/p2mut.summary"
}

# WAVE-P2 TEST-ONLY key after compile: zkey, vkey, Move VK bytes and proof fixtures in $ROOT/p2key, outside $O so
# collect keeps the zkey out of out.tgz; copy $ROOT/p2key back on its own.
p2key() {
  REPO=$ROOT bash "$V4/server/p2-key.sh" "$B/la/loan_action.r1cs" "$B/la/loan_action_js" "$PT18" \
    9693220206afab749e3d88d4ab5fdf5d36120ea102e7e587ccea0e7a5208e711 "$ROOT/p2key"
}

picus() {
  ROOT=$ROOT bash "$V4/picus/run-pieces.sh" A 6
  ROOT=$ROOT bash "$V4/picus/run-pieces.sh" cut 2
  ROOT=$ROOT bash "$V4/picus/run-pieces.sh" B 6
}

collect() {
  find "$O" -type f \( -name '*.zkey' -o -name '*.wtns' -o -name '*.wasm' -o -name '*.ptau' -o -name '*.r1cs' \) -print -delete
  tar -C "$ROOT" -czf "$ROOT/out.tgz" out && ls -l "$ROOT/out.tgz" && sha256sum "$ROOT/out.tgz"
}

"${1:?step: setup compile enc_cost inputs witnesses negatives v3negs range64 prove crosscheck keeper_pin mutants lock_tags sale_end_proxy refi_baseline p2mutants p2key picus collect}"
