#!/bin/bash
# WAVE-P2 loan_action TEST-ONLY key ("ESSEY V4 TESTNET TEST-ONLY — NOT A CEREMONY"), one party, on a rented server:
# Groth16 setup for the 164,894-constraint circuit needs more memory than the 3 GB cap on the development server.
#   REPO=<git archive of the branch, circuits/v3 `npm ci` done> bash circuits/v4/server/p2-key.sh \
#     <loan_action.r1cs> <loan_action_js dir> <ppot_0080_18.ptau> <ptau sha256> <out dir>
# Writes to <out dir>: loan_action_final.zkey, loan_action.vkey.json, vk.move.json (Sui bytes and their blake2b256,
# the VK_LOAN_ACTION and VK_LOAN_ACTION_HASH of move/v4/loan/sources/loan_action_vk.move), la.public.<case>.json
# (gen-move-kat.mjs --want-from), proofs.json ("loan_action.<case>": {publics, proof}, the input of the
# loan_action_proof_tests generator), prove.walls.txt and SHA256SUMS. Copy back everything but the zkey's private
# toxic waste: the contribution entropy is drawn here and never logged (the contribute step runs without time -v,
# whose report prints the command line).
set -euo pipefail
R1CS=$(realpath "${1:?r1cs}")
JS=$(realpath "${2:?loan_action_js dir}")
PTAU=$(realpath "${3:?ptau}")
PTAU_SHA=${4:?ptau sha256}
OUT=$(realpath -m "${5:?out dir}")
REPO=${REPO:?REPO is the repo root}
V4=$REPO/circuits/v4
S="node --max-old-space-size=24000 $REPO/circuits/v3/node_modules/snarkjs/build/cli.cjs"
T="/usr/bin/time -v"
LABEL="ESSEY V4 TESTNET TEST-ONLY — NOT A CEREMONY"
mkdir -p "$OUT/inputs" "$OUT/w"
[ -f "$JS/package.json" ] || echo '{"type":"commonjs"}' > "$JS/package.json"

echo "$PTAU_SHA  $PTAU" | sha256sum -c - | tee "$OUT/ptau.sha256.check"
sha256sum "$R1CS" "$JS/loan_action.wasm" | tee "$OUT/circuit.sha256"
$S r1cs info "$R1CS" | tee "$OUT/r1cs.info"

$T $S groth16 setup "$R1CS" "$PTAU" "$OUT/la_0.zkey" > "$OUT/setup.log" 2>&1
$S zkey contribute "$OUT/la_0.zkey" "$OUT/loan_action_final.zkey" --name="$LABEL" \
  -e="$(head -c 32 /dev/urandom | xxd -p -c 64)" > "$OUT/contribute.log" 2>&1
rm -f "$OUT/la_0.zkey"
$S zkey verify "$R1CS" "$PTAU" "$OUT/loan_action_final.zkey" > "$OUT/zkey.verify.log" 2>&1
tail -1 "$OUT/zkey.verify.log"
$S zkey export verificationkey "$OUT/loan_action_final.zkey" "$OUT/loan_action.vkey.json"

cd "$V4"
node loan_action/gen-inputs.mjs "$OUT/inputs" > "$OUT/inputs.log"
CASES="noop open settle repay release heartbeat topup liquidate default refi_open refi_settle refi_cancel cancel
  reclaim_coll reclaim keeper_read fault pair/open pair/settle pair/repay pair/fault"
for c in $CASES; do
  n=${c/\//_}
  node "$JS/generate_witness.js" "$JS/loan_action.wasm" "$OUT/inputs/$c.json" "$OUT/w/$n.wtns"
  $T $S groth16 prove "$OUT/loan_action_final.zkey" "$OUT/w/$n.wtns" "$OUT/w/$n.proof.json" \
    "$OUT/la.public.$n.json" > "$OUT/w/$n.prove.log" 2>&1
  echo "$n $($S groth16 verify "$OUT/loan_action.vkey.json" "$OUT/la.public.$n.json" "$OUT/w/$n.proof.json" | tail -1)"
done | tee "$OUT/verify.summary"
grep -h 'Elapsed (wall clock)' "$OUT"/w/*.prove.log | sort | uniq -c > "$OUT/prove.walls.txt"

node --input-type=module -e '
  import { readFileSync, writeFileSync } from "node:fs";
  const [repo, out, cases] = process.argv.slice(1);
  const { vkOf } = await import(`${repo}/circuits/v4/joinsplit/testonly-key.mjs`);
  const { toSuiBytes } = await import(`${repo}/scripts/v3/spikes/to-sui.mjs`);
  const vkey = JSON.parse(readFileSync(`${out}/loan_action.vkey.json`, "utf8"));
  if (vkey.nPublic !== 7) throw new Error(`nPublic ${vkey.nPublic}, want 7`);
  writeFileSync(`${out}/vk.move.json`, JSON.stringify(vkOf(vkey), null, 2) + "\n");
  const proofs = {};
  for (const c of cases.split(/\s+/).filter(Boolean)) {
    const n = c.replace("/", "_");
    const pub = JSON.parse(readFileSync(`${out}/la.public.${n}.json`, "utf8"));
    const proof = JSON.parse(readFileSync(`${out}/w/${n}.proof.json`, "utf8"));
    proofs[`loan_action.${n}`] = { publics: pub, proof: toSuiBytes(vkey, proof, pub).proof };
  }
  writeFileSync(`${out}/proofs.json`, JSON.stringify(proofs, null, 2) + "\n");
' "$REPO" "$OUT" "$CASES"

rm -rf "$OUT/w"/*.wtns
(cd "$OUT" && sha256sum loan_action_final.zkey loan_action.vkey.json vk.move.json proofs.json la.public.*.json \
  > SHA256SUMS)
cat "$OUT/vk.move.json"
