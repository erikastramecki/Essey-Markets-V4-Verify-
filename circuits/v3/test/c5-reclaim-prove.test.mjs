// kit.prove is fixed at a 2^12 ptau. The Z1 Reclaim (a depth-20 path added) is estimated above 2^15,
// so this file runs the same TESTNET-DEV setup steps against ensurePtau(16).

import { spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";
import assert from "node:assert/strict";
import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { NOW_S, PUBLICS, reclaimInput, reclaimRow } from "../reclaim/reclaim-ref.mjs";
import { BUILD, CIR, compile, ensurePtau, ser, verifyProof, writeText } from "./kit.mjs";

const SNARKJS = join(CIR, "node_modules/.bin/snarkjs");

function snarkjs(...args) {
  const r = spawnSync(SNARKJS, args, { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 });
  assert.equal(r.status, 0, `snarkjs ${args.slice(0, 2).join(" ")}\n${r.stdout}\n${r.stderr}`.slice(-2000));
}

test(
  "C5 Reclaim: a dev Groth16 proof verifies with 5 public inputs, and a tampered one does not",
  { timeout: 900_000 },
  async () => {
    const C = await loadCrypto();
    const built = compile(join(CIR, "reclaim/reclaim.circom"), join(BUILD, "reclaim-prove"));
    const ptau = await ensurePtau(16);
    const at = (name) => join(built.dir, name);
    snarkjs("groth16", "setup", built.r1cs, ptau, at("setup_0000.zkey"));
    snarkjs(
      "zkey",
      "contribute",
      at("setup_0000.zkey"),
      at("final.zkey"),
      "--name=local-dev",
      "-e=essey-v3-testnet-dev",
    );
    snarkjs("zkey", "export", "verificationkey", at("final.zkey"), at("verification_key.json"));
    const vkey = JSON.parse(readFileSync(at("verification_key.json"), "utf8"));
    assert.equal(vkey.nPublic, 5);
    assert.ok(vkey.nPublic <= 8);

    const input = reclaimInput(C, {
      unlockS: NOW_S + 15n,
      bps: 1n,
      feeMin: 25n,
      feeMax: 25n,
      amount: 400n,
      index: 3,
      others: [1n, 2n, 3n],
      relayerFee: 3n,
    });
    const row = reclaimRow(C, input);
    writeText(at("prove-input.json"), JSON.stringify(ser(input)));
    snarkjs(
      "groth16",
      "fullprove",
      at("prove-input.json"),
      built.wasm,
      at("final.zkey"),
      at("proof.json"),
      at("public.json"),
    );
    const publicSignals = JSON.parse(readFileSync(at("public.json"), "utf8"));
    assert.deepEqual(
      publicSignals.map(BigInt),
      PUBLICS.map((p) => row[p]),
    );
    assert.equal(verifyProof(at("verification_key.json"), at("public.json"), at("proof.json")), true);

    for (let i = 0; i < 5; i++) {
      const tampered = [...publicSignals];
      tampered[i] = (BigInt(tampered[i]) + 1n).toString();
      writeText(at("public-tampered.json"), JSON.stringify(tampered));
      assert.equal(
        verifyProof(at("verification_key.json"), at("public-tampered.json"), at("proof.json")),
        false,
        PUBLICS[i],
      );
    }
  },
);
