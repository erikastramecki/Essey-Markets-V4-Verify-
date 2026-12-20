// Shared by test/a10-loan-settle-prove.test.mjs, test/a12-loan-refi-prove.test.mjs and test/hdiv-loan-settle.test.mjs.

import { existsSync, readFileSync, rmSync, statSync } from "node:fs";
import { join } from "node:path";
import { snarkjs } from "../joinsplit/harness.mjs";
import { CIR, ensurePtau, ser, verifyProof, writeText } from "../test/kit.mjs";

export const MAIN = join(CIR, "loan_settle/loan_settle.circom");

// Over 2^16 constraints. TESTNET-DEV single-party setup, not a ceremony.
export async function prove17(built, input) {
  const ptau = await ensurePtau(17);
  const at = (name) => join(built.dir, name);
  const zkey = at("final.zkey");
  if (existsSync(zkey) && statSync(zkey).mtimeMs < statSync(built.r1cs).mtimeMs) rmSync(zkey);
  if (!existsSync(zkey)) {
    snarkjs(["groth16", "setup", built.r1cs, ptau, at("setup_0000.zkey")]);
    snarkjs([
      "zkey",
      "contribute",
      at("setup_0000.zkey"),
      zkey,
      "--name=local-dev",
      "-e=essey-v3-testnet-dev",
    ]);
    snarkjs(["zkey", "export", "verificationkey", zkey, at("verification_key.json")]);
  }
  writeText(at("prove-input.json"), JSON.stringify(ser(input)));
  snarkjs([
    "groth16",
    "fullprove",
    at("prove-input.json"),
    built.wasm,
    zkey,
    at("proof.json"),
    at("public.json"),
  ]);
  const verifyWith = (signals) => {
    writeText(at("public-try.json"), JSON.stringify(ser(signals)));
    return verifyProof(at("verification_key.json"), at("public-try.json"), at("proof.json"));
  };
  return {
    publicSignals: JSON.parse(readFileSync(at("public.json"), "utf8")).map(BigInt),
    nPublic: JSON.parse(readFileSync(at("verification_key.json"), "utf8")).nPublic,
    verifyWith,
  };
}
