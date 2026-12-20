// Shared by test/a07-js4.test.mjs and test/a07-dep.test.mjs.

import { spawnSync } from "node:child_process";
import { existsSync, readFileSync, rmSync, statSync, writeFileSync } from "node:fs";
import { basename, dirname, join } from "node:path";
import { BUILD, CIR, REPO, compile, ensurePtau, ser, verifyProof, writeText } from "../test/kit.mjs";

const SNARKJS = join(CIR, "node_modules/.bin/snarkjs");
// JS4 is about 44k constraints and DEP about 12k. kit.prove is fixed at 2^12.
const PTAU_POWER = 16;

export function fixtureDoc(circuit, kind, publicOrder, cases) {
  return ser({ circuit, verifier_kind: kind, public_order: publicOrder, cases });
}

export function loadFixtures(file) {
  return JSON.parse(readFileSync(file, "utf8"));
}

export function snarkjs(args) {
  const r = spawnSync(SNARKJS, args, { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 });
  if (r.status !== 0)
    throw new Error(`snarkjs ${args.slice(0, 2).join(" ")}\n${r.stdout}\n${r.stderr}`.slice(-4000));
}

// TESTNET-DEV single-party setup, same entropy string as kit.prove. Not a ceremony.
export async function proveBig(built, input) {
  const ptau = await ensurePtau(PTAU_POWER);
  const zkey0 = join(built.dir, "setup_0000.zkey");
  const zkey = join(built.dir, "final.zkey");
  const vkeyPath = join(built.dir, "verification_key.json");
  const stale = existsSync(zkey) && statSync(zkey).mtimeMs < statSync(built.r1cs).mtimeMs;
  if (stale || !existsSync(zkey)) {
    rmSync(zkey, { force: true });
    snarkjs(["groth16", "setup", built.r1cs, ptau, zkey0]);
    snarkjs(["zkey", "contribute", zkey0, zkey, "--name=local-dev", "-e=essey-v3-testnet-dev"]);
    snarkjs(["zkey", "export", "verificationkey", zkey, vkeyPath]);
  }
  const inputPath = join(built.dir, "prove-input.json");
  const proofPath = join(built.dir, "proof.json");
  const publicPath = join(built.dir, "public.json");
  writeFileSync(inputPath, JSON.stringify(ser(input)));
  snarkjs(["groth16", "fullprove", inputPath, built.wasm, zkey, proofPath, publicPath]);
  const publicSignals = JSON.parse(readFileSync(publicPath, "utf8"));
  const nPublic = JSON.parse(readFileSync(vkeyPath, "utf8")).nPublic;
  const verifyWith = (signals) => {
    const path = join(built.dir, "public-try.json");
    writeFileSync(path, JSON.stringify(ser(signals)));
    return verifyProof(vkeyPath, path, proofPath);
  };
  return { publicSignals, nPublic, ok: verifyWith(publicSignals), verifyWith };
}

// Every edit must hit exactly once, so a refactor cannot turn a mutant into the original.
export function compileMutant(circomFile, name, edits) {
  let src = readFileSync(circomFile, "utf8");
  for (const [find, replace] of edits) {
    const hits = src.split(find).length - 1;
    if (hits !== 1) throw new Error(`mutant ${name}: "${find}" matched ${hits} times`);
    src = src.replace(find, replace);
  }
  const file = join(dirname(circomFile), `_mutant_${name}.circom`);
  writeText(file, src);
  try {
    return compile(file, join(BUILD, `a07-${basename(circomFile, ".circom")}-${name}`));
  } finally {
    rmSync(file, { force: true });
  }
}

function includesOf(file, seen = new Set()) {
  if (seen.has(file)) return seen;
  seen.add(file);
  const src = readFileSync(file, "utf8");
  for (const m of src.matchAll(/include "([^"]+)";/g)) {
    if (m[1].startsWith("circomlib/")) continue;
    includesOf(join(dirname(file), m[1]), seen);
  }
  return seen;
}

export function poseidonArities(circomFile) {
  const out = [];
  for (const file of includesOf(circomFile)) {
    const src = readFileSync(file, "utf8").replace(/\/\/.*$/gm, "");
    for (const m of src.matchAll(/Poseidon\((\d+)\)/g)) out.push(Number(m[1]));
  }
  return out;
}

export function domainReturn(name) {
  const src = readFileSync(join(CIR, "lib/domains.circom"), "utf8");
  const m = src.match(new RegExp(`function ${name}\\(\\) \\{[\\s\\S]*?return (\\d+);`));
  if (!m) throw new Error(`missing ${name} in domains.circom`);
  return BigInt(m[1]);
}

export function poolSource() {
  return readFileSync(join(REPO, "move/v3/pool/sources/pool.move"), "utf8").replace(/\s+/g, " ");
}
