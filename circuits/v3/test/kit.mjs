import { spawnSync } from "node:child_process";
import { createRequire } from "node:module";
import { copyFileSync, existsSync, mkdirSync, readFileSync, rmSync, statSync, writeFileSync } from "node:fs";
import { basename, dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const require = createRequire(import.meta.url);
const HERE = dirname(fileURLToPath(import.meta.url));
export const CIR = join(HERE, "..");
export const REPO = join(HERE, "../../..");
export const BUILD = join(HERE, "build");

const calcs = new Map();

export function circomBin() {
  if (process.env.CIRCOM) return process.env.CIRCOM;
  const local = join(CIR, ".tools/circom");
  if (existsSync(local)) return local;
  return "circom";
}

export function ser(v) {
  if (typeof v === "bigint") return v.toString();
  if (Array.isArray(v)) return v.map(ser);
  if (v && typeof v === "object") {
    const o = {};
    for (const [k, val] of Object.entries(v)) o[k] = ser(val);
    return o;
  }
  return v;
}

export function parseCircom(text) {
  const clean = text.replace(/\x1b\[[0-9;]*m/g, "");
  const grab = (label) => {
    const m = clean.match(new RegExp(`(?:^|\\n)${label}:\\s*(\\d+)`));
    return m ? Number(m[1]) : null;
  };
  const counts = {
    nonLinear: grab("non-linear constraints"),
    linear: grab("linear constraints"),
    publicInputs: grab("public inputs"),
    publicOutputs: grab("public outputs"),
    privateInputs: grab("private inputs"),
    wires: grab("wires"),
    templateInstances: grab("template instances"),
  };
  counts.total = (counts.nonLinear ?? 0) + (counts.linear ?? 0);
  counts.nPublic = (counts.publicInputs ?? 0) + (counts.publicOutputs ?? 0);
  return counts;
}

function sh(cmd, args) {
  const r = spawnSync(cmd, args, { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 });
  const text = `${r.stdout ?? ""}\n${r.stderr ?? ""}`;
  if (r.status !== 0) {
    const err = new Error(text.slice(-4000));
    err.combined = text;
    throw err;
  }
  return text;
}

export function compile(circomFile, outDir) {
  mkdirSync(outDir, { recursive: true });
  const base = basename(circomFile, ".circom");
  const log = sh(circomBin(), [
    circomFile,
    "--r1cs",
    "--wasm",
    "--sym",
    "-l",
    join(CIR, "node_modules"),
    "-o",
    outDir,
  ]);
  const counts = parseCircom(log);
  if (counts.nonLinear == null) throw new Error(`circom reported no counts\n${log.slice(-2000)}`);
  return {
    base,
    log,
    counts,
    r1cs: join(outDir, `${base}.r1cs`),
    wasm: join(outDir, `${base}_js`, `${base}.wasm`),
    sym: join(outDir, `${base}.sym`),
    calcJs: join(outDir, `${base}_js`, "witness_calculator.js"),
    dir: outDir,
  };
}

function symMap(symPath) {
  const map = new Map();
  const text = readFileSync(symPath, "utf8");
  for (const line of text.split("\n")) {
    if (!line.trim()) continue;
    const parts = line.split(",");
    map.set(parts.slice(3).join(","), Number(parts[1]));
  }
  return map;
}

async function calculator(built) {
  let calc = calcs.get(built.wasm);
  if (!calc) {
    // The generated helper is CommonJS. circuits/v3 is "type": "module", so a
    // .js file here is loaded as ESM and `module` is missing. A .cjs copy is not.
    const cjs = built.calcJs.replace(/\.js$/, ".cjs");
    if (!existsSync(cjs)) copyFileSync(built.calcJs, cjs);
    const builder = require(cjs);
    calc = await builder(readFileSync(built.wasm));
    calcs.set(built.wasm, calc);
  }
  return calc;
}

export async function witness(built, input) {
  const calc = await calculator(built);
  return calc.calculateWitness(ser(input), true);
}

export function signal(built, witnessArr, suffix) {
  const map = symMap(built.sym);
  let idx = map.get(`main.${suffix}`) ?? null;
  if (idx == null) {
    for (const [name, i] of map) {
      if (name === suffix || name.endsWith(`.${suffix}`)) idx = i;
    }
  }
  if (idx == null) {
    const sample = [...map.keys()].slice(0, 12).join(", ");
    throw new Error(`no signal ${suffix} in ${built.sym} (${sample})`);
  }
  if (idx < 0)
    throw new Error(`signal ${suffix} has no witness slot in ${built.sym}: circom simplified it away`);
  return BigInt(witnessArr[idx]);
}

export async function expectWitnessFail(built, input) {
  let message = "";
  try {
    await witness(built, input);
  } catch (err) {
    message = String(err?.message ?? err);
  }
  if (!message) throw new Error("witness was accepted");
  if (!/assert failed/i.test(message)) {
    throw new Error(`witness failed for a reason other than a constraint:\n${message.slice(0, 800)}`);
  }
  return message;
}

export async function ensurePtau(power = 12) {
  const dir = join(BUILD, "ptau");
  mkdirSync(dir, { recursive: true });
  const final = join(dir, `pot${power}_final.ptau`);
  if (existsSync(final)) return final;
  const bin = join(CIR, "node_modules/.bin/snarkjs");
  const p0 = join(dir, `pot${power}_0000.ptau`);
  const p1 = join(dir, `pot${power}_0001.ptau`);
  sh(bin, ["powersoftau", "new", "bn128", String(power), p0]);
  sh(bin, ["powersoftau", "contribute", p0, p1, "--name=local-dev", "-e=essey-v3-testnet-dev"]);
  sh(bin, ["powersoftau", "prepare", "phase2", p1, final]);
  return final;
}

export async function prove(built, input) {
  const ptau = await ensurePtau(12);
  const zkey0 = join(built.dir, "setup_0000.zkey");
  const zkey = join(built.dir, "final.zkey");
  const vkeyPath = join(built.dir, "verification_key.json");
  const bin = join(CIR, "node_modules/.bin/snarkjs");
  const stale = existsSync(zkey) && statSync(zkey).mtimeMs < statSync(built.r1cs).mtimeMs;
  if (stale) {
    rmSync(zkey, { force: true });
    rmSync(zkey0, { force: true });
  }
  if (!existsSync(zkey)) {
    sh(bin, ["groth16", "setup", built.r1cs, ptau, zkey0]);
    sh(bin, ["zkey", "contribute", zkey0, zkey, "--name=local-dev", "-e=essey-v3-testnet-dev"]);
    sh(bin, ["zkey", "export", "verificationkey", zkey, vkeyPath]);
  }
  const vkey = JSON.parse(readFileSync(vkeyPath, "utf8"));
  const inputPath = join(built.dir, "prove-input.json");
  const proofPath = join(built.dir, "proof.json");
  const publicPath = join(built.dir, "public.json");
  writeFileSync(inputPath, JSON.stringify(ser(input)));
  // Subprocess, so the bn128 worker does not keep the test process alive.
  sh(bin, ["groth16", "fullprove", inputPath, built.wasm, zkey, proofPath, publicPath]);
  const publicSignals = JSON.parse(readFileSync(publicPath, "utf8"));
  const proof = JSON.parse(readFileSync(proofPath, "utf8"));
  const ok = verifyProof(vkeyPath, publicPath, proofPath);
  return { proof, publicSignals, ok, nPublic: vkey.nPublic };
}

export function verifyProof(vkeyPath, publicPath, proofPath) {
  const bin = join(CIR, "node_modules/.bin/snarkjs");
  const r = spawnSync(bin, ["groth16", "verify", vkeyPath, publicPath, proofPath], {
    encoding: "utf8",
    maxBuffer: 16 * 1024 * 1024,
  });
  return r.status === 0;
}

export function writeText(path, text) {
  mkdirSync(dirname(path), { recursive: true });
  writeFileSync(path, text);
}
