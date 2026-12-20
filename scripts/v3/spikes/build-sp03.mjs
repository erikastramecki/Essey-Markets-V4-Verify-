import { spawnSync } from "node:child_process";
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { cpus, freemem, hostname, totalmem } from "node:os";
import { basename, dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { createRequire } from "node:module";
import { loadCrypto, REPO_ROOT, ser } from "./crypto.mjs";
import { inputsFor } from "./inputs.mjs";

const require = createRequire(import.meta.url);
const snarkjs = require(join(REPO_ROOT, "circuits/v3/node_modules/snarkjs"));
const HERE = dirname(fileURLToPath(import.meta.url));
const CIR = join(REPO_ROOT, "circuits/v3");
const BUILD = join(REPO_ROOT, "spikes/v3/SP-03/build");
const SUMMARY = join(REPO_ROOT, "spikes/v3/SP-03/summary.json");
const PTAU = process.env.PTAU ?? join(process.env.HOME, "ptau/ppot_0080_17.ptau");
const CIRCOM = process.env.CIRCOM ?? "circom";
const LIMIT = 2 ** 17;

const CIRCUITS = [
  { id: "item_claim", file: "item_claim/item_claim.circom", main: "item_claim" },
  { id: "fee_lane", file: "fee_lane/fee_lane.circom", main: "fee_lane" },
  { id: "deposit", file: "deposit/deposit.circom", main: "deposit" },
  { id: "reclaim", file: "reclaim/reclaim.circom", main: "reclaim" },
  { id: "health_liq", file: "health/health_liq.circom", main: "health_liq" },
  { id: "coll_lock", file: "coll_lock/coll_lock.circom", main: "coll_lock" },
  { id: "lock_bid", file: "lock_bid/lock_bid.circom", main: "lock_bid" },
  { id: "js4", file: "joinsplit/js4.circom", main: "js4" },
  { id: "loan_offer", file: "loan_offer/loan_offer.circom", main: "loan_offer" },
  { id: "loan_repay", file: "loan_repay/loan_repay.circom", main: "loan_repay" },
  { id: "sale_settle", file: "sale_settle/sale_settle.circom", main: "sale_settle" },
  { id: "loan_settle", file: "loan_settle/loan_settle.circom", main: "loan_settle" },
  { id: "loan_refi", file: "loan_refi/loan_refi.circom", main: "loan_refi" },
];

const only = (process.env.ONLY ?? "")
  .split(",")
  .map((s) => s.trim())
  .filter(Boolean);

function sh(cmd, args) {
  const r = spawnSync(cmd, args, { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 });
  const text = `${r.stdout ?? ""}\n${r.stderr ?? ""}`;
  if (r.status !== 0) {
    const err = new Error(text.slice(-6000));
    err.combined = text;
    throw err;
  }
  return text;
}

function parseCircom(text) {
  const clean = text.replace(/\x1b\[[0-9;]*m/g, "");
  const grab = (label) => {
    const m = clean.match(new RegExp(`(?:^|\\n)${label}:\\s*(\\d+)`));
    return m ? Number(m[1]) : null;
  };
  return {
    nonLinear: grab("non-linear constraints"),
    linear: grab("linear constraints"),
    publicInputs: grab("public inputs"),
    publicOutputs: grab("public outputs"),
    privateInputs: grab("private inputs"),
    wires: grab("wires"),
    templateInstances: grab("template instances"),
  };
}

function median(xs) {
  const s = [...xs].sort((a, b) => a - b);
  return s[Math.floor(s.length / 2)];
}

async function timeit(fn) {
  const t0 = process.hrtime.bigint();
  await fn();
  return Number(process.hrtime.bigint() - t0) / 1e6;
}

async function one(spec, C) {
  const dir = join(BUILD, spec.id);
  mkdirSync(dir, { recursive: true });
  const resultPath = join(dir, "result.json");
  if (existsSync(resultPath) && process.env.FORCE !== "1") {
    console.log(`skip ${spec.id} (result exists)`);
    return JSON.parse(readFileSync(resultPath, "utf8"));
  }
  const row = { id: spec.id, file: spec.file };
  console.log(`\n=== ${existsSync(join(dir, `${spec.main}.r1cs`)) ? "reuse" : "compile"} ${spec.id} ===`);
  let log = "";
  const r1csExists =
    existsSync(join(dir, `${spec.main}.r1cs`)) &&
    existsSync(join(dir, `${spec.main}_js`, `${spec.main}.wasm`));
  if (r1csExists && process.env.FORCE !== "1") {
    log = existsSync(join(dir, "compile.log")) ? readFileSync(join(dir, "compile.log"), "utf8") : "";
  } else {
    try {
      log = sh(CIRCOM, [
        join(CIR, spec.file),
        "--r1cs",
        "--wasm",
        "--sym",
        "-l",
        join(CIR, "node_modules"),
        "-o",
        dir,
      ]);
    } catch (err) {
      const text = err.combined ?? String(err.stack ?? err);
      writeFileSync(join(dir, "compile.log"), text);
      row.error = "compile failed";
      row.compileLog = text.slice(-4000);
      writeFileSync(resultPath, JSON.stringify(row, null, 2));
      console.error(row.compileLog);
      return row;
    }
    writeFileSync(join(dir, "compile.log"), log);
  }
  const counts = parseCircom(log);
  const total = (counts.nonLinear ?? 0) + (counts.linear ?? 0);
  if (counts.nonLinear == null) {
    row.error = "circom did not report constraint counts";
    row.compileLog = log.slice(-2000);
    writeFileSync(resultPath, JSON.stringify(row, null, 2));
    return row;
  }
  const nPublicDeclared = (counts.publicInputs ?? 0) + (counts.publicOutputs ?? 0);
  row.constraints = { ...counts, total, nPublicDeclared };
  row.ptauPower17Sufficient = total <= LIMIT;
  row.over2to17 = total > LIMIT;
  console.log(
    `${spec.id}: constraints ${total} public ${nPublicDeclared} ptau17 ${row.ptauPower17Sufficient}`,
  );
  if (total > LIMIT) {
    row.redesignTrigger = "constraints > 2^17";
    writeFileSync(resultPath, JSON.stringify(row, null, 2));
    return row;
  }

  const r1cs = join(dir, `${spec.main}.r1cs`);
  const wasm = join(dir, `${spec.main}_js`, `${spec.main}.wasm`);
  const input = inputsFor(spec.id, C);
  writeFileSync(join(dir, "input.json"), JSON.stringify(ser(input), null, 2));
  const wtns = join(dir, "witness.wtns");
  const witnessMs = [];
  try {
    for (let i = 0; i < 3; i++) {
      witnessMs.push(
        await timeit(async () => {
          await snarkjs.wtns.calculate(ser(input), wasm, wtns);
        }),
      );
    }
  } catch (err) {
    row.error = String(err.stack ?? err).slice(0, 4000);
    row.witnessFailed = true;
    writeFileSync(resultPath, JSON.stringify(row, null, 2));
    console.error(row.error);
    return row;
  }
  row.witnessMs = witnessMs.map((n) => Math.round(n));
  row.witnessMedianMs = Math.round(median(witnessMs));
  const zkey0 = join(dir, "setup_0000.zkey");
  const zkey = join(dir, "final.zkey");
  const vkey = join(dir, "verification_key.json");
  try {
    if (!existsSync(zkey) || process.env.FORCE === "1") {
      console.log(`setup ${spec.id}`);
      const setupMs = await timeit(async () => {
        await snarkjs.zKey.newZKey(r1cs, PTAU, zkey0);
        await snarkjs.zKey.contribute(zkey0, zkey, "essey-v3-spike", "essey-v3-testnet-dev");
      });
      row.setupMs = Math.round(setupMs);
      row.ptauFile = basename(PTAU);
      const vkExported = await snarkjs.zKey.exportVerificationKey(zkey);
      writeFileSync(vkey, JSON.stringify(vkExported, null, 2));
    }
    const vk = JSON.parse(readFileSync(vkey, "utf8"));
    row.nPublic = vk.nPublic;
    row.publicInputsWithinSuiCap = vk.nPublic <= 8;

    const proveMs = [];
    let publicSignals = null;
    let proof = null;
    for (let i = 0; i < 3; i++) {
      proveMs.push(
        await timeit(async () => {
          const out = await snarkjs.groth16.prove(zkey, wtns);
          proof = out.proof;
          publicSignals = out.publicSignals;
        }),
      );
    }
    const ok = await snarkjs.groth16.verify(vk, publicSignals, proof);
    writeFileSync(join(dir, "proof.json"), JSON.stringify(proof));
    writeFileSync(join(dir, "public.json"), JSON.stringify(publicSignals));
    row.proveMs = proveMs.map((n) => Math.round(n));
    row.proveMedianMs = Math.round(median(proveMs));
    row.verified = ok;
    row.over8sNodeProve = row.proveMedianMs > 8000;
    if (row.over8sNodeProve) row.redesignTrigger = "node proving median > 8s";
    if (!row.publicInputsWithinSuiCap) row.redesignTrigger = `nPublic ${vk.nPublic} > 8`;
    console.log(
      `${spec.id}: witness ${row.witnessMs} prove ${row.proveMs} verify ${ok} nPublic ${vk.nPublic}`,
    );
  } catch (err) {
    row.error = String(err.stack ?? err).slice(0, 4000);
    console.error(row.error);
  }
  writeFileSync(resultPath, JSON.stringify(row, null, 2));
  return row;
}

const C = await loadCrypto();
mkdirSync(BUILD, { recursive: true });
const prior = existsSync(SUMMARY) ? JSON.parse(readFileSync(SUMMARY, "utf8")) : {};
const kept = new Map((prior.circuits ?? []).map((row) => [row.id, row]));
const rows = [];
for (const spec of CIRCUITS) {
  if (only.length && !only.includes(spec.id)) {
    if (kept.has(spec.id)) rows.push(kept.get(spec.id));
    continue;
  }
  try {
    rows.push(await one(spec, C));
  } catch (err) {
    console.error(spec.id, err);
    rows.push({ id: spec.id, error: String(err.stack ?? err).slice(0, 4000) });
  }
}
const summary = {
  measuredAt: new Date().toISOString(),
  machine: {
    cpus: cpus().length,
    cpuModel: cpus()[0]?.model ?? "",
    totalMem: totalmem(),
    freeMem: freemem(),
    node: process.version,
    host: process.env.SP03_HOST ?? prior.machine?.host ?? hostname(),
  },
  machineNote: process.env.SP03_MACHINE_NOTE ?? prior.machineNote ?? "",
  ptau: [...new Set(rows.map((r) => r.ptauFile).filter(Boolean))].join(", "),
  ptauNote: process.env.SP03_PTAU_NOTE ?? prior.ptauNote ?? "",
  circuits: rows,
};
writeFileSync(SUMMARY, JSON.stringify(summary, null, 2));
console.log("\nWROTE spikes/v3/SP-03/summary.json");
process.exit(rows.some((r) => r.error) ? 1 : 0);
