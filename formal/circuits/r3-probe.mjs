// One-shot: does a candidate bad input get refused by the real circuit?
//   CIRCOM=circuits/v3/.tools/circom node formal/circuits/r3-probe.mjs deposit|loan
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compile, ser } from "../../circuits/v3/test/kit.mjs";

const P = 21888242871839275222246405745257275088548364400416034343698204186575808495617n;
const U = (n) => 1n << BigInt(n);

async function tryWitness(calc, input) {
  try {
    await calc.calculateWitness(ser(input), true);
    return "ACCEPTED";
  } catch (err) {
    const msg = String(err?.message ?? err);
    if (/assert failed/i.test(msg)) {
      const at = [...msg.matchAll(/Error in template (\S+) line: (\d+)/g)].map((m) => `${m[1]}:${m[2]}`);
      return at.length ? `REFUSED ${at.join(" < ")}` : "REFUSED";
    }
    return `ERROR ${msg.slice(0, 180)}`;
  }
}

async function deposit() {
  const { loadCrypto } = await import("../../scripts/v3/spikes/crypto.mjs");
  const { depCase } = await import("../../circuits/v3/deposit/ref.mjs");
  const C = await loadCrypto();
  const dir = mkdtempSync(join(tmpdir(), "r3-dep-"));
  const built = compile("circuits/v3/deposit/deposit.circom", dir);
  const { createRequire } = await import("node:module");
  const { copyFileSync, readFileSync } = await import("node:fs");
  const require = createRequire(import.meta.url);
  const cjs = built.calcJs.replace(/\.js$/, ".cjs");
  copyFileSync(built.calcJs, cjs);
  const calc = await require(cjs)(readFileSync(built.wasm));
  const cases = {
    "bps p-1 base 0": depCase(C, {
      value: 0n,
      pk: 31n,
      blind: 32n,
      base: 0n,
      fee: { bps: P - 1n, feeMin: 0n, feeMax: 0n },
    }),
    "bps 2^14 base 0": depCase(C, {
      value: 0n,
      pk: 31n,
      blind: 32n,
      base: 0n,
      fee: { bps: U(14), feeMin: 0n, feeMax: 0n },
    }),
    "bps 1001 base 0": depCase(C, {
      value: 0n,
      pk: 31n,
      blind: 32n,
      base: 0n,
      fee: { bps: 1001n, feeMin: 0n, feeMax: 0n },
    }),
    "honest bps 0": depCase(C, { value: 1000n, pk: 31n, blind: 32n }),
  };
  for (const [name, c] of Object.entries(cases)) console.log(name, await tryWitness(calc, c.input));
  rmSync(dir, { recursive: true, force: true });
}

async function loan() {
  const { buildAll } = await import("../../circuits/v4/loan_action/gen-inputs.mjs");
  const all = await buildAll();
  const dir = mkdtempSync(join(tmpdir(), "r3-la-"));
  const built = compile("circuits/v4/loan_action/loan_action.circom", dir);
  const { createRequire } = await import("node:module");
  const { copyFileSync, readFileSync } = await import("node:fs");
  const require = createRequire(import.meta.url);
  const cjs = built.calcJs.replace(/\.js$/, ".cjs");
  copyFileSync(built.calcJs, cjs);
  const calc = await require(cjs)(readFileSync(built.wasm));
  const noop = all.cases.noop.input;
  const tweaks = {
    "noop honest": {},
    "act 17": { act: 17n },
    "act 99": { act: 99n },
    "locked 2": { locked: 2n },
    "now 2^64": { now_s: U(64) },
    "grid 2^64": { gridStart_s: U(64) },
    "close 2^64": { close_s: U(64) },
    "settleBy 2^64": { settle_by_s: U(64) },
    "hbExp 2^64": { hb_expiry_s: U(64) },
    "hbAt 2^64": { hb_at_s: U(64) },
    "floor 2^64": { floor_price: U(64) },
    "gap 2^32": { hb_gap_s: U(32) },
    "pDown 2^64": { pDown: U(64) },
    "pUp 2^64": { pUpSpot: U(64) },
    "pEma 2^64": { pUpEma: U(64) },
    "floorPub0 2^64": { floorPub: [U(64), noop.floorPub[1], noop.floorPub[2]] },
    "add 2^64": { addAmt: U(64) },
    "nonce via act only": {},
    "pUpSpot 0": { pUpSpot: 0n },
    "hbK 2": { hbK: 2n },
    "hbK 3": { hbK: 3n },
    "kWin 2": { kWin: 2n },
    "fee_bps 2^14": { fee_bps: U(14) },
    "fee_bps p-1": { fee_bps: P - 1n },
    "expQ 2^55": { expQ: U(55) },
  };
  for (const [name, over] of Object.entries(tweaks)) {
    console.log(name, await tryWitness(calc, { ...noop, ...over }));
  }
  rmSync(dir, { recursive: true, force: true });
}

async function mutantOf(main, id) {
  const { deletionMutants } = await import("./r3-deletions.mjs");
  const { cpSync, mkdtempSync, readFileSync, writeFileSync } = await import("node:fs");
  const { tmpdir } = await import("node:os");
  const mutant = deletionMutants().find((m) => m.id === id);
  if (!mutant) throw new Error(`no mutant ${id}`);
  const dir = mkdtempSync(join(tmpdir(), "r3-mut-"));
  const root = join(dir, "circuits");
  for (const name of ["v3/lib", "v4/lib", "v3/deposit", "v3/joinsplit", "v4/joinsplit", "v4/loan_action"]) {
    cpSync(join("circuits", name), join(root, name), {
      recursive: true,
      filter: (src) => !/\.(mjs|json|ts)$/.test(src) && !src.includes("/test"),
    });
  }
  const file = join(root, mutant.file);
  const lines = readFileSync(file, "utf8").split("\n");
  const moved = mutant.lines.find((n) => !mutant.text.includes(lines[n - 1].trim()));
  if (moved) throw new Error(`${id} line moved`);
  writeFileSync(file, lines.filter((_, k) => !mutant.lines.includes(k + 1)).join("\n"));
  const mainFile = {
    deposit: "v3/deposit/deposit.circom",
    loan_action: "v4/loan_action/loan_action.circom",
    js4c: "v4/joinsplit/js4c.circom",
  }[main];
  const built = compile(join(root, mainFile), join(dir, "build"));
  const { createRequire } = await import("node:module");
  const { copyFileSync } = await import("node:fs");
  const require = createRequire(import.meta.url);
  const cjs = built.calcJs.replace(/\.js$/, ".cjs");
  copyFileSync(built.calcJs, cjs);
  const calc = await require(cjs)(readFileSync(built.wasm));
  return { calc, dir, mutant };
}

async function mutDeposit() {
  const { loadCrypto } = await import("../../scripts/v3/spikes/crypto.mjs");
  const { depCase } = await import("../../circuits/v3/deposit/ref.mjs");
  const C = await loadCrypto();
  const input = depCase(C, {
    value: 0n,
    pk: 31n,
    blind: 32n,
    base: 0n,
    fee: { bps: P - 1n, feeMin: 0n, feeMax: 0n },
  }).input;
  const { calc, dir } = await mutantOf("deposit", "v3-lib-fee_lane-FeeLane-L53");
  console.log("fee_bps p-1 on Num2Bits(14) mutant", await tryWitness(calc, input));
  rmSync(dir, { recursive: true, force: true });
}

async function mutLoan() {
  const { buildAll } = await import("../../circuits/v4/loan_action/gen-inputs.mjs");
  const all = await buildAll();
  const noop = all.cases.noop.input;
  const jobs = [
    ["v4-loan_action-loan_action-LoanAction-L282", { ...noop, now_s: U(64), unlock_s: 1n }],
    ["v4-loan_action-loan_action-LoanAction-L282", { ...noop, now_s: U(64), unlock_s: U(64) }],
    ["v4-loan_action-loan_action-LoanAction-L282", { ...noop, now_s: U(64) + 100n, unlock_s: U(64) }],
  ];
  let prev = "";
  let calc;
  let dir;
  for (const [id, input] of jobs) {
    if (id !== prev) {
      if (dir) rmSync(dir, { recursive: true, force: true });
      ({ calc, dir } = await mutantOf("loan_action", id));
      prev = id;
    }
    const changed = Object.keys(input).filter((k) => input[k] !== noop[k]);
    console.log(id.split("-").at(-1), changed.join(","), await tryWitness(calc, input));
  }
  if (dir) rmSync(dir, { recursive: true, force: true });
}

async function gaps() {
  const { buildAll } = await import("../../circuits/v4/loan_action/gen-inputs.mjs");
  const all = await buildAll();
  const dir = mkdtempSync(join(tmpdir(), "r3-gaps-"));
  const built = compile("circuits/v4/loan_action/loan_action.circom", dir);
  const { createRequire } = await import("node:module");
  const { copyFileSync, readFileSync } = await import("node:fs");
  const require = createRequire(import.meta.url);
  const cjs = built.calcJs.replace(/\.js$/, ".cjs");
  copyFileSync(built.calcJs, cjs);
  const calc = await require(cjs)(readFileSync(built.wasm));
  const open = all.cases.open.input;
  const settle = all.cases.settle.input;
  const hb = all.cases.heartbeat.input;
  const liq = all.cases.liquidate.input;
  const cancel = all.cases.cancel.input;
  const kread = all.cases.keeper_read.input;
  const refi = all.cases.refi_open.input;
  const jobs = [
    ["mat now max", all.cases.noop.input, { now_s: U(64) - 1n }],
    ["open principal 0", open, { principal: 0n }],
    ["open lockAmt+1", open, { lockAmt: open.lockAmt + 1n }],
    ["open kWin 2", open, { kWin: 2n }],
    ["open hMarket+1", open, { hMarket: open.hMarket + 1n }],
    ["open ltvNow 0", open, { ltvNow: 0n }],
    ["refi price 0", refi, { pUpSpot: 0n }],
    ["hb now max", hb, { now_s: U(64) - 1n }],
    ["settle now 0", settle, { now_s: 0n }],
    ["cancel stranger early", cancel, { authSk: 2n, now_s: 1n }],
    ["liq price high", liq, { pUpSpot: U(63), pUpEma: U(63) }],
    ["kread fresh", kread, { now_s: 1n, floor_price: 0n }],
    ["fee bps 1001", open, { fee_bps: 1001n }],
    ["fee bps 2^14", open, { fee_bps: U(14) }],
  ];
  for (const [name, base, over] of jobs) console.log(name, await tryWitness(calc, { ...base, ...over }));
  rmSync(dir, { recursive: true, force: true });
}

async function mat() {
  const { buildAll } = await import("../../circuits/v4/loan_action/gen-inputs.mjs");
  const { interestCircuit } = await import("../../circuits/v3/ref/interest.mjs");
  const all = await buildAll();
  const row = interestCircuit(0n, 0n, 1000n);
  const input = {
    ...all.cases.noop.input,
    term_ms: 1000n,
    q_term: row.q_term,
    r_term: row.r_term,
    q_intr: row.q_intr,
    r_intr: row.r_intr,
    now_s: U(64) - 1n,
  };
  const dir = mkdtempSync(join(tmpdir(), "r3-mat-"));
  const built = compile("circuits/v4/loan_action/loan_action.circom", dir);
  const { createRequire } = await import("node:module");
  const { copyFileSync, readFileSync } = await import("node:fs");
  const require = createRequire(import.meta.url);
  const cjs = built.calcJs.replace(/\.js$/, ".cjs");
  copyFileSync(built.calcJs, cjs);
  const calc = await require(cjs)(readFileSync(built.wasm));
  console.log("baseline", await tryWitness(calc, input));
  rmSync(dir, { recursive: true, force: true });
  const mut = await mutantOf("loan_action", "v4-loan_action-loan_action-LoanAction-L495");
  console.log("mutant", await tryWitness(mut.calc, input));
  rmSync(mut.dir, { recursive: true, force: true });
}

const which = process.argv[2] ?? "deposit";
if (which === "deposit") await deposit();
else if (which === "loan") await loan();
else if (which === "mut-deposit") await mutDeposit();
else if (which === "mut-loan") await mutLoan();
else if (which === "gaps") await gaps();
else if (which === "mat") await mat();
else throw new Error(which);
