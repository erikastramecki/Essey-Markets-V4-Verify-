// Mutant runner for JS4C. HEAVY: one circom compile per mutant, one at a time, so run it in a capped unit.
//   node circuits/v4/joinsplit/mutants.run.mjs [--from N] [--count M] [--only id,id]
// Each mutant is one edit of a scratch copy of circuits/v3/lib, circuits/v4/lib and this directory under
// JS4C_MUT_SCRATCH (default: the system temp directory). Exit codes are circuits/v3/joinsplit/mutants.run.mjs's.

import { copyFileSync, cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { listErrors, mutated, selection, verdict } from "../../v3/joinsplit/mutants.run.mjs";
import { CIR, compile, ser } from "../../v3/test/kit.mjs";
import { js4cChecks } from "./checks.mjs";
import { JS4C_MUTANTS } from "./mutants.mjs";

const SOURCES = ["v3/lib", "v4/lib", "v4/joinsplit"];
const MAIN = "v4/joinsplit/js4c.circom";
const N_PUBLIC = 5;

function stage(dir) {
  mkdirSync(dir, { recursive: true });
  for (const name of SOURCES)
    cpSync(join(CIR, "..", name), join(dir, name), {
      recursive: true,
      filter: (src) => !/\.(mjs|json|ts)$/.test(src) && !src.includes("/test"),
    });
}

const require = createRequire(import.meta.url);

// kit.mjs keeps every witness calculator it builds for the life of the process: about 50 MB a mutant here, and this
// list is long enough to reach the unit's memory cap. One calculator per mutant, dropped with it.
async function calculatorOf(built) {
  const cjs = built.calcJs.replace(/\.js$/, ".cjs");
  copyFileSync(built.calcJs, cjs);
  return require(cjs)(readFileSync(built.wasm));
}

// null when the circuit does what the check expects. An error that is not a failed constraint is thrown: a broken
// harness must never count as a kill (circuits/v3/joinsplit/mutants.run.mjs `failure`).
async function failure(calc, check) {
  let w;
  try {
    w = await calc.calculateWitness(ser(check.input), true);
  } catch (err) {
    if (!/assert failed/i.test(String(err?.message ?? err))) throw err;
    return check.expect === "refused" ? null : "honest witness refused";
  }
  if (check.expect === "refused") return "bad witness accepted";
  const got = w.slice(1, 1 + N_PUBLIC).map(BigInt);
  return got.every((v, k) => v === check.expect[k]) ? null : "public signals differ";
}

/** A mutant with `by` is judged on those checks alone; without, on the list up to the first red check. */
async function redChecks(built, mutant, checks) {
  const calc = await calculatorOf(built);
  const picked = mutant.by ? checks.filter((c) => mutant.by.includes(c.name)) : checks;
  const red = [];
  for (const check of picked) {
    const why = await failure(calc, check);
    if (why) red.push({ check: check.name, why });
    if (red.length && !mutant.by && !mutant.equivalent) break;
  }
  return red;
}

async function judge(run, k, mutant, checks) {
  const dir = join(run, String(k));
  stage(dir);
  try {
    const file = join(dir, mutant.file);
    const edit = mutated(readFileSync(file, "utf8"), mutant);
    if (edit.why) return { status: "NOT-APPLIED", red: [], detail: edit.why };
    writeFileSync(file, edit.text);
    let built;
    try {
      built = compile(join(dir, MAIN), join(dir, "build"));
    } catch (err) {
      return { status: "INVALID", red: [], detail: String(err.message).slice(-400) };
    }
    const red = await redChecks(built, mutant, checks);
    const status = verdict(mutant, red);
    return { status, red, detail: status === "EQUIVALENT" ? mutant.reason : undefined };
  } catch (err) {
    return { status: "ERROR", red: [], detail: String(err?.message ?? err).slice(-400) };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

async function main(args) {
  const listed = listErrors(JS4C_MUTANTS);
  const chosen = selection(JS4C_MUTANTS, args);
  for (const error of [...listed, ...(chosen.errors ?? [])]) console.error(`REFUSED js4c: ${error}`);
  if (listed.length || !chosen.ok) return 1;
  const scratch = process.env.JS4C_MUT_SCRATCH ?? join(tmpdir(), "js4c-mut");
  mkdirSync(scratch, { recursive: true });
  const run = mkdtempSync(join(scratch, "run-"));
  try {
    const checks = js4cChecks(await loadCrypto());
    const base = await judge(run, "base", { id: "baseline", file: MAIN, edits: [] }, checks);
    console.log(`BASELINE js4c ${base.status === "SURVIVED" ? "GREEN" : "RED"} (${checks.length} checks)`);
    if (base.status !== "SURVIVED") {
      console.log(JSON.stringify(base, null, 2));
      return 2;
    }
    const tally = {};
    for (const [k, mutant] of chosen.picked.entries()) {
      const r = await judge(run, k, mutant, checks);
      tally[r.status] = (tally[r.status] ?? 0) + 1;
      const by = r.red.map((x) => `${x.check} [${x.why}]`).join("; ");
      console.log(
        `${r.status} js4c/${mutant.id} (${mutant.file})${by ? ` by ${by}` : ""}${r.detail ? ` :: ${r.detail}` : ""}`,
      );
    }
    const { KILLED: killed = 0, SURVIVED: survived = 0, EQUIVALENT: equivalent = 0 } = tally;
    const unjudged = chosen.picked.length - killed - survived - equivalent;
    console.log(
      `SUMMARY ${JSON.stringify({ circuit: "js4c", run: chosen.picked.length, killed, survived, equivalent, unjudged })}`,
    );
    if (survived) return 3;
    return unjudged ? 4 : 0;
  } finally {
    rmSync(run, { recursive: true, force: true });
  }
}

if (process.argv[1] === fileURLToPath(import.meta.url)) process.exit(await main(process.argv.slice(2)));
