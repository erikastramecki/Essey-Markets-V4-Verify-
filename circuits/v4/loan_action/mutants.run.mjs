// Mutant runner for loan_action. HEAVY: one circom compile per mutant (about 50 s and 1.8 GB), one at a time, so run
// it in a capped unit with CIRCOM pointing at circom 2.2.2.
//   node circuits/v4/loan_action/mutants.run.mjs [--from N] [--count M] [--only id,id]
// The baseline compiles the unedited circuit and runs every check in checks.mjs, printing one row each. Each mutant
// is one edit of a scratch copy of circuits/v3/lib, circuits/v4/lib and this directory under LA_MUT_SCRATCH (default:
// the system temp directory). Exit codes are circuits/v4/joinsplit/mutants.run.mjs's.

import { copyFileSync, cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { listErrors, mutated, selection, verdict } from "../../v3/joinsplit/mutants.run.mjs";
import { CIR, compile, ser } from "../../v3/test/kit.mjs";
import { loanActionChecks } from "./checks.mjs";
import { LOAN_ACTION_MUTANTS } from "./mutants.mjs";

const SOURCES = ["v3/lib", "v4/lib", "v4/loan_action"];
const MAIN = "v4/loan_action/loan_action.circom";
const N_PUBLIC = 7;

function stage(dir) {
  mkdirSync(dir, { recursive: true });
  for (const name of SOURCES)
    cpSync(join(CIR, "..", name), join(dir, name), {
      recursive: true,
      filter: (src) => !/\.(mjs|json|ts)$/.test(src) && !src.includes("/test"),
    });
}

const require = createRequire(import.meta.url);

async function calculatorOf(built) {
  const cjs = built.calcJs.replace(/\.js$/, ".cjs");
  copyFileSync(built.calcJs, cjs);
  return require(cjs)(readFileSync(built.wasm));
}

// null when the circuit does what the check expects. An error that is not a failed constraint is thrown: a broken
// harness must never count as a kill.
async function failure(calc, check, source) {
  let w;
  try {
    w = await calc.calculateWitness(ser(check.input), true);
  } catch (err) {
    const msg = String(err?.message ?? err);
    if (!/assert failed/i.test(msg)) throw err;
    if (check.expect !== "refused") return "honest witness refused";
    // The calculator appends each refusal's trace to the last one's, so this witness's line is the last named.
    const line = Number([...msg.matchAll(/LoanAction_\d+ line: (\d+)/g)].at(-1)?.[1] ?? 0);
    if (check.at && !(source[line - 1] ?? "").includes(check.at))
      return `refused at :${line}, not at "${check.at}"`;
    return null;
  }
  if (check.expect === "refused") return "bad witness accepted";
  const got = w.slice(1, 1 + N_PUBLIC).map(BigInt);
  return got.every((v, k) => v === check.expect[k]) ? null : "public signals differ";
}

async function redChecks(built, mutant, checks, source, log) {
  const calc = await calculatorOf(built);
  const picked = mutant.by ? checks.filter((c) => mutant.by.includes(c.name)) : checks;
  const red = [];
  for (const check of picked) {
    const why = await failure(calc, check, source);
    if (log) console.log(`  ${why ? "RED  " : "green"} ${check.name}${why ? ` [${why}]` : ""}`);
    if (why) red.push({ check: check.name, why });
  }
  return red;
}

async function judge(run, k, mutant, checks, log = false) {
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
    if (log) console.log(`  constraints ${JSON.stringify(built.counts)}`);
    const source = readFileSync(join(dir, MAIN), "utf8").split("\n");
    const red = await redChecks(built, mutant, checks, source, log);
    return { status: verdict(mutant, red), red };
  } catch (err) {
    return { status: "ERROR", red: [], detail: String(err?.message ?? err).slice(-400) };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

async function main(args) {
  const listed = listErrors(LOAN_ACTION_MUTANTS);
  const chosen = selection(LOAN_ACTION_MUTANTS, args);
  for (const error of [...listed, ...(chosen.errors ?? [])]) console.error(`REFUSED loan_action: ${error}`);
  if (listed.length || !chosen.ok) return 1;
  const scratch = process.env.LA_MUT_SCRATCH ?? join(tmpdir(), "la-mut");
  mkdirSync(scratch, { recursive: true });
  const run = mkdtempSync(join(scratch, "run-"));
  try {
    const checks = await loanActionChecks();
    const base = await judge(run, "base", { id: "baseline", file: MAIN, edits: [] }, checks, true);
    console.log(
      `BASELINE loan_action ${base.status === "SURVIVED" ? "GREEN" : "RED"} (${checks.length} checks)`,
    );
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
        `${r.status} loan_action/${mutant.id}${by ? ` by ${by}` : ""}${r.detail ? ` :: ${r.detail}` : ""}`,
      );
    }
    const { KILLED: killed = 0, SURVIVED: survived = 0, EQUIVALENT: equivalent = 0 } = tally;
    const unjudged = chosen.picked.length - killed - survived - equivalent;
    console.log(
      `SUMMARY ${JSON.stringify({ circuit: "loan_action", run: chosen.picked.length, killed, survived, equivalent, unjudged })}`,
    );
    if (survived) return 3;
    return unjudged ? 4 : 0;
  } finally {
    rmSync(run, { recursive: true, force: true });
  }
}

if (process.argv[1] === fileURLToPath(import.meta.url)) process.exit(await main(process.argv.slice(2)));
