// Mutant runner for JS4 and DEP (A08) and LockBid (MUT-C3). HEAVY: it compiles, so burst server only.
//   node joinsplit/mutants.run.mjs <js4|dep|lock_bid|loan_repay> [--from N] [--count M] [--only id,id]
// Each mutant is one edit of a scratch copy under this run's own directory inside the circuit's scratch
// directory, compiled and run against the check list. Exit 0 all killed or equivalent, 1 the list or
// the selection is refused (nothing compiled), 2 baseline red, 3 a mutant survived, 4 a mutant could
// not be judged (NOT-APPLIED included).

import { cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { depChecks } from "../deposit/mutants.checks.mjs";
import { COLL_LOCK } from "../coll_lock/mutants.mjs";
import { DEP_MUTANTS } from "../deposit/mutants.mjs";
import { FUNDS_READ } from "../funds_read/mutants.mjs";
import { LOAN_OFFER } from "../loan_offer/mutants.mjs";
import { LOCK_BID } from "../lock_bid/mutants.mjs";
import { LOAN_REPAY } from "../loan_repay/mutants.mjs";
import { RECLAIM_COLL } from "../reclaim_coll/mutants.mjs";
import { LOAN_SETTLE } from "../loan_settle/mutants.mjs";
import { LOAN_REFI } from "../loan_refi/mutants.mjs";
import { CIR, compile, witness } from "../test/kit.mjs";
import { js4Checks } from "./mutants.checks.mjs";
import { JS4_MUTANTS } from "./mutants.mjs";

export const SCRATCH = process.env.MUTANT_SCRATCH ?? "/srv/essey/wt/A08-mut";
const SOURCES = ["lib", "joinsplit", "deposit"];

export const CIRCUITS = {
  js4: { main: "joinsplit/js4.circom", nPublic: 5, mutants: JS4_MUTANTS, checks: js4Checks },
  dep: { main: "deposit/deposit.circom", nPublic: 3, mutants: DEP_MUTANTS, checks: depChecks },
};
// test/a08-*.test.mjs walk CIRCUITS with JS4 and DEP expectations, so later circuits stay out of it.
export const RUNNABLE = {
  ...CIRCUITS,
  lock_bid: LOCK_BID,
  loan_repay: LOAN_REPAY,
  reclaim_coll: RECLAIM_COLL,
  loan_offer: LOAN_OFFER,
  loan_settle: LOAN_SETTLE,
  loan_refi: LOAN_REFI,
  coll_lock: COLL_LOCK,
  funds_read: FUNDS_READ,
};

export function applyEdits(source, edits, id) {
  let out = source;
  for (const [find, replace] of edits) {
    const hits = out.split(find).length - 1;
    if (hits !== 1) throw new Error(`mutant ${id}: ${JSON.stringify(find)} matched ${hits} times`);
    out = out.replace(find, () => replace);
  }
  return out;
}

/** Lines an edit changes: its find text after the prefix it shares with its replacement. */
export function editedLines([find, replace]) {
  const a = find.split("\n");
  const b = replace.split("\n");
  let i = 0;
  while (i < a.length && i < b.length && a[i] === b[i]) i++;
  return a.slice(i).join("\n").trimEnd().split("\n").length;
}

export function mutated(source, mutant) {
  try {
    const text = applyEdits(source, mutant.edits, mutant.id);
    if (mutant.edits.length && text === source) return { why: "file is byte-identical after the edit" };
    return { text };
  } catch (err) {
    return { why: err.message };
  }
}

// null when the circuit does what the check expects, else what it did instead. An error that is
// not a failed constraint is thrown: a broken harness must never count as a kill.
export async function failure(built, nPublic, check) {
  if (check.probe) return check.probe(built);
  let w;
  try {
    w = await witness(built, check.input);
  } catch (err) {
    if (!/assert failed/i.test(String(err?.message ?? err))) throw err;
    return check.expect === "refused" ? null : "honest witness refused";
  }
  if (check.expect === "refused") return "bad witness accepted";
  const got = w.slice(1, 1 + nPublic).map(BigInt);
  return got.every((v, k) => v === check.expect[k]) ? null : "public signals differ";
}

export async function failures(built, nPublic, checks) {
  const red = [];
  for (const check of checks) {
    const why = await failure(built, nPublic, check);
    if (why) red.push({ check: check.name, why });
  }
  return red;
}

export function unreasoned(mutant) {
  return Boolean(mutant.equivalent) && !(typeof mutant.reason === "string" && mutant.reason.trim());
}

export function listErrors(mutants) {
  const ids = mutants.map((m) => m.id);
  const twice = [...new Set(ids.filter((id, k) => ids.indexOf(id) !== k))];
  const errors = twice.map((id) => `id ${id} is used by more than one mutant`);
  for (const m of mutants) {
    if (m.equivalent === undefined) continue;
    if (m.equivalent !== true) errors.push(`${m.id}: equivalent must be true or absent`);
    else if (unreasoned(m)) errors.push(`${m.id}: marked equivalent without a reason`);
    else if (!m.edits?.length) errors.push(`${m.id}: marked equivalent without an edit`);
  }
  return errors;
}

export function verdict(mutant, red) {
  if (red.length === 0) return mutant.equivalent ? "EQUIVALENT" : "SURVIVED";
  if (mutant.equivalent) return "UNEXPECTED";
  const names = red.map((r) => r.check);
  const missing = (mutant.by ?? []).filter((name) => !names.includes(name));
  return missing.length === 0 ? "KILLED" : "UNEXPECTED";
}

function stage(dir, sources) {
  rmSync(dir, { recursive: true, force: true });
  mkdirSync(dir, { recursive: true });
  for (const name of sources) cpSync(join(CIR, name), join(dir, name), { recursive: true });
}

// test/kit.mjs caches a witness calculator by wasm path for the life of the process, so a build path
// used twice judges the second source with the first one's calculator. The path is a counter, never an id.
let staged = 0;

async function judge(circuit, mutant, checks) {
  const dir = join(circuit.run, String(staged++));
  stage(dir, circuit.sources);
  try {
    const file = join(dir, mutant.file);
    const edit = mutated(readFileSync(file, "utf8"), mutant);
    if (edit.why) return { id: mutant.id, status: "NOT-APPLIED", red: [], detail: edit.why };
    writeFileSync(file, edit.text);
    let built;
    try {
      built = compile(join(dir, circuit.main), join(dir, "build"));
    } catch (err) {
      return { id: mutant.id, status: "INVALID", red: [], detail: String(err.message).slice(-400) };
    }
    const red = await failures(built, circuit.nPublic, checks);
    const status = verdict(mutant, red);
    return { id: mutant.id, status, red, detail: status === "EQUIVALENT" ? mutant.reason : undefined };
  } catch (err) {
    return { id: mutant.id, status: "ERROR", red: [], detail: String(err?.message ?? err).slice(-400) };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

export function selection(mutants, args) {
  const flag = (name) => (args.includes(name) ? String(args[args.indexOf(name) + 1] ?? "") : null);
  const errors = ["--from", "--count"]
    .filter((name) => flag(name) !== null && !/^\d+$/.test(flag(name)))
    .map((name) => `${name} must be a non-negative integer, got ${JSON.stringify(flag(name))}`);
  const only = flag("--only")?.split(",").filter(Boolean);
  const unknown = (only ?? []).filter((id) => !mutants.some((m) => m.id === id));
  if (unknown.length) errors.push(`--only ids not in the list: ${unknown.join(", ")}`);
  if (errors.length) return { ok: false, errors };
  const from = Number(flag("--from") ?? 0);
  const picked = only
    ? mutants.filter((m) => only.includes(m.id))
    : mutants.slice(from, from + Number(flag("--count") ?? mutants.length));
  return picked.length ? { ok: true, picked } : { ok: false, errors: ["the selection runs zero mutants"] };
}

function refused(name, errors) {
  for (const error of errors) console.error(`REFUSED ${name}: ${error}`);
  return 1;
}

async function main(args) {
  const entry = RUNNABLE[args[0]];
  if (!entry)
    throw new Error(
      `usage: mutants.run.mjs <${Object.keys(RUNNABLE).join("|")}> [--from N] [--count M] [--only id,id]`,
    );
  const circuit = { scratch: `${SCRATCH}-${args[0]}`, sources: SOURCES, ...entry };
  const listed = listErrors(circuit.mutants);
  if (listed.length) return refused(args[0], listed);
  const chosen = selection(circuit.mutants, args);
  if (!chosen.ok) return refused(args[0], chosen.errors);
  mkdirSync(circuit.scratch, { recursive: true });
  circuit.run = mkdtempSync(join(circuit.scratch, "run-"));
  try {
    return await judged(args[0], circuit, chosen.picked);
  } finally {
    rmSync(circuit.run, { recursive: true, force: true });
  }
}

async function judged(name, circuit, picked) {
  const checks = circuit.checks(await loadCrypto());
  const base = await judge(circuit, { id: "baseline", file: circuit.main, edits: [] }, checks);
  console.log(`BASELINE ${name} ${base.status === "SURVIVED" ? "GREEN" : "RED"} (${checks.length} checks)`);
  if (base.status !== "SURVIVED") {
    console.log(JSON.stringify(base, null, 2));
    return 2;
  }
  const results = [];
  for (const mutant of picked) {
    const r = await judge(circuit, mutant, checks);
    results.push(r);
    const by = r.red.map((x) => `${x.check} [${x.why}]`).join("; ");
    console.log(
      `${r.status} ${name}/${r.id} (${mutant.file})${by ? ` by ${by}` : ""}${r.detail ? ` :: ${r.detail}` : ""}`,
    );
  }
  const count = (status) => results.filter((r) => r.status === status).length;
  const summary = {
    circuit: name,
    run: results.length,
    killed: count("KILLED"),
    survived: count("SURVIVED"),
  };
  const equivalent = count("EQUIVALENT");
  summary.unjudged = results.length - summary.killed - summary.survived - equivalent;
  if (equivalent) summary.equivalent = equivalent;
  if (count("NOT-APPLIED")) summary.notApplied = count("NOT-APPLIED");
  console.log(`SUMMARY ${JSON.stringify(summary)}`);
  if (summary.survived) return 3;
  return summary.unjudged ? 4 : 0;
}

if (process.argv[1] === fileURLToPath(import.meta.url)) process.exit(await main(process.argv.slice(2)));
