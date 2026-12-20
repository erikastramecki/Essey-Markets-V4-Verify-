// R3 widening (Dec 15 item 3): one deletion mutant per `===` statement and per range component (Range, U64,
// Bps, and Num2Bits whose bits nothing reads) in every template of our own circuits/ sources that deposit, js4,
// js4c or loan_action instantiates, judged against that main's witness checks.
//   node formal/circuits/r3-deletions.mjs list                      (from the repo root; prints the mutants as JSON)
//   node formal/circuits/r3-deletions.mjs run <main> [--only id,id]  (HEAVY: one circom compile per mutant)
//   node formal/circuits/r3-deletions.mjs table <log dir>           (writes formal/circuits/R3-DELETIONS.md)
// A deletion can only widen what the circuit accepts, so the one kill that counts is `bad witness accepted`; any other
// red check is reported as RED-OTHER and not counted as a kill.

import { spawnSync } from "node:child_process";
import {
  copyFileSync,
  cpSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  readdirSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { dirname, join, relative, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const REPO = resolve(dirname(fileURLToPath(import.meta.url)), "../..");
const CIR = join(REPO, "circuits");
const RANGE_TEMPLATES = new Set(["Range", "U64", "Bps"]);

export const MAINS = {
  deposit: { main: "v3/deposit/deposit.circom", template: "Deposit", nPublic: 3 },
  js4: { main: "v3/joinsplit/js4.circom", template: "JS4", nPublic: 5 },
  js4c: { main: "v4/joinsplit/js4c.circom", template: "JS4C", nPublic: 5 },
  loan_action: { main: "v4/loan_action/loan_action.circom", template: "LoanAction", nPublic: 7 },
};

const code = (line) => line.replace(/\/\/.*$/, "");
const span = (a, b) => Array.from({ length: b - a + 1 }, (_, k) => a + k);

function ourIncludes(file, seen = new Set()) {
  if (seen.has(file)) return seen;
  seen.add(file);
  const text = readFileSync(join(CIR, file), "utf8");
  for (const m of text.matchAll(/^include "([^"]+)";/gm))
    if (!m[1].startsWith("circomlib/"))
      ourIncludes(relative(CIR, resolve(dirname(join(CIR, file)), m[1])), seen);
  return seen;
}

function closingLine(lines, from) {
  let depth = 0;
  for (let j = from; j < lines.length; j++)
    for (const ch of code(lines[j])) {
      if (ch === "{") depth++;
      if (ch === "}" && --depth === 0) return j;
    }
  throw new Error(`unbalanced braces from line ${from + 1}`);
}

function templatesOf(file) {
  const lines = readFileSync(join(CIR, file), "utf8").split("\n");
  const out = [];
  for (let i = 0; i < lines.length; i++) {
    const head = code(lines[i]).match(/^\s*template\s+(\w+)\s*\(/);
    if (!head) continue;
    const to = closingLine(lines, i);
    out.push({ name: head[1], file, from: i, to, lines });
    i = to;
  }
  return out;
}

function reachable(all, root) {
  const byName = new Map(all.map((t) => [t.name, t]));
  const seen = new Set();
  const walk = (name) => {
    if (seen.has(name) || !byName.has(name)) return;
    seen.add(name);
    const t = byName.get(name);
    for (const m of t.lines
      .slice(t.from + 1, t.to)
      .map(code)
      .join("\n")
      .matchAll(/\b([A-Z]\w*)\s*\(/g))
      walk(m[1]);
  };
  walk(root);
  return seen;
}

function checkSites(t) {
  const out = [];
  for (let i = t.from + 1; i < t.to; i++) {
    if (!code(t.lines[i]).includes("===")) continue;
    let end = i;
    while (!code(t.lines[end]).includes(";")) end++;
    out.push({ kind: "check", lines: span(i, end) });
  }
  return out;
}

function rangeSites(t) {
  const body = span(t.from + 1, t.to - 1);
  const out = [];
  for (const i of body) {
    const m = code(t.lines[i]).match(/^\s*(?:component\s+)?(\w+)\s*(?:\[[^\]]*\])*\s*=\s*(\w+)\s*\(/);
    if (!m) continue;
    const [, name, kind] = m;
    const uses = body.filter((k) => new RegExp(`\\b${name}\\b`).test(code(t.lines[k])));
    const readsBits = uses.some((k) =>
      new RegExp(`\\b${name}\\b(?:\\[[^\\]]*\\])*\\.out`).test(code(t.lines[k])),
    );
    if (RANGE_TEMPLATES.has(kind) || (kind === "Num2Bits" && !readsBits))
      out.push({ kind: `range ${kind}`, lines: uses });
  }
  return out;
}

export function deletionMutants() {
  const byId = new Map();
  for (const [main, spec] of Object.entries(MAINS)) {
    const all = [...ourIncludes(spec.main)].flatMap(templatesOf);
    const live = reachable(all, spec.template);
    for (const t of all.filter((x) => live.has(x.name)))
      for (const site of [...checkSites(t), ...rangeSites(t)]) {
        const id = `${t.file.replace(/\.circom$/, "").replace(/\//g, "-")}-${t.name}-L${site.lines[0] + 1}`;
        if (byId.has(id)) {
          byId.get(id).mains.push(main);
          continue;
        }
        byId.set(id, {
          id,
          kind: site.kind,
          file: t.file,
          template: t.name,
          lines: site.lines.map((k) => k + 1),
          text: site.lines.map((k) => t.lines[k].trim()).join(" ⏎ "),
          mains: [main],
        });
      }
  }
  return [...byId.values()];
}

function deleted(source, mutant) {
  const lines = source.split("\n");
  const moved = mutant.lines.find((n) => !mutant.text.includes(lines[n - 1].trim()));
  if (moved) return { why: `${mutant.file}:${moved} no longer holds ${JSON.stringify(mutant.text)}` };
  return { text: lines.filter((_, k) => !mutant.lines.includes(k + 1)).join("\n") };
}

function stage(dir, mainFile) {
  for (const name of ["v3/lib", "v4/lib", dirname(mainFile)])
    cpSync(join(CIR, name), join(dir, name), {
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

async function failure(calc, check, nPublic, ser) {
  let w;
  try {
    w = await calc.calculateWitness(ser(check.input), true);
  } catch (err) {
    if (!/assert failed/i.test(String(err?.message ?? err))) throw err;
    return check.expect === "refused" ? null : "honest witness refused";
  }
  if (check.expect === "refused") return "bad witness accepted";
  const got = w.slice(1, 1 + nPublic).map(BigInt);
  return got.every((v, k) => v === check.expect[k]) ? null : "public signals differ";
}

async function redChecks(ctx, built, isBaseline) {
  const calc = await calculatorOf(built);
  const red = [];
  for (const check of ctx.checks) {
    const why = await failure(calc, check, ctx.spec.nPublic, ctx.kit.ser);
    if (why) red.push({ check: check.name, why });
    if (why === "bad witness accepted" && !isBaseline) break;
  }
  return red;
}

async function judge(ctx, k, mutant) {
  const dir = join(ctx.run, String(k));
  stage(dir, ctx.spec.main);
  try {
    const file = join(dir, mutant.file ?? ctx.spec.main);
    const edit = mutant.lines.length ? deleted(readFileSync(file, "utf8"), mutant) : {};
    if (edit.why) return { status: "NOT-APPLIED", red: [], detail: edit.why };
    if (edit.text) writeFileSync(file, edit.text);
    let built;
    try {
      built = ctx.kit.compile(join(dir, ctx.spec.main), join(dir, "build"));
    } catch (err) {
      return { status: "INVALID", red: [], detail: String(err.message).slice(-400) };
    }
    const red = await redChecks(ctx, built, !mutant.lines.length);
    const status = !red.length
      ? "SURVIVED"
      : red.some((r) => r.why === "bad witness accepted")
        ? "KILLED"
        : "RED-OTHER";
    return { status, red, constraints: built.counts.nonLinear + built.counts.linear };
  } catch (err) {
    return { status: "ERROR", red: [], detail: String(err?.message ?? err).slice(-400) };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

async function checksOf(main) {
  if (main === "loan_action")
    return (await import(join(CIR, "v4/loan_action/checks.mjs"))).loanActionChecks();
  const C = await (await import(join(REPO, "scripts/v3/spikes/crypto.mjs"))).loadCrypto();
  if (main === "js4c") return (await import(join(CIR, "v4/joinsplit/checks.mjs"))).js4cChecks(C);
  if (main === "js4") return (await import(join(CIR, "v3/joinsplit/mutants.checks.mjs"))).js4Checks(C);
  return (await import(join(CIR, "v3/deposit/mutants.checks.mjs"))).depChecks(C);
}

async function run(main, args) {
  const spec = MAINS[main];
  if (!spec) throw new Error(`usage: r3-deletions.mjs run <${Object.keys(MAINS).join("|")}> [--only id,id]`);
  const only = args.includes("--only") ? args[args.indexOf("--only") + 1].split(",") : null;
  const picked = deletionMutants().filter((m) => m.mains.includes(main) && (!only || only.includes(m.id)));
  const scratch = process.env.R3_DEL_SCRATCH ?? join(tmpdir(), "r3-del");
  mkdirSync(scratch, { recursive: true });
  const ctx = {
    spec,
    run: mkdtempSync(join(scratch, "run-")),
    kit: await import(join(CIR, "v3/test/kit.mjs")),
  };
  try {
    ctx.checks = await checksOf(main);
    const base = await judge(ctx, "base", { lines: [] });
    const green = base.status === "SURVIVED";
    console.log(
      `BASELINE ${main} ${green ? "GREEN" : "RED"} (${ctx.checks.length} checks, ${base.constraints} constraints)`,
    );
    if (!green) return (console.log(JSON.stringify(base)), 2);
    const tally = {};
    for (const [k, mutant] of picked.entries()) {
      const r = await judge(ctx, k, mutant);
      tally[r.status] = (tally[r.status] ?? 0) + 1;
      const by = r.red.map((x) => `${x.check} [${x.why}]`).join("; ");
      const delta = r.constraints === undefined ? "" : ` Δ${r.constraints - base.constraints}`;
      console.log(`${r.status} ${main}/${mutant.id}${delta} :: ${by || r.detail || "no check red"}`);
    }
    console.log(`SUMMARY ${JSON.stringify({ main, run: picked.length, ...tally })}`);
    return tally.KILLED === picked.length ? 0 : 3;
  } finally {
    rmSync(ctx.run, { recursive: true, force: true });
  }
}

function readLogs(dir) {
  const byMain = {};
  const lib = new Map();
  for (const name of readdirSync(dir).filter((n) => n.endsWith(".out"))) {
    for (const line of readFileSync(join(dir, name), "utf8").split("\n")) {
      const m = line.match(
        /^(KILLED|SURVIVED|RED-OTHER|INVALID|ERROR|NOT-APPLIED) (\w+)\/(\S+) Δ?(-?\d*) ?:: (.*)$/,
      );
      if (m) {
        const slot = (byMain[m[3]] ??= {});
        if (slot[m[2]]?.status !== "KILLED") slot[m[2]] = { status: m[1], delta: m[4], by: m[5] };
      }
      const l = line.match(/^([A-Z-]+) lib\/(\w+) \([^)]*\)(?: by (.*?))?(?: :: (.*))?$/);
      if (l) lib.set(l[2], { status: l[1], by: l[3] ?? l[4] ?? "" });
    }
  }
  return { byMain, lib };
}

// Mutants no main's witness checks kill, and what covers each instead. `lib`: the same deletion in the CB-2 lib list
// (circuits/v3/lib/mutants.mjs), judged by its gate tests. `kind` + `reason`: EQUIVALENT is an argument citing the
// lines that force it; DETECTED is a real widening that only a determinism check catches, never an exclusion.
const lib = (id, note) => ({ lib: id, note });
const equivalent = (reason) => ({ kind: "EQUIVALENT", reason });
const DETECTED = "DETECTED (Det check)";
export const ELSEWHERE = {
  "v3-lib-divrem-DivRem-L22": lib("D1"),
  "v3-lib-divrem-DivRem-L23": lib("D2"),
  "v3-lib-divrem-DivRem-L26": lib("D3"),
  "v3-lib-divrem-DivRem-L28": lib("D4"),
  "v3-lib-divrem-DivRem-L30": lib("D6"),
  "v3-lib-divrem-DivRem-L35": lib("D5"),
  "v3-lib-divrem-DivRem-L37": lib("D10"),
  "v3-lib-divrem-DivRem-L39": lib("D9"),
  "v3-lib-divrem-DivRem-L41": lib("D12"),
  "v3-lib-divrem-DivRem-L46": lib("D11"),
  "v3-lib-divrem-DivRem-L48": lib("D13"),
  "v3-lib-divrem-DivRem-L50": lib("D7"),
  "v3-lib-divrem-DivRem-L52": lib("D14"),
  "v3-lib-divrem-DivRem-L57": lib("D8"),
  "v3-lib-fee_lane-FeeLane-L47": lib("F11"),
  "v3-lib-fee_lane-FeeLane-L49": lib("F9"),
  "v3-lib-fee_lane-FeeLane-L51": lib("F10"),
  "v3-lib-fee_lane-FeeLane-L56": equivalent(
    "Num2Bits(14) of the constant MAX_FEE_BPS() = 1000 (v3/lib/fee_lane.circom:55-57, v3/lib/domains.circom:211-213) accepts every witness",
  ),
  "v3-lib-fee_lane-FeeLane-L61": lib("F4"),
  "v3-lib-fee_lane-FeeLane-L70": lib("F8"),
  "v3-lib-fee_lane-FeeLane-L76": equivalent(
    "cap = maxLtBase.out·(fee_max − base) + base with a boolean LessThan(64) output on two inputs already ranged to 64 bits, so cap is fee_max or base (v3/lib/fee_lane.circom:47-52, :72-75)",
  ),
  "v3-lib-fee_lane-FeeLane-L83": equivalent(
    "lo = minLtCap.out·(fee_min − cap) + cap is fee_min or cap, both 64-bit (v3/lib/fee_lane.circom:49-50, :76-82)",
  ),
  "v3-lib-fee_lane-FeeLane-L104": lib("F7"),
  "v3-lib-fee_lane-FeeLane-L109": lib("F2"),
  "v3-lib-fee_lane-FeeLane-L111": lib("F3"),
  "v3-lib-fee_lane-FeeLane-L116": lib("F1"),
  "v3-lib-fee_lane-FeeLane-L151": lib("F5"),
  "v3-lib-ecdh_blind-NotIdentity-L18": lib(
    "E5",
    "E5 deletes NotIdentity(Pub) (v3/lib/ecdh_blind.circom:46-48); deleting the template's one check (:18) removes that check and NotIdentity(E), so every witness E5 lets through, this mutant lets through",
  ),
  "v3-lib-ecdh_blind-EcdhBlind-L40": lib("E6"),
  "v3-lib-ecdh_blind-EcdhBlind-L66": equivalent(
    "with d3.yout === pubY kept and Pub on the curve (v3/lib/ecdh_blind.circom:42-44, :67), a x² + y² = 1 + d x² y² leaves x = ±d3.xout, and (−x, y) = −(8·P') = 8·(−P') is in the subgroup too, so the accepted Pub set is unchanged",
  ),
  "v3-lib-ecdh_blind-EcdhBlind-L67": lib("E3"),
  "v3-lib-escalarmul_safe-MontgomeryAddSafe-L26": equivalent(
    "at dx = 0, sameX = 1 forces lamda = 0 (:31) and then lamda·dx === dy (:30) forces dy = 0, so sameY = 1 already (v3/lib/escalarmul_safe.circom:20-31)",
  ),
  "v3-lib-escalarmul_safe-MontgomeryAddSafe-L30": {
    kind: DETECTED,
    reason:
      "lamda is a <-- hint (v3/lib/escalarmul_safe.circom:29); deleting its pin leaves lamda free, which a witness calculator never shows because it recomputes the hint. Caught as a free signal: ARG-GLUE-2-SIX §8 negative control M1 is this deletion and leaves out[0], out[1] undetermined (evidence/arg-glue-2-six/six-check/mut.out)",
  },
  "v3-lib-escalarmul_safe-MontgomeryAddSafe-L31": equivalent(
    "at sameX = 1 the output is the doubling, out = addX + sameX·(dbl.out − addX) (v3/lib/escalarmul_safe.circom:40-41), so a free lamda there reaches no output",
  ),
};

const cell = (s) => String(s).replace(/\|/g, "\\|").replace(/\n/g, " ");

export function impliedProofs() {
  const run = spawnSync("python3", [join(REPO, "formal/circuits/r3-implied.py")], {
    cwd: REPO,
    encoding: "utf8",
  });
  if (run.status !== 0) throw new Error(run.stderr || run.stdout);
  const out = new Map();
  for (const line of run.stdout.split("\n")) {
    const m = line.match(/^(PROVED|DETECTED) (\S+) (.*)$/);
    if (m) out.set(m[2], { kind: m[1], reason: m[3] });
  }
  return out;
}

function verdictOf(m, results, libMap, proofs) {
  const kill = m.mains.map((main) => [main, results[main]]).find(([, r]) => r?.status === "KILLED");
  if (kill) return { verdict: "KILLED", how: `${kill[0]}: ${kill[1].by.split("; ")[0]}` };
  const ran = m.mains.filter((main) => results[main]);
  if (!ran.length) return { verdict: "NOT RUN", how: "no log line" };
  const allSurvived = ran.every((main) => results[main].status === "SURVIVED");
  if (!allSurvived) {
    const otherStatus = ran.map((main) => `${main} ${results[main].status}`).join(", ");
    return { verdict: "MISSED", how: otherStatus };
  }
  const proof = proofs.get(m.id);
  const other = ELSEWHERE[m.id];
  if (!other) {
    if (ran.length < m.mains.length)
      return { verdict: "NOT RUN", how: `survived ${ran.join(", ")}; other mains not run` };
    if (proof) return { verdict: "EXCLUDED", how: `${proof.reason} (formal/circuits/r3-implied.py)` };
    return { verdict: "MISSED", how: "survived every main's checks; no exclusion" };
  }
  if (other.lib) {
    const r = libMap.get(other.lib);
    const how = `CB-2 lib \`${other.lib}\`: ${r ? `${r.status} ${r.by}` : "not run"}${other.note ? `; ${other.note}` : ""}`;
    if (!r) return { verdict: "NOT RUN", how };
    if (r.status === "KILLED") return { verdict: "KILLED", how };
    if (r.status === "EQUIVALENT") return { verdict: "EXCLUDED", how };
    return { verdict: "MISSED", how };
  }
  if (other.kind === "EQUIVALENT")
    return { verdict: "EXCLUDED", how: `${other.reason} Demonstrated by formal/circuits/r3-implied.py.` };
  return { verdict: other.kind, how: `${other.reason}. Shown not implied by formal/circuits/r3-implied.py.` };
}

// What r3-implied.py must print for each ELSEWHERE row: PROVED exactly for an EQUIVALENT argument or a CB-2 lib
// EQUIVALENT, DETECTED exactly for a DETECTED row, nothing for any other lib row. A PROVED id with no ELSEWHERE row
// is an exclusion the script argues alone; a DETECTED id must have a DETECTED row. verdictOf relies on both.
const PRINTED_FOR = { EQUIVALENT: "PROVED", [DETECTED]: "DETECTED" };

export function checkElsewhere(dir, elsewhere = ELSEWHERE, proofs = impliedProofs()) {
  const { byMain, lib } = readLogs(dir);
  for (const [id, other] of Object.entries(elsewhere)) {
    if (!other.lib && !Object.hasOwn(PRINTED_FOR, other.kind))
      throw new Error(`${id}: kind ${other.kind} is not one of ${Object.keys(PRINTED_FOR).join(", ")}`);
    const libStatus = other.lib && (lib.get(other.lib)?.status ?? "not run");
    const want = PRINTED_FOR[other.lib ? libStatus : other.kind];
    const got = proofs.get(id)?.kind;
    if (got !== want) {
      const written = other.lib ? `CB-2 lib ${other.lib} ${libStatus}` : other.kind;
      throw new Error(`${id}: written ${written}, but r3-implied.py prints ${got ?? "nothing"}`);
    }
  }
  for (const [id, proof] of proofs) {
    if (proof.kind === "DETECTED" && elsewhere[id]?.kind !== DETECTED)
      throw new Error(`${id}: r3-implied.py prints DETECTED, but it has no ${DETECTED} row`);
    const killedIn = Object.entries(byMain[id] ?? {}).find(([, r]) => r.status === "KILLED");
    if (killedIn)
      throw new Error(
        `${id}: r3-implied.py prints ${proof.kind}, but ${killedIn[0]} KILLED it (${killedIn[1].by})`,
      );
  }
}

export function renderTable(dir) {
  const { byMain, lib } = readLogs(dir);
  const proofs = impliedProofs();
  const known = new Set(deletionMutants().map((m) => m.id));
  for (const id of proofs.keys())
    if (!known.has(id)) throw new Error(`r3-implied.py names unknown mutant ${id}`);
  checkElsewhere(dir, ELSEWHERE, proofs);
  const rows = deletionMutants().map((m) => ({ m, ...verdictOf(m, byMain[m.id] ?? {}, lib, proofs) }));
  const count = (v) => rows.filter((r) => r.verdict === v).length;
  const verdicts = [...new Set(rows.map((r) => r.verdict))].sort();
  const out = [
    "# R3 deletion mutants (generated by r3-deletions.mjs table; Dec 15 item 3)",
    "",
    `${rows.length} mutants: ${verdicts.map((v) => `${v} ${count(v)}`).join(", ")}.`,
    "",
    "| Mutant | Deleted (file:lines) | Mains (result, Δ constraints) | Tag | Killed by / mapped to / reason |",
    "|---|---|---|---|---|",
  ];
  for (const { m, verdict, how } of rows) {
    const per = m.mains
      .map((main) => {
        const r = byMain[m.id]?.[main];
        return r ? `${main} ${r.status}${r.delta ? ` Δ${r.delta}` : ""}` : `${main} not run`;
      })
      .join(", ");
    out.push(
      `| \`${m.id}\` | \`${cell(m.text)}\` (\`${m.file}:${m.lines.join(",")}\`) | ${per} | ${verdict} | ${cell(how)} |`,
    );
  }
  return `${out.join("\n")}\n`;
}

function table(dir) {
  const text = renderTable(dir);
  writeFileSync(join(REPO, "formal/circuits/R3-DELETIONS.md"), text);
  console.log(text.split("\n")[2]);
}

const [cmd, ...rest] = process.argv.slice(2);
if (cmd === "list") console.log(JSON.stringify(deletionMutants(), null, 1));
else if (cmd === "run") process.exit(await run(rest[0], rest.slice(1)));
else if (cmd === "table") table(resolve(rest[0]));
