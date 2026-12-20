// HEAVY (circom + witness generation): burst only, through burst-run.sh.
//   FUZZ_TREE=$(git rev-parse HEAD:circuits/v3) node circuits/v3/fuzz/run.mjs <target> <shard>
//   shard: io:<from>-<to> (seed range, both ends included) | wires | canary:<id> | weaken:<from>-<to>
//   weaken: the `<==` sites of the target (core.mjs weakenings), each turned into `<--` and run through the r1cs checks.
// Exit 0 pass, 1 findings (a canary: the canary survived), 2 harness error, 3 refused (already passed on this tree).
import { spawnSync } from "node:child_process";
import { existsSync, readFileSync, rmSync } from "node:fs";
import { dirname, join } from "node:path";
import { R, loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { BUILD, CIR, REPO, compile, ser, writeText } from "../test/kit.mjs";
import {
  failing,
  getAt,
  holds,
  label,
  loadR1cs,
  paths,
  perturbations,
  rng,
  run,
  sameList,
  setAt,
  symIndex,
  weakenings,
} from "./core.mjs";
import { alternative, determinacy, resolve } from "./determinacy.mjs";

const KEEP_INPUTS = 20;
const [targetName, shard] = process.argv.slice(2);
const tree = process.env.FUZZ_TREE ?? "";

function stop(code, message) {
  console.error(`fuzz: ${message}`);
  process.exit(code);
}

if (!/^[0-9a-f]{40}$/.test(tree))
  stop(2, "FUZZ_TREE must be the circuits/v3 tree hash (git rev-parse HEAD:circuits/v3)");
const io = /^io:(\d+)-(\d+)$/.exec(shard ?? "");
const canaryId = /^canary:([\w-]+)$/.exec(shard ?? "")?.[1];
const weaken = /^weaken:(\d+)-(\d+)$/.exec(shard ?? "");
if (!io && !canaryId && !weaken && shard !== "wires")
  stop(2, "shard must be io:<from>-<to>, wires, canary:<id> or weaken:<from>-<to>");

const T = await import(`./${targetName}.target.mjs`);
const OUT = join(REPO, "v3/docs/fuzz", targetName, `${shard.replace(":", "_")}.json`);
if (existsSync(OUT)) {
  const prev = JSON.parse(readFileSync(OUT, "utf8"));
  if (prev.tree === tree && prev.pass)
    stop(3, `${shard} already passed on circuits/v3 tree ${tree} (${OUT})`);
}

function build() {
  const file = join(CIR, T.main);
  const dir = join(BUILD, `fuzz-${targetName}${canaryId ? `-${canaryId}` : ""}`);
  const stamp = join(dir, "TREE");
  const reuse = existsSync(stamp) && readFileSync(stamp, "utf8") === tree;
  if (!canaryId) {
    const built = reuse ? compileCached(file, dir) : compile(file, dir);
    writeText(stamp, tree);
    return built;
  }
  const [from, to] = T.canaries[canaryId] ?? stop(2, `no canary ${canaryId}`);
  const src = readFileSync(file, "utf8");
  if (src.split(from).length !== 2) stop(2, `canary ${canaryId}: anchor must match once`);
  const mutant = join(dirname(file), `_fuzz_${canaryId}.circom`);
  writeText(mutant, src.replace(from, to));
  try {
    return compile(mutant, dir);
  } finally {
    rmSync(mutant, { force: true });
  }
}

function compileCached(file, dir) {
  const base = file
    .split("/")
    .pop()
    .replace(/\.circom$/, "");
  return {
    base,
    r1cs: join(dir, `${base}.r1cs`),
    wasm: join(dir, `${base}_js`, `${base}.wasm`),
    sym: join(dir, `${base}.sym`),
    calcJs: join(dir, `${base}_js`, "witness_calculator.js"),
    dir,
  };
}

const t0 = Date.now();
const C = await loadCrypto();
const built = build();
const { map: sym, slots } = symIndex(built, T.publicNames);
if (slots.some((s) => s == null || s < 0)) stop(2, "a public signal has no witness slot");
const r1cs = await loadR1cs(built.r1cs);
const counts = { cases: 0, refused: 0, newStatement: 0, benign: 0, findings: 0, errors: 0 };
const findings = [];
const benignSeen = new Map();
const errors = [];

function finding(kind, at, x, detail) {
  counts.findings++;
  const keep = findings.length < KEEP_INPUTS;
  findings.push({ kind, ...at, detail, ...(keep && x ? { input: ser(x) } : {}) });
}

async function judge(h, at, x) {
  counts.cases++;
  const res = await run(built, x, slots);
  const s = T.spec(C, x);
  if (!res.ok && !res.refused) {
    counts.errors++;
    if (errors.length < KEEP_INPUTS) errors.push({ ...at, error: res.error });
    return;
  }
  if (!res.ok) {
    counts.refused++;
    if (!s.why.length)
      finding("valid-refused", at, x, "the spec accepts this input and the circuit refuses it");
    return;
  }
  const r1csNote = () => `r1cs: ${failing(r1cs, res.w.map(BigInt)).length} constraints fail`;
  if (s.why.length) return finding("spec-invalid-accepted", at, x, `${s.why.join("; ")}; ${r1csNote()}`);
  if (!sameList(res.publics.slice(0, s.outputs.length), s.outputs))
    return finding("output-mismatch", at, x, `circuit outputs differ from the spec outputs; ${r1csNote()}`);
  if (!sameList(res.publics, h.publics)) return void counts.newStatement++;
  const bad = failing(r1cs, res.w.map(BigInt));
  if (bad.length)
    return finding("wasm-r1cs-disagree", at, x, `constraints ${bad.slice(0, 5).join(",")} fail`);
  const why = T.benign(C, x, h.input, at.where);
  if (!why) return finding("same-publics-other-opening", at, x, "all publics equal the honest ones");
  counts.benign++;
  benignSeen.set(why, (benignSeen.get(why) ?? 0) + 1);
}

async function seedRun(seed) {
  const r = rng(seed);
  const h = T.honest(C, r);
  const base = await run(built, h.input, slots);
  const s = T.spec(C, h.input);
  counts.cases++;
  const at = { seed, where: "honest", mode: "honest" };
  if (!base.ok) return finding("completeness", at, h.input, base.error ?? "honest input refused");
  if (
    !sameList(base.publics, h.publics) ||
    s.why.length ||
    !sameList(s.outputs, h.publics.slice(0, s.outputs.length))
  )
    return finding("completeness", at, h.input, `publics or spec disagree: ${s.why.join("; ")}`);
  const bad = failing(r1cs, base.w.map(BigInt));
  if (bad.length)
    return finding("wasm-r1cs-disagree", at, h.input, `honest witness fails ${bad.length} constraints`);
  const seen = new Set([JSON.stringify(ser(h.input))]);
  const tryBoth = async (where, kind, x, keep, focus) => {
    for (const mode of ["raw", "adapted"]) {
      const y = mode === "raw" ? x : T.rederive(C, structuredClone(x), keep, focus);
      const key = JSON.stringify(ser(y));
      if (seen.has(key)) continue;
      seen.add(key);
      await judge(h, { seed, where, change: kind, mode }, y);
    }
  };
  const all = paths(h.input);
  for (const p of all) {
    const focus = p.length > 1 ? p[1] : null;
    for (const [kind, v] of perturbations(getAt(h.input, p), r, C.baby.subOrder))
      await tryBoth(label(p), kind, setAt(h.input, p, v), new Set([p[0]]), focus);
    const q = all[Number(r.below(all.length))];
    const swapped = setAt(setAt(h.input, p, getAt(h.input, q)), q, getAt(h.input, p));
    await tryBoth(label(p), `swap:${label(q)}`, swapped, new Set([p[0], q[0]]), focus);
  }
  for (const [where, over] of T.extras(C, h.input))
    await tryBoth(where, "extra", { ...structuredClone(h.input), ...over }, new Set(Object.keys(over)), null);
}

function nameIndex(symMap) {
  const names = new Map();
  for (const [n, i] of symMap) if (i >= 0 && !names.has(i)) names.set(i, n);
  return names;
}

// r1cs-level checks on one honest witness. A wire in no constraint, a public that moves alone, or an output the
// inputs do not fix is a finding. An internal wire the inputs do not fix must match a triaged T.hints rule.
async function r1csChecks(b, cs, symMap) {
  const h = T.honest(C, rng(0));
  const res = await run(b, h.input, []);
  if (!res.ok) stop(2, "honest seed 0 refused");
  if (res.w.length !== cs.nVars) stop(2, `witness has ${res.w.length} wires, r1cs ${cs.nVars}`);
  const names = nameIndex(symMap);
  const nameOf = (i) => names.get(i) ?? `wire ${i}`;
  const w = res.w.map(BigInt);
  const nPublic = cs.nOutputs + cs.nPubInputs;
  const out = { findings: [], benign: new Map(), cases: 0 };
  const flag = (kind, where, detail) => out.findings.push({ kind, where, detail });
  const benign = (why) => out.benign.set(why, (out.benign.get(why) ?? 0) + 1);
  for (let i = 1; i < cs.nVars; i++) {
    out.cases++;
    const ks = cs.touching[i];
    if (!ks.length) {
      flag("wire-unconstrained", nameOf(i), "the wire is in no constraint");
      continue;
    }
    const moved = [...w];
    moved[i] = (w[i] + 1n) % R;
    if (!ks.every((k) => holds(cs.constraints[k], moved))) continue;
    if (i <= nPublic)
      flag("public-wire-loose", nameOf(i), "the public moves alone and every constraint holds");
    else benign("internal wire moves alone, every constraint holds, all publics unchanged");
  }
  const inputs = paths(h.input).map((p) => [p, symMap.get(`main.${label(p)}`) ?? -1]);
  for (const [p, i] of inputs)
    if (i < 0 && !T.folded[p[0]])
      flag("input-dropped", label(p), "the input has no r1cs wire and no T.folded reason");
  const analysis = determinacy(
    cs,
    w,
    inputs.map(([, i]) => i).filter((i) => i > 0),
  );
  if (analysis.drift >= 0)
    stop(2, `determinacy solved ${nameOf(analysis.drift)} to a value the wasm did not`);
  const { loose, witness: alt } = alternative(cs, w, analysis);
  const at = (n) => (symMap.get(n) >= 0 ? w[symMap.get(n)] : undefined);
  const undetermined = [];
  for (let i = cs.nOutputs + 1; i < cs.nVars; i++) {
    if (analysis.det[i]) continue;
    const n = nameOf(i);
    undetermined.push(n);
    const rule = T.hints.find(([re, , when]) => re.test(n) && (!when || when(n, at)));
    if (rule) benign(rule[1]);
    else flag("undetermined-wire", n, "the inputs do not fix this wire and no T.hints rule covers it");
  }
  for (const i of loose) {
    const moved = alt ? alt.moved.map(nameOf).join(", ") : "";
    const detail = alt?.moved.includes(i)
      ? `second witness: moving ${nameOf(alt.source)} and re-solving moves ${moved}; every constraint holds`
      : "the inputs do not fix this output (no concrete second witness found)";
    flag(alt?.moved.includes(i) ? "alt-witness" : "output-undetermined", nameOf(i), detail);
  }
  for (const f of relation(cs, w, analysis, h, inputs, symMap)) {
    if (f.benign) benign(f.benign);
    else flag(f.kind, f.where, f.detail);
  }
  out.summary = {
    nVars: cs.nVars,
    nConstraints: cs.constraints.length,
    honestFails: failing(cs, w).length,
    undeterminedCount: undetermined.length,
    undetermined: undetermined.slice(0, 300),
  };
  return out;
}

// The io perturbations of each input, raw and adapted (folded inputs adapted only), solved through the r1cs
// instead of the wasm and judged by the spec: a check moved off an input (`<==` weakened to `<--`) is an accept.
function relation(cs, w, analysis, h, inputs, symMap) {
  const pub = T.publicNames.map((n) => symMap.get(`main.${n}`));
  const wired = inputs.filter(([, i]) => i > 0);
  const r = rng(1);
  const out = [];
  const judgeR1cs = (y, where) => {
    const res = resolve(
      cs,
      analysis,
      w,
      wired.map(([q, i]) => [i, BigInt(getAt(y, q))]),
    );
    if (!res.ok) return;
    const publics = pub.map((i) => res.val[i]);
    const s = T.spec(C, y);
    if (s.why.length)
      return out.push({ kind: "r1cs-spec-invalid-accepted", where, detail: s.why.join("; ") });
    if (!sameList(publics.slice(0, s.outputs.length), s.outputs))
      return out.push({
        kind: "r1cs-output-mismatch",
        where,
        detail: "r1cs outputs differ from the spec outputs",
      });
    if (!sameList(publics, h.publics)) return out.push({ benign: "r1cs accepts a spec-valid new statement" });
    const why = T.benign(C, y, h.input, where.split(" ")[0]);
    out.push(why ? { benign: why } : { kind: "r1cs-same-publics", where, detail: "all publics equal" });
  };
  for (const [p, wire] of inputs)
    for (const [change, v] of perturbations(getAt(h.input, p), r, C.baby.subOrder)) {
      const x = setAt(h.input, p, v);
      if (wire > 0) judgeR1cs(x, `${label(p)} ${change} raw`);
      const y = T.rederive(C, structuredClone(x), new Set([p[0]]), p.length > 1 ? p[1] : null);
      judgeR1cs(y, `${label(p)} ${change} adapted`);
    }
  return out;
}

async function wires() {
  const res = await r1csChecks(built, r1cs, sym);
  counts.cases += res.cases;
  for (const [why, n] of res.benign) {
    counts.benign += n;
    benignSeen.set(why, n);
  }
  for (const f of res.findings) finding(f.kind, { seed: 0, where: f.where, mode: "r1cs" }, null, f.detail);
  return { ...res.summary, circomspect: circomspect() };
}

async function weakenRun(from, to) {
  const file = join(CIR, T.main);
  const src = readFileSync(file, "utf8");
  const sites = weakenings(src).slice(from, to + 1);
  const mutants = [];
  for (const site of sites) {
    const lines = src.split("\n");
    lines[site.line - 1] = lines[site.line - 1].replace("<==", "<--");
    const id = `weaken-${site.line}`;
    const mutant = join(dirname(file), `_fuzz_${id}.circom`);
    const dir = join(BUILD, `fuzz-${targetName}-${id}`);
    writeText(mutant, lines.join("\n"));
    let b;
    try {
      b = compile(mutant, dir);
    } finally {
      rmSync(mutant, { force: true });
    }
    const res = await r1csChecks(b, await loadR1cs(b.r1cs), symIndex(b, []).map);
    rmSync(dir, { recursive: true, force: true });
    const kinds = {};
    for (const f of res.findings) kinds[f.kind] = (kinds[f.kind] ?? 0) + 1;
    const caught = res.findings.length > 0;
    counts.cases++;
    if (site.feedsOutput && !caught)
      finding("weakening-survived", { seed: 0, where: `line ${site.line}`, mode: "weaken" }, null, site.text);
    const publicFirst = res.findings.filter((f) => f.kind !== "undetermined-wire").concat(res.findings);
    mutants.push({ ...site, caught, kinds, sample: publicFirst.slice(0, 3) });
    console.log(
      `${id} ${site.feedsOutput ? "feeds-output" : "check-only"} ${caught ? "CAUGHT" : "survived"} ${JSON.stringify(kinds)}`,
    );
  }
  return { mutants };
}

function circomspect() {
  // circomspect has no --version flag; --version exits 2, which read as "not installed" on burst.
  const probe = spawnSync("circomspect", ["--help"], { encoding: "utf8" });
  if (probe.status !== 0) return { available: false, note: "circomspect is not on PATH on this host" };
  const r = spawnSync("circomspect", ["-L", join(CIR, "node_modules"), join(CIR, T.main)], {
    encoding: "utf8",
    maxBuffer: 32 * 1024 * 1024,
  });
  const text = `${r.stdout}\n${r.stderr}`.replace(/\x1b\[[0-9;]*m/g, "");
  return {
    available: true,
    version: probe.stdout.split("\n")[0].trim(),
    status: r.status,
    output: text.slice(-20_000),
  };
}

let extra = {};
if (shard === "wires") extra = await wires();
else if (weaken) {
  // The unmutated circuit must pass first; otherwise every mutant would look caught.
  const base = await r1csChecks(built, r1cs, sym);
  if (base.findings.length) stop(2, `the unmutated circuit has ${base.findings.length} r1cs findings`);
  extra = await weakenRun(Number(weaken[1]), Number(weaken[2]));
} else {
  const [from, to] = io ? [Number(io[1]), Number(io[2])] : [0, 0];
  for (let seed = from; seed <= to; seed++) {
    await seedRun(seed);
    console.log(`seed ${seed}: ${JSON.stringify(counts)} ${((Date.now() - t0) / 1000).toFixed(0)} s`);
  }
}

const survived = canaryId ? counts.findings === 0 : counts.findings > 0;
const pass = counts.errors === 0 && !survived;
const doc = {
  target: targetName,
  shard,
  tree,
  circom: spawnSync(process.env.CIRCOM ?? "circom", ["--version"], { encoding: "utf8" }).stdout?.trim(),
  host: process.env.HOSTNAME ?? null,
  seconds: Math.round((Date.now() - t0) / 1000),
  pass,
  counts,
  benign: Object.fromEntries(benignSeen),
  findingKinds: {},
  errors,
  ...extra,
};
for (const f of findings) doc.findingKinds[f.kind] = (doc.findingKinds[f.kind] ?? 0) + 1;
doc.findings = findings.slice(0, 200);
writeText(OUT, `${JSON.stringify(doc, null, 2)}\n`);
console.log(`fuzz ${targetName} ${shard}: ${pass ? "PASS" : "FAIL"} ${JSON.stringify(counts)} -> ${OUT}`);
process.exit(counts.errors ? 2 : survived ? 1 : 0);
