// Usage, from circuits/v3:
//   node membership/mutants.mjs check                  anchors only
//   node membership/mutants.mjs circuit [name ...]     compiles: burst server only
//   node membership/mutants.mjs move [name ...]        sui move test in a scratch copy
// A mutant is killed when a named test turns red. Exit 1 when an outcome differs from `expect`.
import { spawnSync } from "node:child_process";
import { cpSync, mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const HERE = dirname(fileURLToPath(import.meta.url));
const REPO = join(HERE, "../../..");
const SCRATCH = process.env.B09_MUT ?? "/srv/essey/wt/B09-mut";
const LIST = JSON.parse(readFileSync(join(HERE, "mutants.json"), "utf8"));
const TARGET = {
  circuit: join(HERE, "membership.circom"),
  move: join(REPO, "move/v3/pool/sources/membership.move"),
};
const FORGE_TEST = join(HERE, "../test/b09-membership-forge.test.mjs");

export function mutate(source, mutant) {
  let text = source;
  for (const { find, replace } of mutant.edits) {
    const hits = source.split(find).length - 1;
    if (hits !== 1) throw new Error(`${mutant.name}: anchor matched ${hits} times: ${JSON.stringify(find)}`);
    text = text.replace(find, replace);
  }
  if (text === source) throw new Error(`${mutant.name}: the mutant equals the source`);
  return text;
}

function pick(kind, names) {
  const unknown = names.filter((n) => !LIST[kind].some((m) => m.name === n));
  if (unknown.length) throw new Error(`no ${kind} mutant named ${unknown.join(", ")}`);
  return names.length ? LIST[kind].filter((m) => names.includes(m.name)) : LIST[kind];
}

function sh(cmd, args, env = {}) {
  const r = spawnSync(cmd, args, {
    encoding: "utf8",
    env: { ...process.env, ...env },
    maxBuffer: 64 * 1024 * 1024,
  });
  return { status: r.status, text: `${r.stdout ?? ""}\n${r.stderr ?? ""}` };
}

function forgeSuite(circuit, out) {
  const run = sh(
    process.execPath,
    ["--test", "--test-concurrency=1", "--test-timeout=300000", "--test-reporter=tap", FORGE_TEST],
    { B09_CIRCUIT: circuit, B09_OUT: out },
  );
  const failed = [];
  let open = null;
  for (const line of run.text.split("\n")) {
    const head = line.match(/^\s*(not ok|ok) \d+ - (.*)$/);
    if (head) {
      open = head[1] === "not ok" ? { name: head[2], body: "" } : null;
      if (open) failed.push(open);
    } else if (open) open.body += line;
  }
  const named = (prefix) => failed.filter((f) => f.name.startsWith(prefix));
  return {
    ran: /^# tests \d+/m.test(run.text),
    compiled: named("compiles:").length === 0,
    forged: named("refused:").filter((f) => /witness was accepted/.test(f.body)),
    refusedOther: named("refused:").filter((f) => !/witness was accepted/.test(f.body)),
    honest: [...named("lanes:"), ...named("accepted:")],
    text: run.text,
  };
}

function circuitOutcome(mutant, source) {
  const dir = join(SCRATCH, "circuit", mutant.name);
  mkdirSync(dir, { recursive: true });
  const file = join(dir, "membership.circom");
  writeFileSync(file, mutate(source, mutant));
  const r = forgeSuite(file, join(dir, "build"));
  const names = (rows) => rows.map((f) => f.name).join(" | ");
  if (!r.ran || !r.compiled || r.refusedOther.length) return { status: "ERRORED", by: r.text.slice(-600) };
  if (r.forged.length) return { status: "KILLED", how: "forge accepted", by: names(r.forged) };
  if (r.honest.length) return { status: "KILLED", how: "honest case red", by: names(r.honest) };
  return { status: "SURVIVED" };
}

function moveSuite(pkg) {
  const run = sh("sui", ["move", "test", "--build-env", "testnet", "--path", pkg]);
  const failed = [...run.text.matchAll(/\[ FAIL\s+\] (\S+)/g)].map((m) => m[1].replace(/^privacy_v3::/, ""));
  return { ran: /Test result:/.test(run.text), failed: [...new Set(failed)].sort(), text: run.text };
}

function moveOutcome(mutant, source, pkg) {
  const file = join(pkg, "sources/membership.move");
  writeFileSync(file, mutate(source, mutant));
  const r = moveSuite(pkg);
  writeFileSync(file, source);
  if (!r.ran) return { status: "ERRORED", by: r.text.slice(-600) };
  if (r.failed.length) return { status: "KILLED", how: "test red", by: r.failed.join(" | ") };
  return { status: "SURVIVED" };
}

function baseline(kind, source) {
  if (kind === "circuit") {
    const r = forgeSuite(TARGET.circuit, join(SCRATCH, "circuit", "baseline"));
    const red = [...r.forged, ...r.refusedOther, ...r.honest];
    if (!r.ran || !r.compiled || red.length) throw new Error(`baseline is not green\n${r.text.slice(-1500)}`);
    return (mutant) => circuitOutcome(mutant, source);
  }
  const pkg = join(SCRATCH, "move/v3/pool");
  for (const name of ["pool", "config"]) {
    cpSync(join(REPO, "move/v3", name), join(SCRATCH, "move/v3", name), {
      recursive: true,
      filter: (p) => !p.endsWith("/build"),
    });
  }
  const r = moveSuite(pkg);
  if (!r.ran || r.failed.length) throw new Error(`baseline is not green\n${r.text.slice(-1500)}`);
  return (mutant) => moveOutcome(mutant, source, pkg);
}

const EXPECTED = { killed: "KILLED", equivalent: "SURVIVED", open: "SURVIVED" };

function main([kind, ...names]) {
  if (kind === "check") {
    for (const k of ["circuit", "move"]) {
      const source = readFileSync(TARGET[k], "utf8");
      for (const m of LIST[k]) mutate(source, m);
      console.log(`${k}: ${LIST[k].length} mutants, every anchor matched exactly once`);
    }
    return 0;
  }
  if (!TARGET[kind]) throw new Error("usage: mutants.mjs check | circuit [name ...] | move [name ...]");
  const source = readFileSync(TARGET[kind], "utf8");
  const chosen = pick(kind, names);
  for (const m of chosen) mutate(source, m);
  let wrong = 0;
  try {
    const outcome = baseline(kind, source);
    console.log(`${kind} baseline GREEN`);
    for (const m of chosen) {
      const o = outcome(m);
      const asExpected = o.status === EXPECTED[m.expect];
      if (!asExpected) wrong += 1;
      const label =
        o.status === "SURVIVED" ? `SURVIVED (${m.expect}: ${m.why ?? "no reason recorded"})` : o.status;
      const detail = [o.how, o.by].filter(Boolean).join(": ");
      console.log(
        `${kind}/${m.name} [${m.pins}] ${label}${detail ? ` -- ${detail}` : ""}${asExpected ? "" : " -- UNEXPECTED"}`,
      );
    }
  } finally {
    rmSync(SCRATCH, { recursive: true, force: true });
  }
  console.log(`${kind}: ${chosen.length} run, ${wrong} unexpected`);
  return wrong ? 1 : 0;
}

if (process.argv[1] === fileURLToPath(import.meta.url)) process.exit(main(process.argv.slice(2)));
