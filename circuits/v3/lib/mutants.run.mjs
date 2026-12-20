// Mutant runner for the shared lib list (CB-2). HEAVY: the gate files compile, so burst server only.
//   node lib/mutants.run.mjs [--from N] [--count M] [--only id,id]
// Each mutant is one edit of a scratch copy of the gate's sources under this run's own directory; the
// files in LIB.gate run against that copy, one process per file, until the test named in `by` fails.
// Exit 0 every mutant got its expected status, 1 the list or the selection is refused (nothing ran),
// 2 baseline red, 3 a mutant survived, 4 any other status that is not the expected one.

import { spawnSync } from "node:child_process";
import { cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { basename, join } from "node:path";
import { fileURLToPath } from "node:url";
import { SCRATCH, listErrors, mutated, selection, verdict } from "../joinsplit/mutants.run.mjs";
import { REPO } from "../test/kit.mjs";
import { LIB } from "./mutants.mjs";

const COPIED = [
  "circuits/v3",
  "scripts/v3",
  "packages/sdk-v3",
  "package.json",
  "tsconfig.json",
  "proto/sale_room_v2/tests/settle_fixtures.move",
];
const LINKED = ["node_modules", "circuits/v3/node_modules"];
const NEVER_COPIED = /(^|\/)(node_modules|build|\.tools)$|\.(zkey|ptau)$/;
const FILE_TIMEOUT_MS = 400_000;

function stage(dir) {
  for (const path of COPIED)
    cpSync(join(REPO, path), join(dir, path), { recursive: true, filter: (src) => !NEVER_COPIED.test(src) });
  for (const path of LINKED) symlinkSync(join(REPO, path), join(dir, path));
}

// A failed test counts only when its own assertion failed. Anything else (a compile that broke, a
// cancelled test, a crashed file) is thrown: a broken harness must never count as a kill.
export function failedTests(tap, file) {
  const red = [];
  for (const block of tap.split(/^\s*not ok \d+ - /m).slice(1)) {
    const name = block.slice(0, block.indexOf("\n"));
    const detail = block.split(/^\s*\.\.\.$/m)[0];
    if (/^\s*type: 'suite'$/m.test(detail)) continue;
    const accepted = detail.includes("witness was accepted");
    if (!accepted && !/^\s*code: 'ERR_ASSERTION'$/m.test(detail))
      throw new Error(`${file}: "${name}" failed outside an assertion\n${detail.slice(0, 600)}`);
    red.push({
      check: `${basename(file)} > ${name}`,
      why: accepted ? "bad witness accepted" : "assertion failed",
    });
  }
  return red;
}

function gateFailures(dir, file) {
  const r = spawnSync(
    process.execPath,
    [
      "--import",
      "tsx",
      "--test",
      "--test-concurrency=1",
      "--test-timeout=900000",
      "--test-reporter=tap",
      file,
    ],
    { cwd: dir, encoding: "utf8", maxBuffer: 256 * 1024 * 1024, timeout: FILE_TIMEOUT_MS },
  );
  const tap = r.stdout ?? "";
  const passed = Number(tap.match(/^# pass (\d+)$/m)?.[1] ?? 0);
  if (r.status === null || passed === 0)
    throw new Error(`${file}: no test passed (exit ${r.status}, signal ${r.signal})\n${tap.slice(-400)}`);
  const red = failedTests(tap, file);
  if (r.status !== 0 && red.length === 0) throw new Error(`${file}: exit ${r.status} without a failed test`);
  return red;
}

function judge(run, mutant) {
  const dir = join(run, mutant.id);
  try {
    stage(dir);
    const file = join(dir, "circuits/v3", mutant.file);
    const edit = mutated(readFileSync(file, "utf8"), mutant);
    if (edit.why) return { id: mutant.id, status: "NOT-APPLIED", red: [], detail: edit.why };
    writeFileSync(file, edit.text);
    const red = [];
    for (const gate of LIB.gate) {
      red.push(...gateFailures(dir, gate));
      if (verdict(mutant, red) === "KILLED" || (mutant.equivalent && red.length)) break;
    }
    const status = verdict(mutant, red);
    return { id: mutant.id, status, red, detail: status === "EQUIVALENT" ? mutant.reason : undefined };
  } catch (err) {
    return { id: mutant.id, status: "ERROR", red: [], detail: String(err?.message ?? err).slice(-600) };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

function refused(errors) {
  for (const error of errors) console.error(`REFUSED lib: ${error}`);
  return 1;
}

function main(args) {
  const listed = listErrors(LIB.mutants);
  if (listed.length) return refused(listed);
  const chosen = selection(LIB.mutants, args);
  if (!chosen.ok) return refused(chosen.errors);
  const scratch = `${SCRATCH}-lib`;
  mkdirSync(scratch, { recursive: true });
  const run = mkdtempSync(join(scratch, "run-"));
  try {
    return judged(run, chosen.picked);
  } finally {
    rmSync(run, { recursive: true, force: true });
  }
}

function judged(run, picked) {
  const base = judge(run, { id: "baseline", file: "lib/divrem.circom", edits: [] });
  console.log(`BASELINE lib ${base.status === "SURVIVED" ? "GREEN" : "RED"} (${LIB.gate.length} gate files)`);
  if (base.status !== "SURVIVED") {
    console.log(JSON.stringify(base, null, 2));
    return 2;
  }
  const results = [];
  for (const mutant of picked) {
    const r = judge(run, mutant);
    results.push({ ...r, expect: mutant.expect });
    const by = r.red.map((x) => `${x.check} [${x.why}]`).join("; ");
    const off = r.status === mutant.expect ? "" : ` :: EXPECTED ${mutant.expect}`;
    console.log(
      `${r.status} lib/${r.id} (${mutant.file})${by ? ` by ${by}` : ""}${r.detail ? ` :: ${r.detail}` : ""}${off}`,
    );
  }
  const count = (status) => results.filter((r) => r.status === status).length;
  const mismatched = results.filter((r) => r.status !== r.expect).map((r) => r.id);
  const summary = {
    list: "lib",
    run: results.length,
    killed: count("KILLED"),
    equivalent: count("EQUIVALENT"),
    survived: count("SURVIVED"),
    mismatched,
  };
  console.log(`SUMMARY ${JSON.stringify(summary)}`);
  if (summary.survived) return 3;
  return mismatched.length ? 4 : 0;
}

if (process.argv[1] === fileURLToPath(import.meta.url)) process.exit(main(process.argv.slice(2)));
