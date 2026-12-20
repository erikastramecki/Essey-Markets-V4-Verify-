import { spawnSync } from "node:child_process";
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { MUTANTS, SOURCE, applyMutant, cleanSource } from "./mutants.mjs";

const CIR = join(dirname(fileURLToPath(import.meta.url)), "..");
const RESULTS = join(CIR, "health/mutant-results.json");
const LOGS = join(CIR, "health/mutant-logs");
const WORST_MUTANT_S = 150;
const BINDING = "every input is bound";

// The Groth16 test proves the clean circuit's statement; it adds minutes and kills nothing a witness test misses.
const STAGES = [
  { name: "b11", file: "test/b11-health.test.mjs", flags: ["--test-skip-pattern=Groth16"] },
  { name: "tb10", file: "test/tb10-health.test.mjs", flags: [] },
  { name: "b10", file: "test/b10-health.test.mjs", flags: [`--test-skip-pattern=${BINDING}`] },
  { name: "b10-binding", file: "test/b10-health.test.mjs", flags: [`--test-name-pattern=${BINDING}`] },
];

const HOW = [
  ["bad witness accepted", /witness was accepted/],
  [
    "output differs from the reference",
    /strictly (deep-)?equal|strictly unequal|deepStrictEqual|notStrictEqual/i,
  ],
  ["honest witness refused", /assert failed|Error in template/i],
];

function runStage(stage, id) {
  const args = [
    "--test",
    "--test-concurrency=1",
    "--test-timeout=900000",
    "--test-reporter=tap",
    ...stage.flags,
  ];
  const r = spawnSync("node", [...args, stage.file], { cwd: CIR, encoding: "utf8", timeout: 400_000 });
  const out = `${r.stdout ?? ""}\n${r.stderr ?? ""}`;
  writeFileSync(join(LOGS, `${id}.${stage.name}.log`), out);
  return { status: r.status, out };
}

function failures(out) {
  const found = [];
  const blocks = out.split(/\n(?= {4}(?:not )?ok \d+ - )/);
  for (const block of blocks) {
    const name = block.match(/^ {4}not ok \d+ - (.*)/)?.[1];
    if (!name) continue;
    const rank = HOW.findIndex(([, pattern]) => pattern.test(block));
    found.push({ test: name, rank: rank < 0 ? HOW.length : rank, how: HOW[rank]?.[0] ?? "other failure" });
  }
  return found.sort((a, b) => a.rank - b.rank);
}

function verdict(mutant, line) {
  const base = { id: mutant.id, line, drops: mutant.drops };
  for (const stage of STAGES) {
    if (!existsSync(join(CIR, stage.file))) continue;
    const { status, out } = runStage(stage, mutant.id);
    if (status === 0) continue;
    if (/error\[[A-Z]\d+\]/.test(out))
      return { ...base, status: "INVALID", stage: stage.name, how: "does not compile" };
    const failed = failures(out);
    if (failed.length === 0)
      return { ...base, status: "INVALID", stage: stage.name, how: `exit ${status}, no failing test` };
    const [best] = failed;
    return {
      ...base,
      status: "KILLED",
      stage: stage.name,
      test: best.test,
      how: best.how,
      failing: failed.length,
    };
  }
  return { ...base, status: "SURVIVED" };
}

function option(name) {
  const at = process.argv.indexOf(name);
  return at < 0 ? null : process.argv[at + 1];
}

const clean = cleanSource();
mkdirSync(LOGS, { recursive: true });
const done = existsSync(RESULTS) ? JSON.parse(readFileSync(RESULTS, "utf8")) : {};
const only = option("--only")?.split(",");
const deadline = Number(option("--until") ?? Infinity);
const secondsLeft = () => deadline - Date.now() / 1000;

if (process.argv.includes("--baseline")) {
  for (const stage of STAGES) {
    const present = existsSync(join(CIR, stage.file));
    const status = present ? runStage(stage, "baseline").status : "missing";
    console.log(`baseline ${stage.name}: ${status}`);
    if (status !== 0) process.exit(1);
  }
  process.exit(0);
}

try {
  for (const mutant of MUTANTS) {
    if (only ? !only.includes(mutant.id) : done[mutant.id]) continue;
    if (secondsLeft() < WORST_MUTANT_S) break;
    const { line, text } = applyMutant(clean, mutant);
    writeFileSync(SOURCE, text);
    const started = Date.now();
    done[mutant.id] = { ...verdict(mutant, line), seconds: Math.round((Date.now() - started) / 1000) };
    writeFileSync(RESULTS, `${JSON.stringify(done, null, 2)}\n`);
    console.log(JSON.stringify(done[mutant.id]));
  }
} finally {
  writeFileSync(SOURCE, clean);
}
const left = MUTANTS.filter((m) => !done[m.id]).length;
console.log(`${MUTANTS.length - left} of ${MUTANTS.length} mutants have a verdict, ${left} left`);
