// The implication script is the demonstration behind every EXCLUDED row it names, and it keeps a deletion that is
// not implied out of EXCLUDED. Every written R3 tag must agree with what it prints.
//   node --test circuits/v4/test/r3-implied.test.mjs

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { cpSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { test } from "node:test";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import {
  ELSEWHERE,
  checkElsewhere,
  impliedProofs,
  renderTable,
} from "../../../formal/circuits/r3-deletions.mjs";

const REPO = join(dirname(fileURLToPath(import.meta.url)), "../../..");

function linesOf(kind) {
  const run = spawnSync("python3", ["formal/circuits/r3-implied.py"], { cwd: REPO, encoding: "utf8" });
  assert.equal(run.status, 0, run.stderr || run.stdout);
  return run.stdout
    .split("\n")
    .filter((l) => l.startsWith(`${kind} `))
    .map((l) => ({ id: l.split(" ")[1], reason: l.split(" ").slice(2).join(" ") }));
}

const PROVED_IDS = [
  "v3-lib-fee_lane-FeeLane-L56",
  "v3-lib-divrem-DivRem-L22",
  "v3-lib-fee_lane-FeeLane-L70",
  "v3-lib-fee_lane-FeeLane-L76",
  "v3-lib-fee_lane-FeeLane-L83",
  "v3-lib-fee_lane-FeeLane-L104",
  "v3-lib-fee_lane-FeeLane-L109",
  "v3-lib-fee_lane-FeeLane-L111",
  "v3-lib-ecdh_blind-EcdhBlind-L40",
  "v3-lib-ecdh_blind-EcdhBlind-L66",
  "v3-lib-escalarmul_safe-MontgomeryAddSafe-L26",
  "v3-lib-escalarmul_safe-MontgomeryAddSafe-L31",
  "v4-lib-cap-CapStep-L140",
  "v4-loan_action-loan_action-LoanAction-L282",
  "v3-lib-fee_flat-FeeFlat-L37",
  "v3-lib-fee_flat-FeeFlat-L38",
  "v3-lib-fee_flat-FeeFlat-L39",
  "v3-lib-fee_flat-FeeFlat-L50",
  "v3-lib-fee_flat-FeeFlat-L65",
  "v3-lib-fee_flat-FeeFlat-L67",
  "v3-lib-interest-Interest-L37",
  "v3-lib-interest-Interest-L47",
  "v3-lib-interest-Interest-L55",
  "v3-lib-interest-Interest-L57",
  "v3-lib-interest-Interest-L59",
  "v3-lib-interest-Interest-L76",
  "v3-lib-interest-Interest-L78",
  "v3-lib-interest-Interest-L80",
  "v3-lib-value-ValueAt-L61",
  "v3-lib-value-ValueAt-L80",
  "v3-lib-value-ValueAt-L77",
  "v3-lib-value-ValueAt-L86",
  "v3-lib-value-CollFor-L152",
  "v3-lib-value-CollFor-L171",
  "v3-lib-value-CollFor-L168",
  "v3-lib-value-CollFor-L177",
  "v3-lib-value-CollFor-L185",
  "v3-lib-value-CollFor-L187",
  "v3-lib-value-OverLine-L237",
  "v3-lib-value-OverLine-L246",
  "v3-lib-value-OverLine-L248",
  "v4-lib-health_parts-Bps10k-L30",
  "v4-lib-health_parts-DeadlineEarly-L64",
  "v4-lib-health_parts-DeadlineEarly-L66",
  "v4-lib-health_parts-RateSumLe-L87",
  "v3-lib-interest-Interest-L31",
  "v3-lib-interest-Interest-L44",
  "v3-lib-interest-Interest-L61",
  "v3-lib-fee_flat-FeeFlat-L41",
  "v3-lib-fee_flat-FeeFlat-L47",
  "v4-lib-health_parts-RateSumLe-L82",
  "v3-lib-value-Pow10-L26",
  "v3-lib-value-ValueAt-L54",
  "v3-lib-value-CollFor-L145",
  "v3-lib-value-ValueAt-L56",
  "v3-lib-value-CollFor-L147",
  "v3-lib-value-ValueAt-L58",
  "v3-lib-value-CollFor-L149",
  "v3-lib-value-ValueAt-L66",
  "v3-lib-value-CollFor-L157",
  "v3-lib-value-ValueAt-L70",
  "v3-lib-value-CollFor-L161",
  "v3-lib-value-ValueAt-L74",
  "v3-lib-value-CollFor-L165",
  "v3-lib-value-ValueAt-L85",
  "v3-lib-value-CollFor-L176",
  "v3-lib-value-ValueAt-L98",
  "v4-lib-lock_v4-CollLockNote-L59",
  "v3-lib-value-Min184-L266",
  "v3-lib-value-ValueAt-L100",
  "v3-lib-value-ValueAt-L105",
  "v3-lib-value-OverLine-L230",
  "v3-lib-value-ValueAt-L112",
  "v3-lib-value-ValueAt-L117",
  "v3-lib-value-CollFor-L197",
  "v3-lib-value-CollFor-L200",
  "v3-lib-value-Min184-L264",
  "v3-lib-value-CollFor-L210",
  "v3-lib-value-OverLine-L242",
  "v3-lib-value-OverLine-L234",
  "v4-lib-health_parts-DeadlineEarly-L59",
  "v4-lib-health_parts-RateSumLe-L84",
  "v4-lib-health_parts-RateSumLe-L89",
];

test("every named deletion is implied by constraints the script checks, and the proved set is exactly this list", () => {
  assert.deepEqual(
    linesOf("PROVED").map((l) => l.id),
    PROVED_IDS,
  );
});

test("a deletion that is not implied is printed DETECTED, never PROVED", () => {
  assert.ok(linesOf("PROVED").every((l) => !l.reason.includes("not implied")));
  assert.deepEqual(
    linesOf("DETECTED").map((l) => l.id),
    ["v3-lib-escalarmul_safe-MontgomeryAddSafe-L30"],
  );
});

const LOGS = join(REPO, "formal/logs/step5/r3-deletions");
const L30 = "v3-lib-escalarmul_safe-MontgomeryAddSafe-L30";

test("the written R3 tags agree with what the script prints", () => {
  checkElsewhere(LOGS);
});

test("a hand-written tag on a DETECTED row is refused", () => {
  for (const kind of ["EXCLUDED", "EQUIVALENT", "MISSED"])
    assert.throws(
      () => checkElsewhere(LOGS, { ...ELSEWHERE, [L30]: { kind, reason: "planted" } }),
      new RegExp(L30),
      kind,
    );
});

test("a CB-2 lib row is checked against the script too", () => {
  const proofs = impliedProofs();
  const killedLib = new Map(proofs).set("v3-lib-divrem-DivRem-L23", { kind: "PROVED", reason: "planted" });
  assert.throws(() => checkElsewhere(LOGS, ELSEWHERE, killedLib), /DivRem-L23: written CB-2 lib D2 KILLED/);
  const equivalentLib = new Map(proofs).set("v3-lib-divrem-DivRem-L22", {
    kind: "DETECTED",
    reason: "planted",
  });
  assert.throws(
    () => checkElsewhere(LOGS, ELSEWHERE, equivalentLib),
    /DivRem-L22: written CB-2 lib D1 EQUIVALENT/,
  );
});

test("a DETECTED line for an id with no ELSEWHERE row is refused", () => {
  const id = "v4-loan_action-loan_action-LoanAction-L418";
  assert.equal(ELSEWHERE[id], undefined);
  const planted = new Map(impliedProofs()).set(id, { kind: "DETECTED", reason: "planted" });
  assert.throws(() => checkElsewhere(LOGS, ELSEWHERE, planted), /L418: r3-implied.py prints DETECTED/);
});

test("a PROVED id with no ELSEWHERE row is EXCLUDED on the script's own reason", () => {
  const id = "v4-lib-cap-CapStep-L140";
  assert.equal(ELSEWHERE[id], undefined);
  const row = renderTable(LOGS)
    .split("\n")
    .find((l) => l.startsWith(`| \`${id}\` |`))
    .split(" | ");
  assert.equal(row[3], "EXCLUDED");
  assert.match(row[4], /\(formal\/circuits\/r3-implied\.py\) \|$/);
});

test("a log that kills a PROVED or DETECTED deletion is refused", () => {
  for (const id of ["v4-lib-cap-CapStep-L140", L30]) {
    const dir = mkdtempSync(join(tmpdir(), "r3-logs-"));
    try {
      cpSync(LOGS, dir, { recursive: true });
      writeFileSync(join(dir, "planted.out"), `KILLED js4c/${id} Δ0 :: planted [bad witness accepted]\n`);
      assert.throws(
        () => checkElsewhere(dir),
        new RegExp(`${id}: r3-implied.py prints \\w+, but js4c KILLED it`),
      );
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }
});

const readRepo = (rel) => readFileSync(join(REPO, rel), "utf8");
const COUNT = /(KILLED|EXCLUDED|DETECTED \(Det check\)|MISSED|NOT RUN) (\d+)/g;
const countsIn = (text) => Object.fromEntries([...text.matchAll(COUNT)].map((m) => [m[1], +m[2]]));

test("the committed R3-DELETIONS.md is exactly what the table regenerates from the logs", () => {
  assert.equal(readRepo("formal/circuits/R3-DELETIONS.md"), renderTable(LOGS));
});

test("the counts quoted in R3-MAP.md and GLUE-2.md are the table's count line", () => {
  const [, total, line] = readRepo("formal/circuits/R3-DELETIONS.md")
    .split("\n")[2]
    .match(/^(\d+) mutants: (.*)\.$/);
  const table = countsIn(line);
  assert.equal(
    Object.values(table).reduce((a, b) => a + b, 0),
    +total,
  );
  const map = readRepo("formal/circuits/R3-MAP.md").match(/\(currently (.+?)\)\. An EXCLUDED row/);
  assert.deepEqual(countsIn(map[1]), table);
  const notes = readRepo("notes/v4-p4/GLUE-2.md").match(/\*\*(KILLED[^*]+)\*\* of (\d+)/);
  assert.deepEqual(countsIn(notes[1]), table);
  assert.equal(+notes[2], +total);
});
