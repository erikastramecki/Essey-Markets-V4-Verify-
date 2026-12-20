// Holds sdk-v4's witness arithmetic equal to the Lean reference model (formal/specs/loan_math_specs/lean/Proofs/
// LoanArith.lean) on every row of loan-arith.json. The SDK functions are taken from their source text, so the ones
// the SDK does not export (seizure, overLine, the fee line and the split inside actionModel) are checked as written.
// A function that is missing, or whose text no longer has the shape read here, fails the run.
// usage: [SDK_WITNESS_DIR=<packages/sdk-v4/src/witness>] node --test formal/vectors/loan-arith.test.mjs
//        without the directory on disk: SDK_GIT_REF=<ref> (default origin/main) reads the three files with git show
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, readFileSync } from "node:fs";
import { stripTypeScriptTypes } from "node:module";
import { dirname, join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

const here = dirname(fileURLToPath(import.meta.url));
const vectors = JSON.parse(readFileSync(join(here, "loan-arith.json"), "utf8"));
const witnessDir = process.env.SDK_WITNESS_DIR ?? join(here, "../../packages/sdk-v4/src/witness");
const gitRef = process.env.SDK_GIT_REF ?? "origin/main";

function source(name) {
  if (existsSync(join(witnessDir, name))) return readFileSync(join(witnessDir, name), "utf8");
  return execFileSync("git", ["-C", here, "show", `${gitRef}:packages/sdk-v4/src/witness/${name}`], {
    encoding: "utf8",
    maxBuffer: 1 << 26,
  });
}
const files = { build: source("build.ts"), loan: source("loan.ts"), model: source("model.ts") };
for (const [name, text] of Object.entries(files))
  console.log(`sdk ${name}.ts sha256 ${createHash("sha256").update(text).digest("hex").slice(0, 16)}`);

/** The text from `head` to the brace or semicolon that closes it; `head` must occur exactly once. */
function declaration(text, head) {
  assert.equal(text.split(head).length - 1, 1, `expected one "${head}"`);
  const start = text.indexOf(head);
  const arrow = text.indexOf("=>", start);
  const brace = text.indexOf("{", start);
  const semi = text.indexOf(";", start);
  if (
    head.startsWith("const ") &&
    (brace === -1 || semi < brace || (arrow !== -1 && arrow < brace && semi < brace))
  )
    return text.slice(start, semi + 1);
  let depth = 0;
  // The parameter list may hold a type literal: start counting at the body, the first "{" after the closing ")".
  let i = head.includes("function") ? bodyStart(text, start) : brace;
  for (; i < text.length; i++) {
    if (text[i] === "{") depth++;
    if (text[i] === "}" && --depth === 0) return text.slice(start, i + 1);
  }
  assert.fail(`unclosed "${head}"`);
}
function bodyStart(text, start) {
  let depth = 0;
  for (let i = text.indexOf("(", start); i < text.length; i++) {
    if (text[i] === "(") depth++;
    if (text[i] === ")" && --depth === 0) return text.indexOf("{", i);
  }
  assert.fail("unclosed parameter list");
}
/** The lines from the one starting with `first` through the one starting with `last`, each anchor exactly once. */
function lines(text, first, last) {
  const all = text.split("\n");
  const at = (anchor) => {
    const hits = all.flatMap((line, i) => (line.trim().startsWith(anchor) ? [i] : []));
    assert.equal(hits.length, 1, `expected one line starting "${anchor}"`);
    return hits[0];
  };
  return all.slice(at(first), at(last) + 1).join("\n");
}
const js = (ts) => stripTypeScriptTypes(ts.replaceAll("export ", ""));
const build = (body, names) => new Function(`${js(body)}\nreturn { ${names} };`)();

const sdk = {
  ...build(
    [declaration(files.model, "const TERM_DEN"), declaration(files.model, "export function owedOf(")].join(
      "\n",
    ),
    "owedOf",
  ),
  ...build(
    [
      declaration(files.build, "export function valueAt("),
      declaration(files.build, "export function interestRow("),
    ].join("\n"),
    "valueAt, interestRow",
  ),
  ...build(
    [declaration(files.loan, "function seizure("), declaration(files.loan, "const overLine")].join("\n"),
    "seizure, overLine",
  ),
  // `model.ts` actionModel: the fee line, and the block from `let seize` to `const out0Amt`.
  fee: new Function(
    "feeOn",
    "x",
    `${js(lines(files.model, "const fee = feeOn", "const fee = feeOn"))}\nreturn fee;`,
  ),
  split: new Function(
    "s",
    "x",
    "keeperBps",
    "avail",
    `${js(lines(files.model, "let seize = 0n;", "const out0Amt"))}\nreturn { seize, keeperFee, out0Amt };`,
  ),
};

const big = (row) =>
  Object.fromEntries(Object.entries(row).map(([k, v]) => [k, typeof v === "string" ? BigInt(v) : v]));

test("interest: owedOf and interestRow", () => {
  for (const row of vectors.interest.map(big)) {
    const got = sdk.owedOf(row.principal, row.rate_bps, row.term_ms);
    assert.equal(got.owed, row.owed, JSON.stringify(row, String));
    assert.equal(got.termS, row.q_term);
    assert.deepEqual(sdk.interestRow(row.principal, row.rate_bps, row.term_ms), {
      q_term: row.q_term,
      r_term: row.r_term,
      q_intr: row.q_intr,
      r_intr: row.r_intr,
    });
  }
});

test("valueAt: quotient and remainder", () => {
  for (const row of vectors.valueAt.map(big))
    assert.deepEqual(sdk.valueAt(row.amount, row.price, { c_dec: row.c_dec, l_dec: row.l_dec }, row.expo), {
      q_spot: row.q,
      r_spot: row.r,
    });
});

test("overLine", () => {
  for (const row of vectors.overLine.map(big))
    assert.equal(sdk.overLine(row.v, row.owed, row.liq_bps), row.over);
});

test("flat fee: the fee line of actionModel", () => {
  for (const row of vectors.flatFee.map(big))
    assert.equal(sdk.fee(row.on === 1n, { fee_bps: row.fee_bps, fee_min: row.fee_min }), row.fee);
});

test("seizure: target, seize quotient, keeper share and the three outputs, on both arms of CollFor", () => {
  for (const row of vectors.seizure.map(big)) {
    const loan = {
      cfg: { bonus_bps: row.bonus_bps, c_dec: row.c_dec, l_dec: row.l_dec },
      coll: { collAmt: row.collAmt },
    };
    const got = sdk.seizure(loan, row.owed, row.price, row.expo, row.keeper_bps);
    assert.deepEqual(
      got,
      {
        q_target: row.q_target,
        r_target: row.r_target,
        q_seize: row.q_seize,
        r_seize: row.r_seize,
        q_kf: row.q_kf,
        r_kf: row.r_kf,
      },
      JSON.stringify(row, String),
    );
    const s = { priced: true, keeping: false, is: () => false };
    const out = sdk.split(s, { q_seize: got.q_seize, collAmt: row.collAmt }, row.keeper_bps, row.collAmt);
    assert.equal(out.seize, row.seize);
    assert.equal(out.keeperFee, row.keeper);
    assert.equal(out.out0Amt, row.lender);
    assert.equal(row.collAmt - out.seize, row.borrower);
  }
  const down = vectors.seizure.filter((row) => !row.numeratorArm).length;
  assert.ok(down > 0, "the vectors hold no denominator-arm row");
  console.log(`seizure: ${vectors.seizure.length} rows equal, ${down} of them on the denominator arm`);
});

test("fault: the whole collateral, less the keeper share", () => {
  for (const row of vectors.fault.map(big)) {
    const s = { priced: false, keeping: false, is: (...names) => names.includes("fault") };
    const out = sdk.split(s, { q_seize: 0n, collAmt: row.collAmt }, row.keeper_bps, row.collAmt);
    assert.equal(out.seize, row.seize);
    assert.equal(out.keeperFee, row.q_kf);
    assert.equal(out.out0Amt, row.lender);
    assert.equal(row.collAmt - out.seize, row.borrower);
  }
});
