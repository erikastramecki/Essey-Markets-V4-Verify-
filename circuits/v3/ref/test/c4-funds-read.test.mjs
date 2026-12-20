import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";

import { loadCrypto, nullifierOf } from "../../../../scripts/v3/spikes/crypto.mjs";
import { FUNDS_READ } from "../../funds_read/mutants.mjs";
import {
  CASES,
  FEE_FIELDS,
  KIND,
  PUBLIC_ORDER,
  fundsReadCase,
  fundsReadCases,
  fundsReadRefusals,
} from "../../funds_read/ref.mjs";
import { fixtureDoc } from "../../joinsplit/harness.mjs";
import { listErrors, mutated } from "../../joinsplit/mutants.run.mjs";
import { fundsBind, fundsRead, sealListingBind } from "../funds-bind.mjs";
import { CIRCUITS } from "../z1-domains.mjs";

const C = await loadCrypto();
const read = (file) => readFileSync(join(CIRCUITS, file), "utf8");
const SOURCE = read("funds_read/funds_read.circom");
const F = 100_000n;
const opening = (o) => ({
  feeBps: o.fee_bps,
  feeMin: o.fee_min,
  feeMax: o.fee_max,
  feePk: o.fee_pk,
  tX: o.tX,
  tY: o.tY,
  feeSalt: o.fee_salt,
  cfgVersion: o.cfg_version,
});
const stepA = (input) =>
  fundsRead({
    amount: input.amount,
    sk: input.sk,
    blinding: input.blinding,
    pathElements: input.pathElements,
    index: input.pathIndices,
    opening: opening(input),
    bindLo: input.bindLo,
    bindHi: input.bindHi,
  });

test("each fixture's publics are the step A relation's (ref/funds-bind.mjs fundsRead), in freeze order", async () => {
  assert.deepEqual(PUBLIC_ORDER, ["root", "fee_commit", "bindLo", "bindHi"]);
  for (const [name, c] of Object.entries(fundsReadCases(C))) {
    const a = await stepA(c.input);
    assert.equal(a.ok, true, name);
    assert.deepEqual(a.publics, c.publics, name);
  }
});

// The vector Z1-FUNDS-READ-POLICY-TESTS.md hands lane P for its Move build test.
test("funds bind vector: seal_listing(0xa1..a1, 0xb0b), nonce 7", () => {
  const sealBind = sealListingBind(`0x${"a1".repeat(32)}`, `0x${"b0b".padStart(64, "0")}`);
  assert.equal(
    Buffer.from(sealBind).toString("hex"),
    "26f53eca63af32fcd4c4a0310ba4e559a064ec95e4b1e164b54046a3fdf8f41e",
  );
  assert.deepEqual(fundsBind(sealBind, 7n), {
    bindLo: 309132937467283599498013464971034762823n,
    bindHi: 116761405091337678761949364595234079449n,
  });
});

test("the committed fixtures are what gen-fixtures.mjs prints", () => {
  const committed = JSON.parse(read("funds_read/fixtures.json"));
  assert.deepEqual(committed, fixtureDoc("funds_read", KIND, PUBLIC_ORDER, fundsReadCases(C)));
});

test("exactly 10 F proves and 10 F - 1 does not; a rate-0 opening floors at 1, never at 0", async () => {
  const exact = fundsReadCase(C, { amount: 10n * F, fee: { F } });
  assert.deepEqual(fundsReadRefusals(C, exact.input), []);
  const under = fundsReadCase(C, { amount: 10n * F - 1n, fee: { F } });
  assert.deepEqual(fundsReadRefusals(C, under.input), ["the note is under the floor"]);
  assert.equal((await stepA(under.input)).ok, false);
  const free = { bps: 0n, feeMin: 0n, feeMax: 0n };
  assert.deepEqual(fundsReadRefusals(C, fundsReadCase(C, { amount: 1n, fee: free }).input), []);
  const zero = fundsReadCase(C, { amount: 0n, fee: free });
  assert.deepEqual(fundsReadRefusals(C, zero.input), ["a zero note proves nothing"]);
});

test("held, not unspent: the publics carry no nullifier, and one note serves two reads under two binds", () => {
  const a = fundsReadCase(C, { nonce: 1n });
  const b = fundsReadCase(C, { nonce: 2n });
  assert.deepEqual(a.publics.slice(0, 2), b.publics.slice(0, 2));
  assert.notDeepEqual(a.publics.slice(2), b.publics.slice(2));
  const n = nullifierOf(C, a.note, a.input.sk, a.input.pathIndices);
  assert.ok(!a.publics.includes(n));
});

test("every refused check breaks exactly one rule, and every accepted one breaks none", () => {
  for (const check of FUNDS_READ.checks(C).filter((c) => c.input)) {
    const broken = fundsReadRefusals(C, check.input);
    assert.equal(broken.length, check.expect === "refused" ? 1 : 0, `${check.name}: ${broken}`);
  }
});

test("the circuit declares the publics in freeze order, no outputs, and commits FEE_FIELDS in order", () => {
  const inputs = [...SOURCE.matchAll(/^ {4}signal input (\w+)/gm)].map((m) => m[1]);
  assert.deepEqual(inputs.slice(0, 4), PUBLIC_ORDER);
  assert.ok(!/signal output/.test(SOURCE));
  assert.match(SOURCE, /component main \{public \[root, fee_commit, bindLo, bindHi\]\} = FundsRead\(20\);/);
  const terms = [...SOURCE.matchAll(/commit\.inputs\[(\d)\] <== (\w+(?:\(\))?);/g)].map((m) => m[2]);
  assert.deepEqual(terms, ["DOM_FEE()", ...FEE_FIELDS]);
  const lane = [...read("lib/fee_lane.circom").matchAll(/commit\.inputs\[(\d)\] <== (\w+(?:\(\))?);/g)];
  assert.deepEqual(
    lane.map((m) => m[2]),
    terms,
  );
  assert.ok(!/enabled/.test(SOURCE), "no zero-amount skip");
  assert.match(SOURCE, /atFloor\.in\[0\] <== 10 \* fee_min;/);
});

test("the mutant list applies to the staged sources and anchors every constraint line", () => {
  assert.deepEqual(listErrors(FUNDS_READ.mutants), []);
  for (const m of FUNDS_READ.mutants) assert.deepEqual(Object.keys(mutated(read(m.file), m)), ["text"], m.id);
  const anchors = FUNDS_READ.mutants.filter((m) => m.file === FUNDS_READ.main).map((m) => m.edits[0][0]);
  const lines = SOURCE.split("\n")
    .map((l) => l.replace(/\/\/.*$/, "").trim())
    .filter((l) => /<==|===/.test(l));
  for (const line of lines)
    assert.ok(
      anchors.some((find) => find.includes(line) || line.includes(find.trim())),
      `no mutant for: ${line}`,
    );
  const names = new Set(FUNDS_READ.checks(C).map((c) => c.name));
  for (const m of FUNDS_READ.mutants) for (const by of m.by ?? []) assert.ok(names.has(by), `${m.id}: ${by}`);
});
