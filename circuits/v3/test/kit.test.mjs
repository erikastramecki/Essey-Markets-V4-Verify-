import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { before, describe, test } from "node:test";
import { BUILD, CIR, compile, signal, witness } from "./kit.mjs";

const VECTORS = JSON.parse(readFileSync(join(CIR, "lib/test/fee_lane.vectors.json"), "utf8"));

function symRow(built, name) {
  const line = readFileSync(built.sym, "utf8")
    .split("\n")
    .find((row) => row.endsWith(`,${name}`));
  const [label, slot] = line.split(",").map(Number);
  return { label, slot };
}

describe("kit signal() reads the witness slot, not the sym label", { timeout: 900_000 }, () => {
  let built;
  let row;
  let w;

  before(async () => {
    built = compile(join(CIR, "lib/test/fee_check.circom"), join(BUILD, "kit-signal"));
    row = VECTORS.positive.find((vector) => vector.id === "fee_v1");
    w = await witness(built, {
      ...row.input,
      expectedFee: row.expect.fee,
      expectedNote: row.expect.fee_note,
      expectedEx: row.expect.ephX,
      expectedEy: row.expect.ephY,
      expectedCt: row.expect.fee_ct,
    });
  });

  test("an internal signal whose label and witness slot differ returns its own value", () => {
    const base = BigInt(row.input.base);
    const feeMax = BigInt(row.input.fee_max);
    const { label, slot } = symRow(built, "main.lane.prod");
    assert.notEqual(label, slot);
    assert.equal(signal(built, w, "lane.prod"), base * BigInt(row.input.fee_bps));
    assert.equal(signal(built, w, "lane.cap"), feeMax < base ? feeMax : base);
  });

  test("a signal circom simplified away is refused by name", () => {
    assert.equal(symRow(built, "main.lane.fee").slot, -1);
    assert.throws(() => signal(built, w, "lane.fee"), /lane\.fee has no witness slot/);
  });
});
