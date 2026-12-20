import assert from "node:assert/strict";
import { join } from "node:path";
import { before, describe, test } from "node:test";
import { R, loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { MAIN } from "../loan_settle/harness.mjs";
import { FLAT, OUTPUTS, loanSettleCase } from "../loan_settle/ref.mjs";
import { BUILD, compile, expectWitnessFail, signal, witness } from "./kit.mjs";

const SECOND_MS = 1_000n;
const YEAR_DEN = 315_360_000_000n;

const mod = (x) => ((x % R) + R) % R;

// The interest hints follow the moved term, so the division at interest.circom:64
// is the only constraint the witness breaks.
function reterm(honest, by) {
  const q_term = honest.q_term + by;
  const ceiled = honest.principal * honest.max_rate_bps * q_term + YEAR_DEN - 1n;
  return {
    ...honest,
    q_term,
    r_term: mod(honest.r_term - by * SECOND_MS),
    q_intr: ceiled / YEAR_DEN,
    r_intr: ceiled % YEAR_DEN,
  };
}

const reinterest = (honest, by) => ({
  ...honest,
  q_intr: honest.q_intr + by,
  r_intr: mod(honest.r_intr - by * YEAR_DEN),
});

// Interest ranges r_term and r_intr a second time (interest.circom:59-60, :80-81), so a
// wrapped remainder there is refused with or without DivRem's own range: no raised case.
// The flat fee has no division (fee_flat.circom).
const DIVISIONS = [
  { name: "term DivRem(64), interest.circom:64", move: reterm, hint: "r_term", den: SECOND_MS },
  { name: "interest DivRem(96), interest.circom:83", move: reinterest, hint: "r_intr", den: YEAR_DEN },
];

describe("LoanSettle holds its own division remainders", { timeout: 900_000 }, () => {
  let built;
  let honest;

  before(async () => {
    built = compile(MAIN, join(BUILD, "hdiv-loan-settle"));
    honest = loanSettleCase(await loadCrypto(), FLAT);
  });

  test("the honest witness with the fee on is accepted", async () => {
    assert.ok(honest.parts.fee > 0n && honest.input.q_term > 0n && honest.input.q_intr > 0n);
    const w = await witness(built, honest.input);
    for (const name of OUTPUTS) assert.equal(signal(built, w, name), honest.row[name], name);
  });

  for (const div of DIVISIONS) {
    test(`${div.name}: refuses a lowered quotient with a remainder of den or more`, async () => {
      const bad = div.move(honest.input, -1n);
      assert.ok(bad[div.hint] >= div.den && bad[div.hint] < 2n ** 64n);
      await expectWitnessFail(built, bad);
    });
  }
});
