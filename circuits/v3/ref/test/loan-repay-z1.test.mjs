import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { before, test } from "node:test";

import { DOM, loadCrypto } from "../../../../scripts/v3/spikes/crypto.mjs";
import {
  FLAT_F,
  flatHasWitness,
  flatLane,
  loanRepayCase,
  loanRepayCases,
  termsCommit,
} from "../../loan_repay/ref.mjs";
import { feeFlat } from "../fee-flat.mjs";
import { terms2 } from "../terms2.mjs";
import { CIRCUITS } from "../z1-domains.mjs";

const F = 50n;
const FLAT = { bps: 1n, feeMin: F, feeMax: F };

let C;
before(async () => {
  C = await loadCrypto();
});

test("the terms commit is Terms2 of ref/terms2.mjs over the repay's opening", async () => {
  const c = loanRepayCase(C);
  const t = c.terms;
  const want = await terms2({
    owed: t.owed,
    maturityS: t.maturity_s,
    borrowerPk: t.borrowerPk,
    lenderPk: t.lenderPk,
    principal: t.principal,
    rateBps: t.rate,
    encX: t.encX,
    encY: t.encY,
    saltT: t.salt_t,
  });
  assert.equal(termsCommit(C, t), want.terms);
  assert.equal(c.move.terms_commit, want.terms);
});

test("the flat lane charges F for any base of at least 10 F and 0 at rate 0, with q and r at 0", () => {
  for (const base of [10n * F, 777n, 1n << 40n]) {
    const lane = flatLane(C, { base, ...FLAT, eph: 4n });
    assert.equal(lane.fee, F);
    assert.equal(lane.fee, feeFlat({ on: 1n, base, feeBps: 1n, feeMin: F, feeMax: F }).fee);
    assert.deepEqual([lane.inputs.q, lane.inputs.r], [0n, 0n]);
    assert.ok(flatHasWitness({ base, ...FLAT }));
  }
  const off = { bps: 0n, feeMin: 5n, feeMax: 9n };
  assert.equal(flatLane(C, { base: 1n, ...off, eph: 4n }).fee, 0n);
  assert.ok(flatHasWitness({ base: 1n, ...off }));
});

test("no witness under 10 F, for a rate config, or above 1000 bps", () => {
  assert.equal(flatHasWitness({ base: 10n * F - 1n, ...FLAT }), false);
  assert.equal(flatHasWitness({ base: 1_000n, bps: 37n, feeMin: 1n, feeMax: 50n }), false);
  assert.equal(flatHasWitness({ base: 1_000n, ...FLAT, bps: 1001n }), false);
  assert.ok(flatHasWitness({ base: 1_000n, ...FLAT, bps: 1000n }));
  const rate = flatLane(C, { base: 1_000n, bps: 1000n, feeMin: 5n, feeMax: 50n, eph: 4n });
  assert.equal(rate.fee, 5n, "the lane assigns live * fee_min, never FeeLane's clamp (50 here)");
});

test("the fee note and ciphertext carry the flat fee under the bundle's treasury keys", () => {
  const lane = flatLane(C, { base: 500n, ...FLAT, eph: 4n });
  assert.equal(lane.inputs.fee_pk, lane.feePk);
  assert.equal(lane.fee_note, C.H([F, lane.feePk, C.H([DOM.FBLIND, lane.Sx])]));
  const other = flatLane(C, { base: 500n, ...FLAT, feeMin: F - 1n, feeMax: F - 1n, eph: 4n });
  assert.notEqual(other.fee_note, lane.fee_note);
  assert.equal(C.add(other.fee_ct, 1n), lane.fee_ct);
});

test("the stored cases are flat, have a witness and conserve value", () => {
  const cases = loanRepayCases(C);
  assert.deepEqual(Object.keys(cases), [
    "repay_fee0",
    "repay_fee_flat",
    "repay_fee_flat_bps1000",
    "repay_relayer_fee7",
    "repay_exact_no_change",
  ]);
  for (const [name, c] of Object.entries(cases)) {
    const i = c.input;
    const fee = i.fee_bps === 0n ? 0n : i.fee_min;
    assert.ok(flatHasWitness({ base: i.base, bps: i.fee_bps, feeMin: i.fee_min, feeMax: i.fee_max }), name);
    assert.equal(i.inAmount[0] + i.inAmount[1], i.owed + fee + i.cAmt + i.relayer_fee, name);
    assert.ok(i.cAmt >= 0n, name);
    assert.deepEqual([i.q, i.r], [0n, 0n], name);
  }
  assert.equal(cases.repay_fee_flat.input.owed, 10n * FLAT_F);
});

test("loan_repay.circom wires Terms2 and FeeFlat on, with the base bound to owed", () => {
  const text = readFileSync(join(CIRCUITS, "loan_repay/loan_repay.circom"), "utf8");
  assert.match(text, /^ {4}component terms = Terms2\(\);$/m);
  assert.match(text, /^ {4}component lane = FeeFlat\(\);\n {4}lane\.on <== 1;$/m);
  assert.match(text, /^ {4}base === owed;$/m);
  assert.match(text, /^ {4}hc\.inputs\[1\] <== terms\.terms;$/m);
  assert.doesNotMatch(text, /FeeLane|fee_lane\.circom|Poseidon\(8\)/);
});
