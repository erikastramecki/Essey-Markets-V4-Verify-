import { join } from "node:path";
import { before, describe, test } from "node:test";
import assert from "node:assert/strict";
import {
  FEE_OFF,
  TREASURY_SK,
  feeScan,
  sentinelConfig,
  shapeOf,
} from "../../../scripts/v3/acceptance/fee/scan.mjs";
import { feeBundle, loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { collLockCase, collLockOut } from "../coll_lock/ref.mjs";
import { PUBLICS, padLeaf, reclaimInput, reclaimRow } from "../reclaim/reclaim-ref.mjs";
import { BUILD, CIR, compile, expectWitnessFail, witness } from "./kit.mjs";

const AMOUNT = 3_000_000_000_000_000n;
const CONFIGS = [FEE_OFF, sentinelConfig(AMOUNT)];
const LOCK = { in0: 2_000_000_000_000_000n, in1: 1_500_000_000_000_000n, amt: AMOUNT };
const CHANGE = 500_000_000_000_000n;

const lane = (fee) => [
  ["fee_note", "u256", fee.fee_note],
  ["eph_x", "u256", fee.ephX],
  ["eph_y", "u256", fee.ephY],
  ["fee_ct", "u256", fee.fee_ct],
  ["fee_commit", "u256", fee.fee_commit],
];

describe("D15 fee lines: zero-base flows (reclaim, collateral lock)", { timeout: 900_000 }, () => {
  let C;
  let feePk;
  const built = {};

  async function reclaim(k) {
    const input = reclaimInput(C, { ...CONFIGS[k], amount: AMOUNT });
    const w = await witness(built.reclaim, input);
    const pub = w.slice(1, 6).map(BigInt);
    const fee = feeBundle(C, { base: 0n, ...CONFIGS[k] });
    const names = ["root", "n", "n_dummy", "h_ctx", "h_out"];
    return { input, pub, fee, rows: [...names.map((n, i) => [n, "u256", pub[i]]), ...lane(fee)], notes: 4 };
  }

  async function collLock(k) {
    const c = collLockCase(C, { ...LOCK, cAmt: CHANGE, ...CONFIGS[k] });
    const w = await witness(built.collLock, c.input);
    const pub = w.slice(1, 7).map(BigInt);
    const names = ["lock", "h_out", "h_ctx", "root", "n0", "n1"];
    const leaves = ["change", "pad0", "pad1"].map((n) => [n, "u256", c.leaves[n]]);
    const rows = [...names.map((n, i) => [n, "u256", pub[i]]), ...leaves, ...lane(c.fee)];
    return { c, input: c.input, pub, fee: c.fee, rows, notes: 4 };
  }

  before(async () => {
    C = await loadCrypto();
    feePk = C.H([3n]);
    built.reclaim = compile(join(CIR, "reclaim/reclaim.circom"), join(BUILD, "d15-reclaim"));
    built.collLock = compile(join(CIR, "coll_lock/coll_lock.circom"), join(BUILD, "d15-coll-lock"));
  });

  test("FEE-SHAPE-02 reclaim: the refund is whole and the fee note scans to +0 in both configs", async () => {
    for (const k of [0, 1]) {
      const { input, pub, fee } = await reclaim(k);
      const row = reclaimRow(C, input);
      assert.deepEqual(
        pub,
        PUBLICS.map((p) => row[p]),
      );
      const refund = C.H([AMOUNT, input.outPk, input.outB]);
      const pads = [padLeaf(C, input.padPk0, input.padBlind0), padLeaf(C, input.padPk1, input.padBlind1)];
      assert.equal(pub[4], C.H([refund, fee.fee_note, ...pads, fee.ephX, fee.ephY, fee.fee_ct]));
      assert.equal(input.fee_bps, k === 0 ? 0n : 37n);
      assert.deepEqual(feeScan(C, TREASURY_SK, feePk, fee), { ok: true, fee: 0n });
      await expectWitnessFail(built.reclaim, { ...input, outAmt: AMOUNT - 1n });
    }
  });

  test("FEE-SHAPE-02 collateral lock: lock + change = inputs and the fee note scans to +0", async () => {
    for (const k of [0, 1]) {
      const { c, input, pub, fee } = await collLock(k);
      assert.deepEqual(pub, c.publics);
      assert.equal(pub[0], C.H([AMOUNT, input.lockPk, input.b]));
      assert.equal(c.leaves.change, C.H([CHANGE, input.cPk, input.cBlind]));
      assert.equal(pub[1], collLockOut(C, c.leaves));
      assert.equal(LOCK.in0 + LOCK.in1, AMOUNT + CHANGE);
      assert.equal(input.fee_bps, k === 0 ? 0n : 37n);
      const scanned = feeScan(C, TREASURY_SK, feePk, { ...fee, fee_note: c.leaves.fee_note });
      assert.deepEqual(scanned, { ok: true, fee: 0n });
      await expectWitnessFail(built.collLock, { ...input, cAmt: CHANGE - 1n });
    }
  });

  test("FEE-SHAPE-02: both flows have one public shape at fee 0 and at fee > 0", async () => {
    for (const [name, flow] of [
      ["reclaim", reclaim],
      ["collateral lock", collLock],
    ]) {
      const [off, on] = [await flow(0), await flow(1)];
      const shapes = [off, on].map((r) => shapeOf(r.rows, r.notes));
      assert.deepEqual(shapes[0], shapes[1], name);
      for (const r of [off, on]) {
        const row = Object.fromEntries(r.rows.map(([n, , value]) => [n, value]));
        assert.notEqual(row.fee_note, 0n);
        assert.notEqual(row.fee_ct, 0n);
        assert.notDeepEqual([row.eph_x, row.eph_y], [0n, 1n]);
      }
      assert.notEqual(off.fee.fee_commit, on.fee.fee_commit);
      console.log(`FEE-SHAPE-02 ${name} fee0 == fee1: ${shapes[0].join(" ")}`);
    }
  });
});
