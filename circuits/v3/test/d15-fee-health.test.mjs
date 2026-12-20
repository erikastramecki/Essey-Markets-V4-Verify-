import { join } from "node:path";
import { before, describe, test } from "node:test";
import assert from "node:assert/strict";
import {
  FEE_OFF,
  TREASURY_SK,
  feeScan,
  feeSentinels,
  observerHits,
  publicBlobs,
  sentinelConfig,
  shapeOf,
} from "../../../scripts/v3/acceptance/fee/scan.mjs";
import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { BASE, GRACE_S, HEALTH_VERSION, MODE, healthCase } from "../health/ref.mjs";
import { BUILD, CIR, compile, expectWitnessFail, witness } from "./kit.mjs";

// The B10 loan times 10^8, so the seize and its 37 bps fee are above 2^40 (strong sentinels).
const LOAN = {
  collAmt: 10_000_000_000_000_000n,
  principal: 3_000_000_000_000_000_000n,
  owed: 3_100_000_000_000_000_000n,
};
const CRASH = 3_500_000_000_000n;

// seize = floor(owed * 1.05 * 10^10 / p_spot), keeper = 1% of it; `fee` is what a 37 bps lane on the seize would
// charge, kept as an observer sentinel only.
const SEIZING = {
  liquidation: {
    mode: MODE.LIQUIDATE,
    over: { p_spot: CRASH, p_ema: CRASH },
    seize: 9_300_000_000_000_000n,
    keeper: 93_000_000_000_000n,
    fee: 34_410_000_000_000n,
  },
  default: {
    mode: MODE.DEFAULT,
    over: { time_s: BASE.maturity_s + GRACE_S },
    seize: 5_425_000_000_000_000n,
    keeper: 54_250_000_000_000n,
    fee: 20_072_500_000_000n,
  },
};
const ZERO_BASE = {
  open: { mode: MODE.OPEN, over: {} },
  heartbeat: { mode: MODE.HEARTBEAT, over: {} },
  "top-up": { mode: MODE.TOPUP, over: { addAmt: 2_000_000_000_000_000n } },
};
const ON = sentinelConfig(SEIZING.liquidation.seize);

function rowsOf(c, pub) {
  return [
    ["h_s", "u256", pub[0]],
    ["h_a", "u256", pub[1]],
    ["h_d", "u256", pub[2]],
    ...c.outNotes.map((note, i) => [`out${i}`, "u256", note]),
    ["fee_note", "u256", c.lane.fee_note],
    ["eph_x", "u256", c.lane.ephX],
    ["eph_y", "u256", c.lane.ephY],
    ["fee_ct", "u256", c.lane.fee_ct],
    ["fee_commit", "u256", c.lane.fee_commit],
    ["p_spot", "u64", c.input.p_spot],
    ["p_ema", "u64", c.input.p_ema],
  ];
}

describe("D15 fee lines: liquidation, default and the Health zero-base modes", { timeout: 900_000 }, () => {
  let C;
  let feePk;
  let built;
  const ran = new Map();

  async function run(name, k) {
    const key = `${name}-${k}`;
    if (!ran.has(key)) {
      const { mode, over } = SEIZING[name] ?? ZERO_BASE[name];
      const fee = k === 0 ? FEE_OFF : ON;
      const c = healthCase(C, mode, {
        ...LOAN,
        ...over,
        feeBps: fee.bps,
        feeMin: fee.feeMin,
        feeMax: fee.feeMax,
      });
      const w = await witness(built, c.input);
      const pub = [w[1], w[2], w[3]].map(BigInt);
      ran.set(key, { c, pub, rows: rowsOf(c, pub) });
    }
    return ran.get(key);
  }

  // hA and hD are the circuit's outputs, so the fee note and the delivery scanned are the proven ones.
  function scanOf({ c, pub }) {
    const { lane, input, outNotes, delivery } = c;
    assert.equal(
      pub[1],
      C.H([input.p_spot, input.p_ema, input.expo, ...outNotes, lane.fee_note, HEALTH_VERSION]),
    );
    assert.equal(
      pub[2],
      C.H([lane.ephX, lane.ephY, lane.fee_ct, delivery.lEx, delivery.lEy, delivery.lCt, ...c.dummies]),
    );
    return feeScan(C, TREASURY_SK, feePk, lane);
  }

  before(async () => {
    C = await loadCrypto();
    feePk = C.H([3n]);
    built = compile(join(CIR, "health/health.circom"), join(BUILD, "d15-health"));
  });

  for (const [name, flow] of Object.entries(SEIZING)) {
    for (const k of [0, 1]) {
      // Z1 D7: a seizure pays fee 0 under the 37 bps config too (health.circom, lane.base <== 0).
      const paid = 0n;
      test(`FEE-${name}-${k}: the fee scan recovers 0 and collAmt = lender + borrower + keeper`, async () => {
        const r = await run(name, k);
        assert.deepEqual([r.pub[0], r.pub[1], r.pub[2]], [r.c.hS, r.c.hA, r.c.hD]);
        assert.deepEqual(scanOf(r), { ok: true, fee: paid });

        const [lender, borrower, keeper] = r.c.outs;
        assert.equal(r.c.seize, flow.seize);
        assert.equal(lender.amount, flow.seize - paid - flow.keeper);
        assert.equal(borrower.amount, LOAN.collAmt - flow.seize);
        assert.equal(keeper.amount, flow.keeper);
        assert.equal(lender.amount + borrower.amount + keeper.amount + paid, LOAN.collAmt);
        for (const [i, out] of r.c.outs.entries()) {
          assert.equal(r.c.outNotes[i], C.H([out.amount, out.pk, out.blind]));
        }
      });
    }
  }

  test("FEE-CFG-05: a fee-off or a 36 bps opening under the 37 bps commit has no Health witness", async () => {
    for (const [name, flow] of Object.entries(SEIZING)) {
      const { input } = (await run(name, 1)).c;
      assert.equal(input.fee_bps, 37n);
      await expectWitnessFail(built, { ...input, fee_bps: 0n, fee_min: 0n, fee_max: 0n, q: 0n, r: 0n });
      const prod = flow.seize * 36n;
      await expectWitnessFail(built, { ...input, fee_bps: 36n, q: prod / 10_000n, r: prod % 10_000n });
    }
  });

  test("FEE-SHAPE-02: OPEN, HEARTBEAT and TOPUP carry a fee note that scans to +0 in both configs", async () => {
    for (const name of Object.keys(ZERO_BASE)) {
      for (const k of [0, 1]) {
        const r = await run(name, k);
        assert.deepEqual([r.pub[0], r.pub[1], r.pub[2]], [r.c.hS, r.c.hA, r.c.hD]);
        assert.deepEqual(scanOf(r), { ok: true, fee: 0n }, `${name} config ${k}`);
        assert.equal(r.c.input.fee_bps, k === 0 ? 0n : 37n);
      }
      const kept = (await run(name, 1)).c.outs[0].amount;
      const full = name === "open" ? 0n : LOAN.collAmt + (ZERO_BASE[name].over.addAmt ?? 0n);
      assert.equal(kept, full, `${name}: the re-lock carries the full amount`);
    }
  });

  test("FEE-SHAPE-01: every Health mode has one public shape at fee 0 and at fee > 0", async () => {
    for (const name of [...Object.keys(SEIZING), ...Object.keys(ZERO_BASE)]) {
      const [off, on] = [await run(name, 0), await run(name, 1)];
      const shapes = [off, on].map((r) => shapeOf(r.rows, r.c.outNotes.length + 1));
      assert.deepEqual(shapes[0], shapes[1], name);
      for (const r of [off, on]) {
        assert.notEqual(r.c.lane.fee_note, 0n);
        assert.notEqual(r.c.lane.fee_ct, 0n);
        assert.notDeepEqual([r.c.lane.ephX, r.c.lane.ephY], [0n, 1n]);
        scanOf(r);
      }
      assert.notEqual(off.pub[0], on.pub[0], "hS folds fee_commit");
      console.log(`FEE-SHAPE-01 ${name} fee0 == fee1: ${shapes[0].join(" ")}`);
    }
  });

  test("FEE-V-1 observer: no hit of the fee, the hidden seize base or the bps sentinel", async () => {
    for (const [name, flow] of Object.entries(SEIZING)) {
      const r = await run(name, 1);
      const sentinels = feeSentinels(name, { fee: flow.fee, base: flow.seize });
      const blobs = publicBlobs(name, r.rows);
      assert.deepEqual(await observerHits(blobs, sentinels), [], name);
      const planted = [...blobs, ...publicBlobs("plant", [["base", "u64", flow.seize]])];
      const hits = await observerHits(planted, sentinels);
      assert.ok(hits.length > 0 && hits.every((h) => h.where === "plant.base"), "a planted base is found");
    }
  });
});
