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
import { DOM, feeMath, loadCrypto, pkOf } from "../../../scripts/v3/spikes/crypto.mjs";
import { depCase } from "../deposit/ref.mjs";
import { js4Case } from "../joinsplit/ref.mjs";
import { BUILD, CIR, compile, expectWitnessFail, witness } from "./kit.mjs";

// floor(3e15 * 37 / 10^4). Both the base and the fee are above 2^40, so the observer scan is strong.
const BASE = 3_000_000_000_000_000n;
const FEE = 11_100_000_000_000n;
const CONFIGS = [FEE_OFF, sentinelConfig(BASE)];
const NOTE = { pk: 31n, blind: 32n };
const INS = [
  { amount: 6_000_000_000_000_000n, sk: 2n, blind: 3n },
  { amount: 4_000_000_000_000_000n, sk: 4n, blind: 5n },
];
const OUT0 = { amount: 2_500_000_000_000_000n, pk: 21n, blind: 22n };
const OUTS = { out0: OUT0, out1: { pk: 23n, blind: 24n }, pad: { pk: 12n, blind: 13n } };

const FLOWS = {
  deposit: {
    circuit: "dep",
    fee: FEE,
    build: (C, fee) => depCase(C, { value: BASE, ...NOTE, fee }),
    kept: (paid) => BASE - paid,
  },
  faucet: {
    circuit: "dep",
    fee: 0n,
    build: (C, fee) => depCase(C, { value: BASE, ...NOTE, faucet: true, fee }),
    kept: () => BASE,
  },
  withdraw: {
    circuit: "js4",
    fee: FEE,
    build: (C, fee) => js4Case(C, { ...OUTS, ins: INS, wd: BASE, fee }),
    kept: (paid) => 4_500_000_000_000_000n - paid,
  },
  exit: {
    circuit: "js4",
    fee: FEE,
    build: (C, fee, paid) =>
      js4Case(C, {
        ...OUTS,
        out0: { ...OUT0, amount: 0n },
        ins: [
          { ...INS[0], amount: BASE + paid },
          { ...INS[1], amount: 0n },
        ],
        wd: BASE,
        fee,
      }),
    kept: () => 0n,
  },
  transfer: {
    circuit: "js4",
    fee: 0n,
    build: (C, fee) => js4Case(C, { ...OUTS, ins: INS, fee }),
    kept: () => 7_500_000_000_000_000n,
  },
};

const PUBLICS = { dep: 3, js4: 5 };
const PIN = [37n, 0n, 150_000_000_000_000n];
// [deposit, fee at (37, 1, 5% of BASE), fee at (37, 0, 5% of BASE)]. null: no witness.
// With fee_min = 1 the fee is 1 below 271 units, and fee * 10^4 <= base * 1000 refuses a base under 10.
const DUST = [
  [1n, null, 0n],
  [9n, null, 0n],
  [10n, 1n, 0n],
  [270n, 1n, 0n],
  [271n, 1n, 1n],
  [540n, 1n, 1n],
  [541n, 2n, 2n],
];
// fee_max as 5% of the dust deposit itself: the cap is 0 below 20 units, so fee_min = 1 takes nothing.
const DUST_OWN_CAP = [
  [1n, 0n],
  [19n, 0n],
  [20n, 1n],
];
const NOTES = { dep: 2, js4: 4 };

function rowsOf(circuit, c, pub) {
  const m = c.move;
  const lane = [
    ["eph_x", "u256", m.eph_x],
    ["eph_y", "u256", m.eph_y],
    ["fee_ct", "u256", m.fee_ct],
    ["fee_commit", "u256", m.fee_commit],
  ];
  if (circuit === "dep") {
    return [["value", "u64", m.value], ["note", "u256", pub[0]], ["fee_note", "u256", pub[1]], ...lane];
  }
  return [
    ["root", "u256", pub[0]],
    ["n0", "u256", pub[1]],
    ["n1", "u256", pub[2]],
    ...m.outs.map((leaf, i) => [i === 2 ? "fee_note" : `out${i}`, "u256", leaf]),
    ...lane,
    ["amount", "u64", m.amount],
    ["relayer_fee", "u64", m.relayer_fee],
  ];
}

describe("D15 fee lines: deposit, faucet, withdraw, exit, transfer", { timeout: 900_000 }, () => {
  let C;
  let feePk;
  const built = {};
  const ran = new Map();

  const paidOf = (flow, k) => (k === 1 ? FLOWS[flow].fee : 0n);

  // One witness per flow and config. `pub` is what the circuit output, not what the reference says.
  async function run(flow, k) {
    const key = `${flow}-${k}`;
    if (!ran.has(key)) {
      const { circuit, build } = FLOWS[flow];
      const c = build(C, CONFIGS[k], paidOf(flow, k));
      const w = await witness(built[circuit], c.input);
      const pub = w.slice(1, 1 + PUBLICS[circuit]).map(BigInt);
      ran.set(key, { c, pub, circuit, rows: rowsOf(circuit, c, pub) });
    }
    return ran.get(key);
  }

  function scanOf({ c, pub, circuit }) {
    const m = c.move;
    const fee_note = circuit === "dep" ? pub[1] : m.outs[2];
    return feeScan(C, TREASURY_SK, feePk, { ephX: m.eph_x, ephY: m.eph_y, fee_ct: m.fee_ct, fee_note });
  }

  function foldsOf({ c, circuit }) {
    const m = c.move;
    if (circuit === "dep") {
      const ctx = [DOM.DEP, m.value, m.base, m.fee_commit, m.eph_x, m.eph_y, m.fee_ct, m.cfg_version];
      return [C.H(ctx)];
    }
    const ctx = [DOM.JS, m.public_amount, m.ext_hash, m.fee_commit, m.eph_x, m.eph_y, m.fee_ct];
    return [C.H([DOM.JSO, ...m.outs]), C.H([...ctx, m.cfg_version, m.relayer_fee])];
  }

  function commitOf(i) {
    const key = [i.fee_pk, i.tX, i.tY, i.fee_salt, i.cfg_version];
    return C.H([DOM.FEE, i.fee_bps, i.fee_min, i.fee_max, ...key]);
  }

  async function dustFee(value, fee) {
    const c = depCase(C, { value, ...NOTE, fee });
    const w = await witness(built.dep, c.input);
    const pub = w.slice(1, 4).map(BigInt);
    assert.deepEqual(pub, c.publics);
    assert.equal(pub[0], C.H([value - c.fee, NOTE.pk, NOTE.blind]));
    assert.deepEqual(scanOf({ c, pub, circuit: "dep" }), { ok: true, fee: c.fee });
    return c.fee;
  }

  before(async () => {
    C = await loadCrypto();
    feePk = C.H([3n]);
    built.dep = compile(join(CIR, "deposit/deposit.circom"), join(BUILD, "d15-dep"));
    built.js4 = compile(join(CIR, "joinsplit/js4.circom"), join(BUILD, "d15-js4"));
  });

  for (const flow of Object.keys(FLOWS)) {
    for (const k of [0, 1]) {
      const what = k === 0 ? "the fee scan shows +0" : `the fee scan recovers ${FLOWS[flow].fee}`;
      test(`FEE-${flow}-${k}: ${what}, the fee note opens, and value is conserved`, async () => {
        const r = await run(flow, k);
        const paid = paidOf(flow, k);
        assert.deepEqual(r.pub, r.c.publics);
        assert.deepEqual(r.pub.slice(-foldsOf(r).length), foldsOf(r));
        assert.deepEqual(scanOf(r), { ok: true, fee: paid });

        const kept = FLOWS[flow].kept(paid);
        if (r.circuit === "dep") {
          assert.equal(r.pub[0], C.H([kept, NOTE.pk, NOTE.blind]));
          assert.equal(r.c.move.value, kept + paid);
          return;
        }
        const { input, move } = r.c;
        const sumIn = input.inAmount[0] + input.inAmount[1];
        assert.equal(input.outAmount1, kept);
        assert.equal(move.outs[0], C.H([input.outAmount0, OUT0.pk, OUT0.blind]));
        assert.equal(move.outs[1], C.H([kept, OUTS.out1.pk, OUTS.out1.blind]));
        assert.equal(sumIn, move.amount + input.outAmount0 + kept + paid + move.relayer_fee);
        if (paid > 0n) await expectWitnessFail(built.js4, { ...input, outAmount1: kept + paid });
      });
    }
  }

  test("FEE-CFG-05: a fee-off or a 36 bps opening under the 37 bps commit has no witness", async () => {
    for (const flow of ["deposit", "withdraw"]) {
      const { c, circuit } = await run(flow, 1);
      const { input } = c;
      assert.equal(input.fee_bps, 37n);
      const off = { fee_bps: 0n, fee_min: 0n, fee_max: 0n, q: 0n, r: 0n };
      await expectWitnessFail(built[circuit], { ...input, ...off });
      const prod = BASE * 36n;
      await expectWitnessFail(built[circuit], {
        ...input,
        fee_bps: 36n,
        q: prod / 10_000n,
        r: prod % 10_000n,
      });
      await expectWitnessFail(built[circuit], { ...input, fee_commit: input.fee_commit + 1n });
    }
  });

  test("PIN (37, 0, 5%): fee_bps 37, fee_min 0, fee_max 5% of the base pays the reference fee; a fee one unit low or a commit with one member changed has no witness", async () => {
    assert.deepEqual(CONFIGS[1], { bps: PIN[0], feeMin: PIN[1], feeMax: PIN[2] });
    assert.equal(PIN[2] * 20n, BASE);
    assert.equal(feeMath(BASE, ...PIN).fee, FEE);
    for (const flow of ["deposit", "withdraw"]) {
      const r = await run(flow, 1);
      const { input } = r.c;
      assert.deepEqual([input.fee_bps, input.fee_min, input.fee_max], PIN);
      assert.equal(input.q, FEE);
      assert.equal(commitOf(input), input.fee_commit);
      assert.deepEqual(r.pub, r.c.publics);
      assert.deepEqual(scanOf(r), { ok: true, fee: FEE });

      const low = { ...input, q: input.q - 1n, r: input.r + 10_000n };
      if (flow === "withdraw") {
        low.outAmount1 = input.outAmount1 + 1n;
        await expectWitnessFail(built.js4, { ...input, outAmount1: low.outAmount1 });
      }
      await expectWitnessFail(built[r.circuit], low);

      const changed = { fee_bps: 36n, fee_min: 1n, fee_max: PIN[2] + 1n };
      for (const [member, value] of Object.entries(changed)) {
        const fee_commit = commitOf({ ...input, [member]: value });
        assert.notEqual(fee_commit, input.fee_commit, member);
        await expectWitnessFail(built[r.circuit], { ...input, fee_commit });
      }
    }
  });

  test("DUST fee_min = 1: what a dust deposit pays under (37, 1, 5%), next to (37, 0, 5%)", async () => {
    const [bps, , feeMax] = PIN;
    const minOne = { bps, feeMin: 1n, feeMax };
    for (const [value, atMinOne, atPin] of DUST) {
      assert.equal(await dustFee(value, CONFIGS[1]), atPin, `deposit ${value} at fee_min 0`);
      if (atMinOne === null) {
        const c = depCase(C, { value, ...NOTE, fee: minOne });
        assert.equal(c.fee, 1n);
        await expectWitnessFail(built.dep, c.input);
      } else {
        assert.equal(await dustFee(value, minOne), atMinOne, `deposit ${value} at fee_min 1`);
      }
      console.log(
        `DUST deposit ${value}: fee_min 1 pays ${atMinOne ?? "no witness"}, fee_min 0 pays ${atPin}`,
      );
    }
    for (const [value, paid] of DUST_OWN_CAP) {
      const ownCap = { ...sentinelConfig(value), feeMin: 1n };
      assert.equal(await dustFee(value, ownCap), paid, `deposit ${value} at fee_max ${ownCap.feeMax}`);
      console.log(`DUST deposit ${value}: fee_min 1 with fee_max ${ownCap.feeMax} pays ${paid}`);
    }
  });

  test("FEE-SHAPE-01: each flow has one argument shape and one note count at fee 0 and at fee > 0", async () => {
    for (const flow of Object.keys(FLOWS)) {
      const [off, on] = [await run(flow, 0), await run(flow, 1)];
      const shapes = [off, on].map((r) => shapeOf(r.rows, NOTES[r.circuit]));
      assert.deepEqual(shapes[0], shapes[1], flow);
      assert.equal(off.pub.length, on.pub.length);
      for (const r of [off, on]) {
        const row = Object.fromEntries(r.rows.map(([name, , value]) => [name, value]));
        assert.notEqual(row.fee_note, 0n, `${flow}: the fee note is a commitment in both configs`);
        assert.notEqual(row.fee_ct, 0n);
        assert.notDeepEqual([row.eph_x, row.eph_y], [0n, 1n]);
      }
      assert.notEqual(off.c.move.fee_commit, on.c.move.fee_commit);
      console.log(`FEE-SHAPE-01 ${flow} fee0 == fee1: ${shapes[0].join(" ")}`);
    }
  });

  test("FEE-V-1 observer: no hit of the fee value or the bps sentinel in any public argument", async () => {
    for (const flow of Object.keys(FLOWS)) {
      const r = await run(flow, 1);
      const paid = paidOf(flow, 1);
      const sentinels = feeSentinels(flow, { fee: paid > 0n ? paid : undefined });
      const blobs = publicBlobs(flow, [...r.rows, ["h_ctx", "u256", r.pub.at(-1)]]);
      assert.deepEqual(await observerHits(blobs, sentinels), [], flow);
      if (paid === 0n) continue;
      const planted = [...blobs, ...publicBlobs("plant", [["fee", "u64", paid]])];
      const hits = await observerHits(planted, sentinels);
      assert.ok(hits.length > 0 && hits.every((h) => h.where === "plant.fee"), "a planted fee is found");
    }
  });

  test("FEE-CONS-01: notes held plus scanned fee notes equal the pool balance after a run", async () => {
    for (const k of [0, 1]) {
      const fee = CONFIGS[k];
      const deposits = INS.map((n) =>
        depCase(C, { value: n.amount, pk: pkOf(C, n.sk), blind: n.blind, fee }),
      );
      const notes = INS.map((n, i) => ({ ...n, amount: n.amount - deposits[i].fee }));
      const spend = js4Case(C, { ...OUTS, ins: notes, wd: BASE, fee });
      let fees = 0n;
      for (const [i, d] of deposits.entries()) {
        const w = await witness(built.dep, d.input);
        assert.equal(BigInt(w[1]), spend.move.in_notes[i], "the deposit's note is the note spent");
        const scanned = scanOf({ c: d, pub: [w[1], w[2]].map(BigInt), circuit: "dep" });
        assert.equal(scanned.ok, true);
        fees += scanned.fee;
      }
      const w = await witness(built.js4, spend.input);
      assert.deepEqual(w.slice(1, 6).map(BigInt), spend.publics);
      const last = scanOf({ c: spend, circuit: "js4" });
      assert.equal(last.ok, true);
      fees += last.fee;

      const balance = INS[0].amount + INS[1].amount - spend.move.amount - spend.move.relayer_fee;
      const held = spend.input.outAmount0 + spend.input.outAmount1;
      assert.equal(held + fees, balance);
      const expected = k === 0 ? 0n : 22_200_000_000_000n + 14_800_000_000_000n + FEE;
      assert.equal(fees, expected);
    }
  });
});
