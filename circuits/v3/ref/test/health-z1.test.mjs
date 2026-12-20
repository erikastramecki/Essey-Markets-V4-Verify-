import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { before, test } from "node:test";

import { loadCrypto } from "../../../../scripts/v3/spikes/crypto.mjs";
import { BASE, GRACE_S, HEALTH_VERSION, MODE, healthCase } from "../../health/ref.mjs";
import { constantLeaf, dummyNull, padLeaf } from "../pad.mjs";
import { terms2 } from "../terms2.mjs";
import { CIRCUITS } from "../z1-domains.mjs";

const F = 100_000n;
const FLAT = { feeBps: 1n, feeMin: F, feeMax: F };
const CRASH = 3_500_000_000_000n;
const OVER = {
  [MODE.LIQUIDATE]: { p_spot: CRASH, p_ema: CRASH },
  [MODE.DEFAULT]: { time_s: BASE.maturity_s + GRACE_S },
  [MODE.TOPUP]: { addAmt: 20_000_000n },
};
const SEIZING = [MODE.LIQUIDATE, MODE.DEFAULT, MODE.FAULT];
const KEEPING = [MODE.OPEN, MODE.HEARTBEAT, MODE.TOPUP, MODE.RELEASE];
const GARBAGE = { principal: 1n, rate_bps: 9_999n, lenderEncSk: 77n, salt_t: 5n };

let C;
const build = (mode, over = {}) => healthCase(C, mode, { ...OVER[mode], ...over });
const digests = (c) => [c.hS, c.hA, c.hD];

before(async () => {
  C = await loadCrypto();
});

test("the terms commit is Terms2 of ref/terms2.mjs, and hRest is its inner hash", async () => {
  for (const mode of Object.values(MODE)) {
    const c = build(mode);
    const t = await terms2({
      owed: c.input.owed,
      maturityS: c.input.maturity_s,
      borrowerPk: c.input.borrowerPk,
      lenderPk: c.input.lenderPk,
      principal: c.input.principal,
      rateBps: c.input.rate_bps,
      encX: c.input.lenderEncX,
      encY: c.input.lenderEncY,
      saltT: c.input.salt_t,
    });
    assert.equal(c.input.hRest, t.hRest, `mode ${mode}`);
    assert.equal(c.termsH, t.terms, `mode ${mode}`);
  }
});

test("outside TOPUP and OPEN, garbage in principal, rate, enc point and salt keeps every digest", () => {
  for (const mode of [MODE.HEARTBEAT, MODE.LIQUIDATE, MODE.DEFAULT, MODE.RELEASE, MODE.FAULT]) {
    const honest = build(mode);
    const blind = build(mode, { ...GARBAGE, hRest: honest.input.hRest });
    assert.notEqual(blind.input.lenderEncX, honest.input.lenderEncX);
    assert.deepEqual(digests(blind), digests(honest), `mode ${mode}`);
  }
});

test("seizures pay fee 0 under a flat config, and the keeper share is the one of today", () => {
  for (const mode of SEIZING) {
    const flat = build(mode, { ...FLAT, bonus_bps: 600n });
    const off = build(mode, { feeBps: 0n, bonus_bps: 600n });
    assert.equal(flat.fee, 0n, `mode ${mode}`);
    assert.ok(flat.seize > 10n * F, `mode ${mode}: the seize would carry a flat fee`);
    assert.deepEqual(flat.outNotes, off.outNotes, `mode ${mode}`);
    assert.equal(flat.kf, (flat.seize * flat.input.keeper_bps) / 10_000n);
    assert.equal(flat.outs[2].amount, flat.kf);
    assert.equal(
      flat.outs.reduce((s, o) => s + o.amount, 0n),
      flat.avail,
    );
    assert.notEqual(flat.hS, off.hS, "hS folds the fee commit");
  }
});

test("outside a seizure out1 and out2 are zero notes under the prover's pad keys", async () => {
  for (const mode of KEEPING) {
    const c = build(mode);
    assert.equal(c.outNotes[1], await padLeaf(c.input.padPk1, c.input.padBlind1), `mode ${mode}`);
    assert.equal(c.outNotes[2], await padLeaf(c.input.keeperPk, c.input.keeperBlind), `mode ${mode}`);
    const other = build(mode, { padSk1: 900n, padBlind1: 901n, keeperSk: 902n, keeperBlind: 903n });
    assert.notEqual(other.outNotes[1], c.outNotes[1]);
    assert.notEqual(other.outNotes[2], c.outNotes[2]);
    assert.notEqual(other.hA, c.hA);
  }
});

test("no inserted output is Poseidon3(0, 0, 0); only OPEN's out0, which no entry inserts, is", async () => {
  const zero = await constantLeaf();
  for (const mode of Object.values(MODE)) {
    const c = build(mode);
    const constant = c.outNotes.map((n) => n === zero);
    assert.deepEqual(constant, [mode === MODE.OPEN, false, false], `mode ${mode}`);
  }
});

test("a seizure keeps the borrower and keeper outputs, and the pad key does not reach them", () => {
  for (const mode of SEIZING) {
    const c = build(mode);
    assert.equal(c.outs[1].pk, c.input.borrowerPk);
    assert.equal(c.outs[2].pk, c.input.keeperPk);
    const repadded = build(mode, { padSk1: 900n, padBlind1: 901n });
    assert.deepEqual(digests(repadded), digests(c), `mode ${mode}`);
  }
});

test("two dummy nullifiers fold into hD's last slots and move with their seeds", async () => {
  const c = build(MODE.HEARTBEAT);
  assert.deepEqual(c.dummies, [await dummyNull(BASE.dummySeed0), await dummyNull(BASE.dummySeed1)]);
  const d = c.input;
  const lane = c.lane;
  const row = [
    lane.ephX,
    lane.ephY,
    lane.fee_ct,
    c.delivery.lEx,
    c.delivery.lEy,
    c.delivery.lCt,
    ...c.dummies,
  ];
  assert.equal(c.hD, C.H(row));
  for (const seed of ["dummySeed0", "dummySeed1"]) {
    const other = build(MODE.HEARTBEAT, { [seed]: d[seed] + 1n });
    assert.notEqual(other.hD, c.hD, seed);
    assert.equal(other.hS, c.hS, seed);
  }
});

test("hS is Poseidon9 over the market and time row hP, and hA carries version 2", () => {
  const c = build(MODE.LIQUIDATE);
  const i = c.input;
  const hP = C.H([i.c_dec, i.l_dec, i.ltv_bps, i.liq_bps, i.bonus_bps, i.keeper_bps, i.time_s, i.nonce]);
  assert.equal(c.hP, hP);
  const row = [
    i.mode,
    i.loanKey,
    c.lock.note,
    c.commitIn,
    i.addCommit,
    i.fee_commit,
    i.cfg_version,
    i.extHash,
    hP,
  ];
  assert.equal(c.hS, C.H(row));
  assert.equal(HEALTH_VERSION, 2n);
  assert.equal(c.hA, C.H([i.p_spot, i.p_ema, i.expo, ...c.outNotes, c.lane.fee_note, 2n]));
});

test("health.circom folds hS, hP and hD in the ref's order", () => {
  const text = readFileSync(join(CIRCUITS, "health/health.circom"), "utf8");
  const ins = (name) =>
    [...text.matchAll(new RegExp(`^ {4}${name}\\.inputs\\[\\d\\] <== ([^;]+);`, "gm"))].map((m) => m[1]);
  assert.deepEqual(ins("hs"), [
    "mode",
    "loanKey",
    "coll.note",
    "commitIn",
    "addCommit",
    "fee_commit",
    "cfg_version",
    "extHash",
    "hp.out",
  ]);
  assert.deepEqual(ins("hp"), [
    "c_dec",
    "l_dec",
    "ltv_bps",
    "liq_bps",
    "bonus_bps",
    "keeper_bps",
    "time_s",
    "nonce",
  ]);
  assert.deepEqual(ins("hd"), [
    "lane.ephX",
    "lane.ephY",
    "lane.fee_ct",
    "lEx",
    "lEy",
    "lCt",
    "dummy0.out",
    "dummy1.out",
  ]);
  assert.match(text, /^ {4}lane\.base <== 0;$/m);
  assert.match(text, /^ {4}return 2;$/m);
});
