import { writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { loadCrypto } from "../../../../scripts/v3/spikes/crypto.mjs";
import { BASE, GRACE_S, HEALTH_VERSION, MODE, healthCase } from "../ref.mjs";

const HERE = dirname(fileURLToPath(import.meta.url));
const BPS = 10_000n;
const HB_STEP_BPS = 500n;
const DUE = BASE.maturity_s + GRACE_S;

// B-SPEC.md:303: F = floor(min(spot, ema) * (BPS - k * HB_STEP_BPS) / BPS).
export const floorPrice = (k) => (BASE.p_spot * (BPS - k * HB_STEP_BPS)) / BPS;
const atFloor = (k) => ({ p_spot: floorPrice(k), p_ema: floorPrice(k) });

// B-SPEC.md:304: TOPUP and RELEASE take no reading.
const UNPRICED = { p_spot: 0n, p_ema: 0n, expo: 0n };

export const VALID = [
  ["open-at-ltv-line", MODE.OPEN, { principal: 42_000_000_000n }],
  ["heartbeat-k1", MODE.HEARTBEAT, atFloor(1n)],
  ["heartbeat-k8-at-line", MODE.HEARTBEAT, { ...atFloor(8n), owed: 30_600_000_000n }],
  ["topup", MODE.TOPUP, { ...UNPRICED, addAmt: 20_000_000n }],
  ["liquidate-surplus", MODE.LIQUIDATE, { p_spot: 3_500_000_000_000n, p_ema: 3_400_000_000_000n }],
  ["liquidate-capped", MODE.LIQUIDATE, { p_spot: 1_000_000_000_000n, p_ema: 1_100_000_000_000n }],
  ["default", MODE.DEFAULT, { time_s: DUE, p_spot: 5_000_000_000_000n, p_ema: 7_000_000_000_000n }],
  ["release", MODE.RELEASE, UNPRICED],
  ["fault", MODE.FAULT, {}],
];

export function rowsOf(c) {
  const i = c.input;
  return {
    hS: [
      i.mode,
      i.loanKey,
      c.lock.note,
      c.commitIn,
      i.addCommit,
      c.lane.fee_commit,
      c.lane.cfg,
      i.extHash,
      c.hP,
    ],
    hP: [i.c_dec, i.l_dec, i.ltv_bps, i.liq_bps, i.bonus_bps, i.keeper_bps, i.time_s, i.nonce],
    hA: [i.p_spot, i.p_ema, i.expo, ...c.outNotes, c.lane.fee_note, HEALTH_VERSION],
    hD: [
      c.lane.ephX,
      c.lane.ephY,
      c.lane.fee_ct,
      c.delivery.lEx,
      c.delivery.lEy,
      c.delivery.lCt,
      ...c.dummies,
    ],
  };
}

export const text = (v) => JSON.stringify(v, (_k, x) => (typeof x === "bigint" ? x.toString() : x), 2);

export function fixtureOf(C, [name, mode, over]) {
  const c = healthCase(C, mode, over);
  return {
    name,
    mode,
    over,
    input: c.input,
    rows: rowsOf(c),
    hS: c.hS,
    hA: c.hA,
    hD: c.hD,
    outs: c.outs,
    fee: c.fee,
  };
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const C = await loadCrypto();
  const fixtures = VALID.map((spec) => fixtureOf(C, spec));
  writeFileSync(join(HERE, "valid.json"), `${text(fixtures)}\n`);
  console.log(`wrote ${fixtures.length} fixtures`);
}
