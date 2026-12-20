import { createHash } from "node:crypto";
import { writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { poseidonHash } from "@mysten/sui/zklogin";

import { DOM_FEE, DOM_LOCK } from "../../../../packages/sdk-v3/src/v3/domains.ts";
import {
  feeCommit,
  feeLane,
  feeOf,
  fieldAdd,
  treasuryPoint,
} from "../../../../packages/sdk-v3/src/v3/fees.ts";

const U64 = (1n << 64n) - 1n;
const here = dirname(fileURLToPath(import.meta.url));

const pk = 3n;
const salt = 11n;
const version = 1n;
const eph = 4n;
const tSk = 9n;

function s(n: bigint): string {
  return n.toString();
}

type Rates = { base: bigint; bps: bigint; min: bigint; max: bigint };

async function positive(
  id: string,
  line: string,
  rates: Rates,
  opts: { eph?: bigint; warning?: string } = {},
) {
  const { tx, ty } = await treasuryPoint(tSk);
  const got = await feeLane({
    ...rates,
    pk,
    tx,
    ty,
    salt,
    version,
    eph: opts.eph ?? eph,
  });
  return {
    id,
    line,
    ...(opts.warning ? { warning: opts.warning } : {}),
    input: {
      base: s(rates.base),
      fee_bps: s(rates.bps),
      fee_min: s(rates.min),
      fee_max: s(rates.max),
      fee_pk: s(pk),
      tX: s(tx),
      tY: s(ty),
      fee_salt: s(salt),
      cfg_version: s(version),
      eph: s(opts.eph ?? eph),
      q: s(got.q),
      r: s(got.r),
      fee_commit: s(got.fee_commit),
    },
    expect: {
      fee: s(got.fee),
      fee_note: s(got.fee_note),
      ephX: s(got.ephX),
      ephY: s(got.ephY),
      fee_ct: s(got.fee_ct),
    },
  };
}

function cloneInput(
  row: Awaited<ReturnType<typeof positive>>,
  patch: Record<string, string>,
  expectPatch: Record<string, string> = {},
) {
  return {
    input: { ...row.input, ...patch },
    expect: { ...row.expect, ...expectPatch },
  };
}

const { tx, ty } = await treasuryPoint(tSk);
const fivePct = (base: bigint) => (base * 500n) / 10_000n;
const shapeEph =
  BigInt(`0x${createHash("sha256").update("essey.v3.fee-shape.eph").digest("hex")}`) & ((1n << 252n) - 1n);
if (shapeEph === 0n) throw new Error("fee-off ephemeral collided with zero");

const zero = await positive(
  "zero_bps",
  "FEE-V-0",
  { base: 10_000n, bps: 0n, min: 5n, max: 100n },
  {
    eph: shapeEph,
    warning:
      "FEE-SHAPE-01. Design decision Nov 10: zero ephemeral rejected. The fee-off witness uses a non-zero ephemeral.",
  },
);
const feeV1 = await positive("fee_v1", "FEE-V-1", {
  base: 1_000_000n,
  bps: 37n,
  min: 1n,
  max: fivePct(1_000_000n),
});
const feeV1Min = await positive("fee_v1_min_clamp", "FEE-V-1", {
  base: 100n,
  bps: 37n,
  min: 1n,
  max: fivePct(100n),
});
const bpsFull = await positive("bps_1000", "D2-vector", { base: 12_345n, bps: 1_000n, min: 0n, max: U64 });
const maxClamp = await positive("max_clamp", "D2-vector", {
  base: 10_000n,
  bps: 1_000n,
  min: 1n,
  max: 500n,
});
const baseZero = await positive("base_zero", "FEE-SHAPE-02", { base: 0n, bps: 37n, min: 1n, max: 100n });
const baseMax = await positive("base_u64_max", "D2-vector", { base: U64, bps: 37n, min: 1n, max: U64 });
const over = feeOf({ base: 10n, bps: 1_000n, min: 50n, max: 100n });
const probe = await feeLane({
  base: 10n,
  bps: 1_000n,
  min: 0n,
  max: 0n,
  pk,
  tx,
  ty,
  salt,
  version,
  eph,
});
const minAbove = {
  id: "min_above_cap",
  line: "F-1 rate cap",
  input: {
    base: "10",
    fee_bps: "1000",
    fee_min: "50",
    fee_max: "100",
    fee_pk: s(pk),
    tX: s(tx),
    tY: s(ty),
    fee_salt: s(salt),
    cfg_version: s(version),
    eph: s(eph),
    q: s(over.q),
    r: s(over.r),
    fee_commit: s(feeCommit({ bps: 1_000n, min: 50n, max: 100n, pk, tx, ty, salt, version })),
  },
  expect: {
    fee: s(over.fee),
    fee_note: s(poseidonHash([over.fee, pk, probe.rFee])),
    ephX: s(probe.ephX),
    ephY: s(probe.ephY),
    fee_ct: s(fieldAdd(over.fee, probe.ctBlind)),
  },
};
const goldenPoint = await treasuryPoint(2n);
const golden = await positive("d1_golden", "D1-golden", { base: 0n, bps: 0n, min: 0n, max: 0n }, { eph: 4n });
golden.input.fee_pk = "2";
golden.input.tX = s(goldenPoint.tx);
golden.input.tY = s(goldenPoint.ty);
golden.input.fee_salt = "5";
golden.input.cfg_version = "1";
const goldenLane = await feeLane({
  base: 0n,
  bps: 0n,
  min: 0n,
  max: 0n,
  pk: 2n,
  tx: goldenPoint.tx,
  ty: goldenPoint.ty,
  salt: 5n,
  version: 1n,
  eph: 4n,
});
golden.input.q = s(goldenLane.q);
golden.input.r = s(goldenLane.r);
golden.input.fee_commit = s(goldenLane.fee_commit);
golden.expect.fee = s(goldenLane.fee);
golden.expect.fee_note = s(goldenLane.fee_note);
golden.expect.ephX = s(goldenLane.ephX);
golden.expect.ephY = s(goldenLane.ephY);
golden.expect.fee_ct = s(goldenLane.fee_ct);

const otherEph = await feeLane({
  base: 1_000_000n,
  bps: 37n,
  min: 1n,
  max: fivePct(1_000_000n),
  pk,
  tx,
  ty,
  salt,
  version,
  eph: 5n,
});
const wrongDomain = poseidonHash([DOM_LOCK, 0n, 5n, 100n, pk, tx, ty, salt, version]);

const doc = {
  schema: "essey-v3-fee-lane-1",
  binding:
    "master §2.5 (E-7, E-21, E-22), plus decisions Nov 10: zero ephemeral rejected, fee_bps <= 1000. F-1: fee * 10000 <= base * MAX_FEE_BPS, so a min that lifts the fee over that cap is negative.",
  treasuryScalar: s(tSk),
  goldenScalar: "2",
  positive: [zero, feeV1, feeV1Min, bpsFull, maxClamp, baseZero, baseMax, golden],
  negative: [
    {
      id: "range_overflow",
      line: "range overflow",
      ...cloneInput(zero, { base: s(1n << 64n) }),
    },
    {
      id: "range_overflow_fee_max",
      line: "range overflow",
      ...cloneInput(feeV1, {
        fee_max: s(1n << 64n),
        fee_commit: s(poseidonHash([DOM_FEE, 37n, 1n, 1n << 64n, pk, tx, ty, salt, version])),
      }),
    },
    {
      id: "bps_1001",
      line: "bps cap",
      ...cloneInput(
        zero,
        {
          fee_bps: "1001",
          eph: s(eph),
          q: "1001",
          r: "0",
          fee_commit: s(poseidonHash([DOM_FEE, 1001n, 5n, 100n, pk, tx, ty, salt, version])),
        },
        {
          fee: "100",
          fee_note: s(poseidonHash([100n, pk, probe.rFee])),
          ephX: s(probe.ephX),
          ephY: s(probe.ephY),
          fee_ct: s(fieldAdd(100n, probe.ctBlind)),
        },
      ),
    },
    {
      id: "zero_eph",
      line: "design decision Nov 10: zero ephemeral rejected",
      ...cloneInput(zero, { eph: "0" }),
    },
    {
      id: "wrong_domain",
      line: "wrong domain",
      ...cloneInput(zero, { fee_commit: s(wrongDomain) }),
    },
    {
      id: "fee_commit_mismatch",
      line: "fee commitment mismatch",
      ...cloneInput(feeV1, { fee_commit: s(BigInt(feeV1.input.fee_commit) + 1n) }),
    },
    {
      id: "ecdh_blind_mismatch",
      line: "ECDH blind mismatch",
      ...cloneInput(feeV1, {}, { fee_note: s(otherEph.fee_note) }),
    },
    {
      id: "ecdh_identity",
      line: "ECDH blind mismatch",
      ...cloneInput(
        zero,
        { tX: "0", tY: "1" },
        { fee: "0", fee_note: "0", ephX: "0", ephY: "0", fee_ct: "0" },
      ),
    },
    {
      id: "ecdh_off_curve",
      line: "ECDH blind mismatch",
      ...cloneInput(
        zero,
        { tX: "3", tY: "4" },
        { fee: "0", fee_note: "0", ephX: "0", ephY: "0", fee_ct: "0" },
      ),
    },
    {
      id: "divrem_mismatch",
      line: "D2-vector",
      ...cloneInput(zero, { r: "1" }),
    },
    minAbove,
  ],
};

const out = join(here, "fee_lane.vectors.json");
writeFileSync(out, JSON.stringify(doc, null, 2) + "\n");
console.log(`wrote ${out} (${doc.positive.length} positive, ${doc.negative.length} negative)`);
