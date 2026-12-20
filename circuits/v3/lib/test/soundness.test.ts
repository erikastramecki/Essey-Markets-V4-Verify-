import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdirSync } from "node:fs";
import { createRequire } from "node:module";
import { dirname, join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { assertFeeConfig } from "../../../../packages/sdk-v3/src/v3/fees.ts";
import { feeBundle, loadCrypto, ser } from "../../../../scripts/v3/spikes/crypto.mjs";
import { inputsFor } from "../../../../scripts/v3/spikes/inputs.mjs";

const require = createRequire(import.meta.url);
const HERE = dirname(fileURLToPath(import.meta.url));
const CIR = join(HERE, "../..");
const BUILD = join(CIR, "build/soundness");
const snarkjs = require(join(CIR, "node_modules/snarkjs"));
const { buildBabyjub, buildPoseidon } = require(join(CIR, "node_modules/circomlibjs"));
const P = 21888242871839275222246405745257275088548364400416034343698204186575808495617n;
const live = spawnSync("circom", ["--version"], { encoding: "utf8" }).status === 0;
const skip = live ? false : "circom is not on PATH";

function compile(file: string): string {
  const base = file.replace(/\.circom$/, "");
  const dir = join(BUILD, base);
  mkdirSync(dir, { recursive: true });
  const wasm = join(dir, `${base}_js`, `${base}.wasm`);
  const result = spawnSync(
    "circom",
    [join(HERE, file), "--wasm", "-l", join(CIR, "node_modules"), "-o", dir],
    { encoding: "utf8" },
  );
  if (result.status !== 0) throw new Error(`${file}\n${result.stdout}\n${result.stderr}`);
  return wasm;
}

function compileAbs(source: string, key: string): string {
  const dir = join(BUILD, key);
  mkdirSync(dir, { recursive: true });
  const base = source.slice(source.lastIndexOf("/") + 1).replace(/\.circom$/, "");
  const wasm = join(dir, `${base}_js`, `${base}.wasm`);
  const result = spawnSync("circom", [source, "--wasm", "-l", join(CIR, "node_modules"), "-o", dir], {
    encoding: "utf8",
  });
  if (result.status !== 0) throw new Error(`${source}\n${result.stdout}\n${result.stderr}`);
  return wasm;
}

async function accepts(wasm: string, input: Record<string, unknown>): Promise<boolean> {
  try {
    await snarkjs.wtns.calculate(input, wasm, join(BUILD, `w${Math.random().toString(16).slice(2)}.wtns`));
    return true;
  } catch {
    return false;
  }
}

function str(input: Record<string, bigint>): Record<string, string> {
  return Object.fromEntries(Object.entries(input).map(([k, v]) => [k, v.toString()]));
}

test("the rate cap rejects a 100% minimum, accepts 10%, and still accepts fee 0", { skip }, async () => {
  const wasm = compile("fee_check.circom");
  const C = await loadCrypto();
  const U64 = (1n << 64n) - 1n;
  const asCheck = (bundle: { fee: bigint; fee_note: bigint; ephX: bigint; ephY: bigint; fee_ct: bigint; inputs: Record<string, bigint> }) =>
    str({
      ...bundle.inputs,
      expectedFee: bundle.fee,
      expectedNote: bundle.fee_note,
      expectedEx: bundle.ephX,
      expectedEy: bundle.ephY,
      expectedCt: bundle.fee_ct,
    });
  const bad = feeBundle(C, { base: 1_000_000_000n, bps: 1n, feeMin: U64, feeMax: U64 });
  assert.equal(bad.fee, 1_000_000_000n);
  assert.equal(await accepts(wasm, asCheck(bad)), false);
  const ten = feeBundle(C, { base: 1_000_000_000n, bps: 1_000n, feeMin: 0n, feeMax: U64 });
  assert.equal(ten.fee, 100_000_000n);
  assert.equal(ten.fee * 10_000n, 1_000_000_000n * 1_000n);
  assert.equal(await accepts(wasm, asCheck(ten)), true);
  const zero = feeBundle(C, { base: 1_000_000_000n, bps: 0n, feeMin: 5n, feeMax: 100n });
  assert.equal(zero.fee, 0n);
  assert.equal(await accepts(wasm, asCheck(zero)), true);
  const zeroLift = feeBundle(C, { base: 1_000_000_000n, bps: 0n, feeMin: U64, feeMax: U64 });
  assert.equal(zeroLift.fee, 0n);
  assert.equal(await accepts(wasm, asCheck(zeroLift)), true);
});

test("DivRem rejects a rounded-up quotient", { skip }, async () => {
  const wasm = compile("divrem_check.circom");
  for (const [name, q, ok] of [
    ["honest", 1n, true],
    ["up1", 2n, false],
    ["upbig", 10n ** 12n, false],
  ] as const) {
    const r = (((12345n - 10000n * q) % P) + P) % P;
    assert.equal(await accepts(wasm, str({ num: 12345n, q, r })), ok, name);
  }
});

test("ValueAt rejects a field wrap and accepts decimal-18 boundaries", { skip }, async () => {
  const wasm = compile("value_at_check.circom");
  const amount = 10n ** 18n;
  const price = 2_000_000_000n;
  const n = amount * price * 10n ** 6n;
  const d = 10n ** 26n;
  const honest = await accepts(
    wasm,
    str({ amount, price, c_dec: 18n, l_dec: 6n, expo: 8n, q: n / d, r: n % d }),
  );
  const wrap = await accepts(
    wasm,
    str({ amount, price, c_dec: 18n, l_dec: 6n, expo: 8n, q: (n + P) / d, r: (n + P) % d }),
  );
  assert.equal(honest, true);
  assert.equal(wrap, false);
  const max = (1n << 64n) - 1n;
  const up = max * max * 10n ** 18n;
  assert.ok(up < 1n << 188n);
  assert.equal(
    await accepts(wasm, str({ amount: max, price: max, c_dec: 0n, l_dec: 18n, expo: 0n, q: up, r: 0n })),
    true,
  );
  const downN = max * max;
  const downD = 10n ** 36n;
  assert.equal(
    await accepts(
      wasm,
      str({
        amount: max,
        price: max,
        c_dec: 18n,
        l_dec: 0n,
        expo: 18n,
        q: downN / downD,
        r: downN % downD,
      }),
    ),
    true,
  );
});

test("CollFor accepts both decimal arms at maximum width", { skip }, async () => {
  const wasm = compile("coll_for_check.circom");
  const max = (1n << 64n) - 1n;
  const up = max * 10n ** 36n;
  assert.ok(up < 1n << 184n);
  assert.equal(
    await accepts(wasm, str({ value: max, price: 1n, c_dec: 18n, l_dec: 0n, expo: 18n, q: up, r: 0n })),
    true,
  );
  const den = max * 10n ** 18n;
  assert.equal(
    await accepts(
      wasm,
      str({ value: max, price: max, c_dec: 0n, l_dec: 18n, expo: 0n, q: max / den, r: max % den }),
    ),
    true,
  );
});

test("EcdhBlind rejects identity scalars, order-2 keys, and mixed-order keys", { skip }, async () => {
  const wasm = compile("ecdh_check.circom");
  const bj = await buildBabyjub();
  const F = bj.F;
  const point = (k: bigint) => {
    const p = bj.mulPointEscalar(bj.Base8, k);
    return [F.toObject(p[0]) as bigint, F.toObject(p[1]) as bigint];
  };
  const [pubX, pubY] = point(123456789n);
  const honest = { e: 987654321n, pubX, pubY };
  assert.equal(await accepts(wasm, str(honest)), true);
  assert.equal(await accepts(wasm, str({ ...honest, e: 0n })), false);
  assert.equal(await accepts(wasm, str({ ...honest, e: BigInt(bj.subOrder.toString()) })), false);
  assert.equal(await accepts(wasm, str({ e: 987654321n, pubX: 0n, pubY: P - 1n })), false);
  const ord2 = [F.e(0n), F.e(P - 1n)];
  const mixed = bj.addPoint(bj.mulPointEscalar(bj.Base8, 5n), ord2);
  assert.equal(
    await accepts(
      wasm,
      str({
        e: 987654321n,
        pubX: F.toObject(mixed[0]) as bigint,
        pubY: F.toObject(mixed[1]) as bigint,
      }),
    ),
    false,
  );
});

async function healthInput(kind: "honest" | "theft" | "crash") {
  const poseidon = await buildPoseidon();
  const bj = await buildBabyjub();
  const F = poseidon.F;
  const tag = (s: string) => BigInt("0x" + Buffer.from(s).toString("hex"));
  const H = (xs: bigint[]) => F.toObject(poseidon(xs)) as bigint;
  const pt = (k: bigint) => {
    const p = bj.mulPointEscalar(bj.Base8, k);
    return [bj.F.toObject(p[0]) as bigint, bj.F.toObject(p[1]) as bigint];
  };
  const [tX, tY] = pt(123456789n);
  const [lX, lY] = pt(987654321n);
  const fee = {
    fee_bps: 100n,
    fee_min: 0n,
    fee_max: 1n << 63n,
    fee_pk: 777n,
    fee_salt: 4242n,
    cfg_version: 1n,
  };
  const fee_commit = H([
    tag("ess3/fee"),
    fee.fee_bps,
    fee.fee_min,
    fee.fee_max,
    fee.fee_pk,
    tX,
    tY,
    fee.fee_salt,
    fee.cfg_version,
  ]);
  const collAmt = 1_000_000_000n;
  const owed = 900_000_000n;
  const bonus = 500n;
  const keeper = 100n;
  const target = (owed * (10000n + bonus)) / 10000n;
  const row: Record<string, bigint> = {
    mode: 4n,
    loanKey: 11n,
    collAmt,
    collBlind: 22n,
    borrowerPk: 33n,
    principal: 850_000_000n,
    rate_bps: 500n,
    owed,
    maturity_s: 1000n,
    lenderPk: 44n,
    lenderEncX: lX,
    lenderEncY: lY,
    salt_t: 55n,
    c_dec: 6n,
    l_dec: 6n,
    expo: 0n,
    ltv_bps: 7000n,
    liq_bps: 8000n,
    bonus_bps: bonus,
    keeper_bps: keeper,
    p_spot: 1n,
    p_ema: 1n,
    time_s: 2000n,
    nonce: 7n,
    keeperPk: 66n,
    keeperBlind: 77n,
    extHash: 0n,
    eL: 31337n,
    q_spot: collAmt,
    r_spot: 0n,
    q_ema: collAmt,
    r_ema: 0n,
    ...fee,
    tX,
    tY,
    eph: 1234567n,
    fee_commit,
    q_target: target,
    r_target: owed * (10000n + bonus) - target * 10000n,
  };
  const seize = (seized: bigint, qSeize: bigint, qKf: bigint) => {
    const num = target * 1_000_000n;
    const den = 1_000_000n;
    const qf = (seized * fee.fee_bps) / 10000n;
    return {
      ...row,
      q_seize: qSeize,
      r_seize: (((num - qSeize * den) % P) + P) % P,
      base: seized,
      q: qf,
      r: seized * fee.fee_bps - qf * 10000n,
      q_kf: qKf,
      r_kf: (((seized * keeper - qKf * 10000n) % P) + P) % P,
    };
  };
  if (kind === "honest") return seize(target, target, (target * keeper) / 10000n);
  if (kind === "theft") {
    const feeQ = (collAmt * fee.fee_bps) / 10000n;
    return seize(collAmt, collAmt, collAmt - feeQ);
  }
  const crash = seize(target, target, (target * keeper) / 10000n);
  crash.c_dec = 18n;
  crash.l_dec = 6n;
  crash.expo = 8n;
  crash.collAmt = 10n ** 18n;
  crash.p_spot = 1n;
  crash.p_ema = 1n;
  const powD = 10n ** 26n;
  const powL = 10n ** 6n;
  const v = (crash.collAmt * crash.p_spot * powL) / powD;
  crash.q_spot = v;
  crash.r_spot = crash.collAmt * powL - v * powD;
  crash.q_ema = v;
  crash.r_ema = crash.r_spot;
  const num = crash.q_target * powD;
  const den = crash.p_spot * powL;
  crash.q_seize = num / den;
  crash.r_seize = num - crash.q_seize * den;
  crash.base = crash.collAmt;
  crash.q = (crash.base * crash.fee_bps) / 10000n;
  crash.r = crash.base * crash.fee_bps - crash.q * 10000n;
  crash.q_kf = (crash.base * crash.keeper_bps) / 10000n;
  crash.r_kf = crash.base * crash.keeper_bps - crash.q_kf * 10000n;
  return crash;
}

test(
  "health liquidation accepts the honest split and the crash, and rejects the theft",
  { skip, timeout: 180_000 },
  async () => {
    const wasm = compileAbs(join(CIR, "health/health_liq.circom"), "health");
    const honest = await healthInput("honest");
    assert.equal(honest.base - honest.q - honest.q_kf, 926_100_000n);
    assert.equal(1_000_000_000n - honest.base, 55_000_000n);
    assert.equal(await accepts(wasm, str(honest)), true);
    const theft = await healthInput("theft");
    assert.equal(theft.q_kf, 990_000_000n);
    assert.equal(theft.q, 10_000_000n);
    assert.equal(await accepts(wasm, str(theft)), false);
    const crash = await healthInput("crash");
    assert.ok(crash.q_seize > (1n << 64n) + crash.collAmt);
    assert.equal(await accepts(wasm, str(crash)), true);
  },
);

test(
  "a valid fee config cannot make liquidation unprovable",
  { skip, timeout: 180_000 },
  async () => {
    const U64 = (1n << 64n) - 1n;
    const bases = [0n, 1n, 9n, 10n, 1_000_000_000n, U64];
    for (let bps = 0n; bps <= 1000n; bps++) {
      assertFeeConfig(bps, 0n, U64);
      if (bps === 0n) assertFeeConfig(0n, U64, U64);
      assertFeeConfig(bps, U64, 0n);
      const keeper = 10_000n - bps;
      for (const base of bases) {
        const fee = bps === 0n ? 0n : (base * bps) / 10_000n;
        const qk = (base * keeper) / 10_000n;
        assert.ok(fee * 10_000n <= base * 1_000n, `${base} bps ${bps}`);
        assert.ok(fee + qk <= base, `base ${base} bps ${bps} keeper ${keeper} fee ${fee} qk ${qk}`);
      }
    }
    assert.throws(() => assertFeeConfig(1n, U64, U64), /rate cap/);

    const wasm = compileAbs(join(CIR, "health/health_liq.circom"), "health-cap");
    const poseidon = await buildPoseidon();
    const F = poseidon.F;
    const tag = (s: string) => BigInt("0x" + Buffer.from(s).toString("hex"));
    const H = (xs: bigint[]) => F.toObject(poseidon(xs)) as bigint;
    const honest = await healthInput("honest");
    assert.equal(
      H([
        tag("ess3/fee"),
        honest.fee_bps,
        honest.fee_min,
        honest.fee_max,
        honest.fee_pk,
        honest.tX,
        honest.tY,
        honest.fee_salt,
        honest.cfg_version,
      ]),
      honest.fee_commit,
    );
    const apply = (
      row: Record<string, bigint>,
      patch: {
        fee_bps: bigint;
        fee_min: bigint;
        fee_max: bigint;
        bonus: bigint;
        keeper: bigint;
        base: bigint;
        q_target: bigint;
        r_target: bigint;
        q_seize: bigint;
        r_seize: bigint;
        q: bigint;
        r: bigint;
        q_kf: bigint;
        r_kf: bigint;
      },
    ) => ({
      ...row,
      fee_bps: patch.fee_bps,
      fee_min: patch.fee_min,
      fee_max: patch.fee_max,
      bonus_bps: patch.bonus,
      keeper_bps: patch.keeper,
      base: patch.base,
      q_target: patch.q_target,
      r_target: patch.r_target,
      q_seize: patch.q_seize,
      r_seize: patch.r_seize,
      q: patch.q,
      r: patch.r,
      q_kf: patch.q_kf,
      r_kf: patch.r_kf,
      fee_commit: H([
        tag("ess3/fee"),
        patch.fee_bps,
        patch.fee_min,
        patch.fee_max,
        row.fee_pk,
        row.tX,
        row.tY,
        row.fee_salt,
        row.cfg_version,
      ]),
    });

    const owed = honest.owed;
    const bonus = 10_000n;
    const target = (owed * (10_000n + bonus)) / 10_000n;
    const seized = honest.collAmt < target ? honest.collAmt : target;
    const fee = (seized * 1_000n) / 10_000n;
    const qk = (seized * 9_000n) / 10_000n;
    assert.equal(fee + qk, seized);
    const tight = apply(honest, {
      fee_bps: 1_000n,
      fee_min: 0n,
      fee_max: U64,
      bonus,
      keeper: 9_000n,
      base: seized,
      q_target: target,
      r_target: owed * (10_000n + bonus) - target * 10_000n,
      q_seize: target,
      r_seize: 0n,
      q: fee,
      r: seized * 1_000n - fee * 10_000n,
      q_kf: qk,
      r_kf: seized * 9_000n - qk * 10_000n,
    });
    assert.equal(await accepts(wasm, str(tight)), true);

    const badBase = honest.base;
    const bad = apply(honest, {
      fee_bps: 1n,
      fee_min: U64,
      fee_max: U64,
      bonus: honest.bonus_bps,
      keeper: 0n,
      base: badBase,
      q_target: honest.q_target,
      r_target: honest.r_target,
      q_seize: honest.q_seize,
      r_seize: honest.r_seize,
      q: (badBase * 1n) / 10_000n,
      r: badBase * 1n - ((badBase * 1n) / 10_000n) * 10_000n,
      q_kf: 0n,
      r_kf: 0n,
    });
    assert.equal(await accepts(wasm, str(bad)), false);
  },
);

test(
  "loan refi accepts a collateral value whose LTV product exceeds 2^142",
  { skip, timeout: 180_000 },
  async () => {
    const wasm = compileAbs(join(CIR, "loan_refi/loan_refi.circom"), "refi");
    const C = await loadCrypto();
    const raw = inputsFor("loan_refi", C) as Record<string, bigint | bigint[]>;
    const amount = 1n << 50n;
    const price = 1n << 50n;
    const q = amount * price * 10n ** 18n;
    assert.ok(q * 10000n > 1n << 142n);
    assert.ok(q * 10000n < 1n << 202n);
    raw.collAmt = amount;
    raw.pClaim = price;
    raw.l_dec = 18n;
    raw.c_dec = 0n;
    raw.expo = 0n;
    raw.q_v = q;
    raw.r_v = 0n;
    raw.ltv_bps = 10000n;
    assert.equal(await accepts(wasm, ser(raw) as Record<string, unknown>), true);
  },
);
