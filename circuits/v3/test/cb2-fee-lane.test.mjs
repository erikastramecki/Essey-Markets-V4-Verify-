import { join } from "node:path";
import { before, describe, test } from "node:test";
import { DOM, loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { BUILD, CIR, compile, expectWitnessFail, witness } from "./kit.mjs";

const U64 = (1n << 64n) - 1n;
const BPS_SCALE = 10_000n;
const TREASURY_SK = 9n;
const EPH = 4n;
const FEE_SALT = 11n;
const CFG_VERSION = 1n;

// The cached witness calculator appends every failure to one message, so only the
// frames after the previous outermost (FeeCheck) frame belong to the latest rejection.
function lastFailure(message) {
  const frames = [...message.matchAll(/Error in template (\w+) line: (\d+)/g)].map((m) => `${m[1]}:${m[2]}`);
  let start = frames.length - 1;
  while (start > 0 && !frames[start - 1].startsWith("FeeCheck")) start--;
  return frames.slice(start).join(" < ");
}

describe("CB-2 FeeLane must-reject", { timeout: 900_000 }, () => {
  let built;
  let C;

  before(async () => {
    built = compile(join(CIR, "lib/test/fee_check.circom"), join(BUILD, "cb2_fee_lane"));
    C = await loadCrypto();
  });

  // `fee` is what the prover claims, never recomputed here. `committed` overrides the
  // fee_commit preimage only; without it the commit matches the private config, so the
  // commit equality is never the constraint that rejects a row.
  function claim({ base, bps, feeMin, feeMax, fee, feePk = C.H([3n]), committed = {} }) {
    const T = C.mul(C.Base8, TREASURY_SK);
    const E = C.mul(C.Base8, EPH);
    const S = C.mul(T.point, EPH);
    const cfg = { bps, feeMin, feeMax, feePk, ...committed };
    return {
      base,
      fee_bps: bps,
      fee_min: feeMin,
      fee_max: feeMax,
      fee_pk: feePk,
      tX: T[0],
      tY: T[1],
      fee_salt: FEE_SALT,
      cfg_version: CFG_VERSION,
      eph: EPH,
      q: (base * bps) / BPS_SCALE,
      r: (base * bps) % BPS_SCALE,
      fee_commit: C.H([
        DOM.FEE,
        cfg.bps,
        cfg.feeMin,
        cfg.feeMax,
        cfg.feePk,
        T[0],
        T[1],
        FEE_SALT,
        CFG_VERSION,
      ]),
      expectedFee: fee,
      expectedNote: C.H([fee, feePk, C.H([DOM.FBLIND, S[0]])]),
      expectedEx: E[0],
      expectedEy: E[1],
      expectedCt: C.add(fee, C.H([DOM.FBLIND, S[0], 1n])),
    };
  }

  // The rejection runs first so a mutant fails on "witness was accepted". The control
  // differs from the bad row in the named field only and must stay provable.
  async function rejectsButAccepts(t, bad, control) {
    const message = await expectWitnessFail(built, claim(bad));
    t.diagnostic(`rejected at ${lastFailure(message)}`);
    await witness(built, claim(control));
  }

  test("FeeLane rejects a 100% fee forced through fee_min", async (t) => {
    const cfg = { base: 1_000_000_000n, bps: 1n, feeMax: U64 };
    await rejectsButAccepts(
      t,
      { ...cfg, feeMin: U64, fee: 1_000_000_000n },
      { ...cfg, feeMin: 100_000_000n, fee: 100_000_000n },
    );
  });

  test("FeeLane rejects a fee one unit over 10% of base", async (t) => {
    const cfg = { base: 1_000_000_000n, bps: 1n, feeMax: U64 };
    await rejectsButAccepts(
      t,
      { ...cfg, feeMin: 100_000_001n, fee: 100_000_001n },
      { ...cfg, feeMin: 100_000_000n, fee: 100_000_000n },
    );
  });

  test("FeeLane rejects a 1001 bps config whose clamped fee is under the rate cap", async (t) => {
    const cfg = { base: 10_000n, feeMin: 5n, feeMax: 100n, fee: 100n };
    await rejectsButAccepts(t, { ...cfg, bps: 1_001n }, { ...cfg, bps: 1_000n });
  });

  test("FeeLane rejects a 1 bps witness whose fee_commit binds a 37 bps config", async (t) => {
    const cfg = { base: 1_000_000n, bps: 1n, feeMin: 1n, feeMax: 50_000n, fee: 100n };
    await rejectsButAccepts(t, { ...cfg, committed: { bps: 37n } }, cfg);
  });

  test("FeeLane rejects a fee note paid to a key the fee_commit does not bind", async (t) => {
    const cfg = { base: 1_000_000n, bps: 37n, feeMin: 1n, feeMax: 50_000n, fee: 3_700n };
    await rejectsButAccepts(t, { ...cfg, feePk: C.H([666n]), committed: { feePk: C.H([3n]) } }, cfg);
  });

  test("FeeLane rejects a non-zero fee under a fee-off config", async (t) => {
    const cfg = { base: 10_000n, bps: 0n, feeMin: 5n, feeMax: 100n };
    await rejectsButAccepts(t, { ...cfg, fee: 5n }, { ...cfg, fee: 0n });
  });

  test("FeeLane rejects fee_min = 2^64", async (t) => {
    const cfg = { base: 1_000_000n, bps: 37n, feeMax: 50_000n, fee: 50_000n };
    await rejectsButAccepts(t, { ...cfg, feeMin: U64 + 1n }, { ...cfg, feeMin: U64 });
  });

  test("FeeLane rejects fee_max = 2^64", async (t) => {
    const cfg = { base: 1_000_000n, bps: 37n, feeMin: 1n, fee: 3_700n };
    await rejectsButAccepts(t, { ...cfg, feeMax: U64 + 1n }, { ...cfg, feeMax: U64 });
  });

  test("FeeLane rejects base = 2^64", async (t) => {
    const cfg = { bps: 37n, feeMin: 1n, feeMax: 50_000n, fee: 50_000n };
    await rejectsButAccepts(t, { ...cfg, base: U64 + 1n }, { ...cfg, base: U64 });
  });
});
