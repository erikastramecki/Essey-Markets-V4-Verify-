// Reference for circuits/v3/deposit/deposit.circom and pool.move h_ctx_dep.

import { DOM, feeBundle } from "../../../scripts/v3/spikes/crypto.mjs";

export const PUBLIC_ORDER = ["note", "fee_note", "hCtx"];

// faucet = true is pool.move dep_fee_base(true, value): base 0 (E-21).
export function depCase(C, { value, pk, blind, faucet = false, base, fee: feeSpec = {} }) {
  const feeBase = base ?? (faucet ? 0n : value);
  const fee = feeBundle(C, { base: feeBase, ...feeSpec });
  const note = C.H([value - fee.fee, pk, blind]);
  const hCtx = C.H([DOM.DEP, value, feeBase, fee.fee_commit, fee.ephX, fee.ephY, fee.fee_ct, fee.cfg]);
  return {
    input: { value, pk, blind, ...fee.inputs },
    publics: [note, fee.fee_note, hCtx],
    move: {
      value,
      base: feeBase,
      is_faucet: faucet,
      eph_x: fee.ephX,
      eph_y: fee.ephY,
      fee_ct: fee.fee_ct,
      fee_commit: fee.fee_commit,
      cfg_version: fee.cfg,
    },
    fee: fee.fee,
  };
}

const NOTE = { value: 1_000_000n, pk: 31n, blind: 32n };
const WIDE = 1_000_000_000n;

export const DEP_SPECS = {
  deposit_fee0: { ...NOTE },
  deposit_bps100: { ...NOTE, fee: { bps: 100n, feeMin: 0n, feeMax: WIDE } },
  deposit_cap_bps1000: { ...NOTE, fee: { bps: 1000n, feeMin: 0n, feeMax: WIDE } },
  deposit_clamp_min: { ...NOTE, fee: { bps: 100n, feeMin: 50_000n, feeMax: WIDE } },
  deposit_clamp_max: { ...NOTE, fee: { bps: 100n, feeMin: 0n, feeMax: 300n } },
  deposit_u64_max: { ...NOTE, value: (1n << 64n) - 1n },
  faucet_bps100_base0: { ...NOTE, faucet: true, fee: { bps: 100n, feeMin: 0n, feeMax: WIDE } },
};

export const DEP_FEES = {
  deposit_fee0: 0n,
  deposit_bps100: 10_000n,
  deposit_cap_bps1000: 100_000n,
  deposit_clamp_min: 50_000n,
  deposit_clamp_max: 300n,
  deposit_u64_max: 0n,
  faucet_bps100_base0: 0n,
};

export function depCases(C) {
  const cases = {};
  for (const [name, spec] of Object.entries(DEP_SPECS)) cases[name] = depCase(C, spec);
  return cases;
}
