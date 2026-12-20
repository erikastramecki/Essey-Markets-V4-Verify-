// Reference for circuits/v3/lib/fee_flat.circom (Z1 D5, D6). fee_note and fee_ct are FeeLane's and are not repeated.

import { DOM, assertU64, poseidon } from "./z1-domains.mjs";

export const MAX_FEE_BPS = 1000n;

/** The opening an admin writes with `fee_config::update` once F is fixed: rate flag 1, min = max = F. */
export const flatOpening = (F) => ({ feeBps: 1n, feeMin: F, feeMax: F });

/** The 10% rule read with a flat fee: the smallest principal, refinance principal or sale price. */
export const minBase = (F) => 10n * F;

const noWitness = (error) => ({ ok: false, error });

export function feeFlat({ on, base, feeBps, feeMin, feeMax }) {
  if (on !== 0n && on !== 1n) return noWitness("on is not a bit");
  for (const [v, what] of [
    [base, "base"],
    [feeMin, "fee_min"],
    [feeMax, "fee_max"],
  ])
    assertU64(v, what);
  if (feeBps < 0n || feeBps >= 1n << 14n || feeBps > MAX_FEE_BPS) return noWitness("fee_bps is over the cap");
  const live = on === 1n && feeBps !== 0n;
  if (live && feeMin !== feeMax) return noWitness("a live fee needs fee_min == fee_max");
  const fee = live ? feeMin : 0n;
  if (fee * 10000n > base * MAX_FEE_BPS) return noWitness("the fee is over 10% of the base");
  return { ok: true, fee };
}

/** `fee_lane.circom:141-151`, kept term for term by FeeFlat. */
export async function feeCommit(o) {
  const H = await poseidon();
  return H([DOM.FEE, o.feeBps, o.feeMin, o.feeMax, o.feePk, o.tX, o.tY, o.feeSalt, o.cfgVersion]);
}
