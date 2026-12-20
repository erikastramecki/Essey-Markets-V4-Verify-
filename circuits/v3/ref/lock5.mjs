// Reference for Lock5 in circuits/v3/lib/lock.circom (Z1 D12, D13).

import { DOM, assertField, assertU64, poseidon } from "./z1-domains.mjs";

/** `loan.move:563` `lock_field`: a loan round's field. A sale bid uses the room's `sale_key` instead. */
export async function lockField(loanKey, round) {
  const H = await poseidon();
  return H([DOM.ROUND, loanKey, round]);
}

export async function lock5({ field, ownerPk, ns, amount, b, unlockS }) {
  assertU64(amount, "amount");
  assertU64(unlockS, "unlock_s");
  for (const [v, what] of [
    [field, "field"],
    [ownerPk, "ownerPk"],
    [ns, "ns"],
    [b, "b"],
  ])
    assertField(v, what);
  const H = await poseidon();
  const lockPk = H([DOM.LOCK, field, ownerPk, H([ns]), unlockS]);
  const lock = H([amount, lockPk, b]);
  return { lockPk, lock, N: H([DOM.LNULL, ns, lock]) };
}

/**
 * An offer's lock blind (freeze ruling R5): the lender's enc point is inside the leaf, so a settle cannot swap it
 * (loan_settle.circom and loan_refi.circom enforce `b === Poseidon3(DOM_LOCKB, ns, Poseidon2(encX, encY))`).
 */
export async function offerBlind(ns, encX, encY) {
  const H = await poseidon();
  return H([DOM.LOCKB, ns, H([encX, encY])]);
}

/** js4's first output (`js4.circom:101-104`) with outPk0 = lockPk and outBlind0 = b is the lock leaf. */
export async function js4Out0(amount, outPk0, outBlind0) {
  const H = await poseidon();
  return H([amount, outPk0, outBlind0]);
}
