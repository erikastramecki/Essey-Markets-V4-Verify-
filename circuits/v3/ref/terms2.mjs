// Reference for circuits/v3/lib/terms2.circom (Z1 D18).

import { DOM, poseidon } from "./z1-domains.mjs";

export async function termsRest({ principal, rateBps, encX, encY, saltT }) {
  const H = await poseidon();
  return H([DOM.TREST, principal, rateBps, H([encX, encY]), saltT]);
}

/** What a keeper rebuilds from the version 2 plaintext: no principal, rate, enc point or salt. */
export async function termsOuter({ owed, maturityS, borrowerPk, lenderPk, hRest }) {
  const H = await poseidon();
  return H([DOM.TERMS, owed, maturityS, borrowerPk, lenderPk, hRest]);
}

export async function terms2(t) {
  const hRest = await termsRest(t);
  return { hRest, terms: await termsOuter({ ...t, hRest }) };
}

/** `loan_settle.circom:164-167`: salt_t = Poseidon3(DOM_TSALT, lockField, ns), so the borrower derives it from ns. */
export async function saltT(field, ns) {
  const H = await poseidon();
  return H([DOM.TSALT, field, ns]);
}
