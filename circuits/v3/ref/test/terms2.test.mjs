import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";

import { saltT, terms2, termsOuter, termsRest } from "../terms2.mjs";
import { CIRCUITS, DOM, poseidon } from "../z1-domains.mjs";

const t = {
  owed: 1_050_000n,
  maturityS: 1_800_000_000n,
  borrowerPk: 31n,
  lenderPk: 32n,
  principal: 1_000_000n,
  rateBps: 500n,
  encX: 33n,
  encY: 34n,
  saltT: 35n,
};

test("a keeper rebuilds the terms from hRest and the outer fields alone", async () => {
  const { hRest, terms } = await terms2(t);
  const keeper = {
    owed: t.owed,
    maturityS: t.maturityS,
    borrowerPk: t.borrowerPk,
    lenderPk: t.lenderPk,
    hRest,
  };
  assert.equal(await termsOuter(keeper), terms);
});

test("each hidden field moves hRest and so the terms", async () => {
  const a = await terms2(t);
  for (const k of ["principal", "rateBps", "encX", "encY", "saltT"]) {
    const b = await terms2({ ...t, [k]: t[k] + 1n });
    assert.notEqual(b.hRest, a.hRest, k);
    assert.notEqual(b.terms, a.terms, k);
  }
});

test("the two hashes are tagged Poseidon5 and Poseidon6", async () => {
  const H = await poseidon();
  const hRest = H([DOM.TREST, t.principal, t.rateBps, H([t.encX, t.encY]), t.saltT]);
  assert.equal(await termsRest(t), hRest);
  assert.equal((await terms2(t)).terms, H([DOM.TERMS, t.owed, t.maturityS, t.borrowerPk, t.lenderPk, hRest]));
  assert.equal(await saltT(5n, 6n), H([DOM.TSALT, 5n, 6n]));
});

test("terms2.circom hashes in the ref's order", () => {
  const text = readFileSync(join(CIRCUITS, "lib/terms2.circom"), "utf8");
  const ins = (tpl) => {
    const body = text.slice(text.indexOf(`template ${tpl}`));
    return [...body.slice(0, body.indexOf("\n}")).matchAll(/ h\.inputs\[(\d)\] <== ([^;]+);/g)].map(
      (m) => m[2],
    );
  };
  assert.deepEqual(ins("TermsRest"), ["DOM_TREST()", "principal", "rate_bps", "encH.out", "salt_t"]);
  assert.deepEqual(ins("TermsOuter"), [
    "DOM_TERMS()",
    "owed",
    "maturity_s",
    "borrowerPk",
    "lenderPk",
    "hRest",
  ]);
});
