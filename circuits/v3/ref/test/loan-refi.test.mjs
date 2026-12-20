import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";

import { loadCrypto } from "../../../../scripts/v3/spikes/crypto.mjs";
import {
  OUTPUTS,
  loanRefiCase,
  loanRefiCases,
  loanRefiRefusal,
  payoffNoteFor,
  termsOldOf,
} from "../../loan_refi/ref.mjs";
import { lockOfRound, withOwnEncPoint } from "../../loan_settle/mutants.checks.mjs";
import { F, FLAT } from "../../loan_settle/ref.mjs";
import { constantLeaf } from "../pad.mjs";
import { terms2 as frozenTerms2 } from "../terms2.mjs";
import { CIRCUITS } from "../z1-domains.mjs";

const C = await loadCrypto();
const SRC = readFileSync(join(CIRCUITS, "loan_refi/loan_refi.circom"), "utf8");
const FIXTURES = JSON.parse(readFileSync(join(CIRCUITS, "loan_refi/fixtures.json"), "utf8"));

const wires = (comp) =>
  [...SRC.matchAll(new RegExp(`^ {4}${comp}\\.inputs\\[(\\d+)\\] <== ([^;]+);$`, "gm"))].map((m) => m[2]);
const field = (comp, name) => SRC.match(new RegExp(`^ {4}${comp}\\.${name} <== ([^;]+);$`, "m"))?.[1];

test("the circuit's publics are the freeze §3.2 order, all outputs", () => {
  const outs = [...SRC.matchAll(/^ {4}signal output (\w+);$/gm)].map((m) => m[1]);
  assert.deepEqual(outs, OUTPUTS);
  assert.deepEqual(OUTPUTS, ["rootOut", "nLock", "nDummy", "hCtx", "hOut", "hDel", "hOld"]);
  assert.doesNotMatch(SRC, /signal input \w+\[16\]|AuctionCore|Lock4|FeeLane\(\)|actMask/);
});

test("each digest hashes the freeze §3.2 fields in order", () => {
  assert.deepEqual(wires("hc"), [
    "DOM_A6()",
    "req.out",
    "lf.out",
    "now_s",
    "fee_commit",
    "cfg_version",
    "extHash",
    "relayer_fee",
  ]);
  assert.deepEqual(wires("ho"), [
    "DOM_A6O()",
    "terms.terms",
    "bNote.out",
    "lane.fee_note",
    "payNote.out",
    "pad.out",
  ]);
  assert.deepEqual(wires("hd"), [
    "DOM_A6D()",
    "blind.Ex",
    "blind.Ey",
    "ct1",
    "ct2",
    "lane.ephX",
    "lane.ephY",
    "lane.fee_ct",
    "payoff.Ex",
    "payoff.Ey",
  ]);
  assert.deepEqual(wires("hold"), ["DOM_A6P()", "termsOld.terms", "coll.note", "priceH.out"]);
  assert.deepEqual(wires("lf"), ["DOM_ROUND()", "loanKey", "round"]);
  assert.deepEqual(wires("encH"), ["encX", "encY"]);
  assert.deepEqual(wires("blindH"), ["DOM_LOCKB()", "ns", "encH.out"]);
});

test("old and new terms are both Terms2; the lock, fee and line are wired as settle's", () => {
  const want = {
    termsOld: {
      owed: "owedOld",
      maturity_s: "maturityOld",
      borrowerPk: "borrowerPk",
      lenderPk: "lenderPkOld",
      principal: "principalOld",
      rate_bps: "rateOld",
      encX: "encXOld",
      encY: "encYOld",
      salt_t: "saltOld",
    },
    terms: { rate_bps: "max_rate_bps", lenderPk: "lenderPk", owed: "intr.owed" },
    lock: { field: "lf.out", amount: "principal", unlock_s: "unlock_s" },
    lane: { on: "1" },
    ltv: { owed: "intr.owed" },
    payNote: { amount: "owedOld", pk: "lenderPkOld" },
  };
  for (const [comp, fields] of Object.entries(want))
    for (const [name, from] of Object.entries(fields))
      assert.equal(field(comp, name), from, `${comp}.${name}`);
  for (const line of [
    "roundZ.out === 0;",
    "b === blindH.out;",
    "tree.root === root;",
    "base === principal;",
    "ltv.over === 0;",
  ])
    assert.ok(SRC.includes(`    ${line}\n`), line);
});

test("the old terms are the frozen Terms2 of the old opening", async () => {
  const c = loanRefiCase(C);
  const i = c.input;
  const frozen = await frozenTerms2({
    owed: i.owedOld,
    maturityS: i.maturityOld,
    borrowerPk: i.borrowerPk,
    lenderPk: i.lenderPkOld,
    principal: i.principalOld,
    rateBps: i.rateOld,
    encX: i.encXOld,
    encY: i.encYOld,
    saltT: i.saltOld,
  });
  assert.equal(termsOldOf(C, i), frozen.terms);
});

test("every fixture is accepted by the model and fixtures.json is current", () => {
  for (const [name, c] of Object.entries(loanRefiCases(C))) {
    assert.equal(loanRefiRefusal(C, c.input), null, name);
    assert.deepEqual(FIXTURES.cases[name].publics.map(BigInt), c.publics, name);
  }
});

test("the flat fee, the payoff and the rest add up to the new principal", () => {
  const c = loanRefiCase(C, FLAT);
  assert.equal(c.parts.fee, F);
  assert.equal(c.input.owedOld + c.parts.fee + c.parts.rest, c.input.principal);
  const tight = loanRefiCase(C, { ...FLAT, owedOld: c.input.principal - F });
  assert.equal(tight.parts.rest, 0n);
  assert.equal(loanRefiRefusal(C, tight.input), null);
  assert.equal(
    loanRefiRefusal(C, loanRefiCase(C, { ...FLAT, owedOld: c.input.principal - F + 1n }).input),
    "the payoff and the fee exceed the principal",
  );
});

test("round 0, another round's lock, a lock outside the tree and a debt over the line have no witness", () => {
  const c = loanRefiCase(C);
  assert.equal(loanRefiRefusal(C, loanRefiCase(C, { round: 0n }).input), "round 0 is not a refinance");
  assert.equal(loanRefiRefusal(C, lockOfRound(C, c, 0n)), "the lock is not in the tree");
  assert.equal(loanRefiRefusal(C, lockOfRound(C, c, 2n)), "the lock is not in the tree");
  assert.equal(loanRefiRefusal(C, { ...c.input, root: 1n }), "the lock is not in the tree");
  assert.equal(loanRefiRefusal(C, withOwnEncPoint(C, c.input)), "the lock blind does not bind the enc point");
  const owed = c.parts.owed;
  assert.equal(loanRefiRefusal(C, loanRefiCase(C, { ltv: 10_000n, collAmt: owed }).input), null);
  assert.equal(
    loanRefiRefusal(C, loanRefiCase(C, { ltv: 10_000n, collAmt: owed - 1n }).input),
    "over the LTV line",
  );
});

test("one dummy nullifier beside the lock's, four distinct leaves, the old lender opens its payoff", async () => {
  const c = loanRefiCase(C, FLAT);
  const p = c.parts;
  const leaves = [p.borrowerNote, p.feeNote, p.payoffNote, p.pad];
  assert.equal(new Set(leaves).size, 4);
  assert.equal(leaves.includes(await constantLeaf()), false);
  assert.notEqual(p.nLock, p.nDummy);
  const opened = payoffNoteFor(C, 8n, p.payoffE[0], p.payoffE[1], c.input.owedOld, c.input.lenderPkOld);
  assert.equal(opened, p.payoffNote);
});
