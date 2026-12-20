import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";

import { loadCrypto } from "../../../../scripts/v3/spikes/crypto.mjs";
import { lockOfRound, withOwnEncPoint } from "../../loan_settle/mutants.checks.mjs";
import {
  F,
  FLAT,
  OUTPUTS,
  dummyNull,
  lock5,
  offerBlind,
  loanSettleCase,
  loanSettleCases,
  loanSettleRefusal,
  openDelivery,
  padLeaf,
  terms2,
} from "../../loan_settle/ref.mjs";
import { lock5 as frozenLock5, offerBlind as frozenOfferBlind } from "../lock5.mjs";
import { constantLeaf, dummyNull as frozenDummy, padFromSeed, padLeaf as frozenPad } from "../pad.mjs";
import { terms2 as frozenTerms2, termsOuter } from "../terms2.mjs";
import { CIRCUITS } from "../z1-domains.mjs";

const C = await loadCrypto();
const SRC = readFileSync(join(CIRCUITS, "loan_settle/loan_settle.circom"), "utf8");
const FIXTURES = JSON.parse(readFileSync(join(CIRCUITS, "loan_settle/fixtures.json"), "utf8"));

const wires = (src, comp) =>
  [
    ...src.matchAll(new RegExp(`^ {4}${comp.replace(".", "\\.")}\\.inputs\\[(\\d+)\\] <== ([^;]+);$`, "gm")),
  ].map((m) => m[2]);
const field = (src, comp, name) => src.match(new RegExp(`^ {4}${comp}\\.${name} <== ([^;]+);$`, "m"))?.[1];

test("the circuit's publics are the freeze §3.1 order, all outputs", () => {
  const outs = [...SRC.matchAll(/^ {4}signal output (\w+);$/gm)].map((m) => m[1]);
  assert.deepEqual(outs, OUTPUTS);
  assert.deepEqual(OUTPUTS, ["rootOut", "nLock", "nDummy", "hCtx", "hOut", "hDel"]);
  assert.match(SRC, /^ {4}rootOut <== root;$/m);
  assert.match(SRC, /^ {4}nLock <== lock\.N;$/m);
  assert.match(SRC, /^ {4}nDummy <== dummy\.out;$/m);
  assert.doesNotMatch(SRC, /signal input \w+\[16\]|AuctionCore|Lock4|FeeLane\(\)/);
});

test("each digest hashes the freeze §3.1 fields in order", () => {
  assert.deepEqual(wires(SRC, "hc"), [
    "DOM_A2()",
    "req.out",
    "lf.out",
    "now_s",
    "fee_commit",
    "cfg_version",
    "extHash",
    "relayer_fee",
    "priceH.out",
  ]);
  assert.deepEqual(wires(SRC, "ho"), [
    "DOM_A2O()",
    "terms.terms",
    "pNote.out",
    "lane.fee_note",
    "pad0.out",
    "pad1.out",
  ]);
  assert.deepEqual(wires(SRC, "hd"), [
    "DOM_A2D()",
    "blind.Ex",
    "blind.Ey",
    "ct1",
    "ct2",
    "lane.ephX",
    "lane.ephY",
    "lane.fee_ct",
  ]);
  assert.deepEqual(wires(SRC, "lf"), ["DOM_ROUND()", "loanKey", "0"]);
  assert.deepEqual(wires(SRC, "encH"), ["encX", "encY"]);
  assert.deepEqual(wires(SRC, "blindH"), ["DOM_LOCKB()", "ns", "encH.out"]);
  assert.deepEqual(wires(SRC, "saltT"), ["DOM_TSALT()", "lf.out", "ns"]);
  assert.deepEqual(wires(SRC, "priceH"), ["DOM_PRICE()", "pClaim", "expo", "c_dec", "l_dec", "ltv_bps"]);
  assert.deepEqual(wires(SRC, "req"), [
    "principal",
    "max_rate_bps",
    "term_ms",
    "borrowerPk",
    "coll.note",
    "salt_req",
  ]);
});

test("Lock5, Terms2 and FeeFlat are wired to the posted terms and the lender's lock", () => {
  const want = {
    lock: {
      field: "lf.out",
      ownerPk: "lenderPk",
      ns: "ns",
      amount: "principal",
      b: "b",
      unlock_s: "unlock_s",
    },
    terms: {
      owed: "intr.owed",
      maturity_s: "maturity",
      borrowerPk: "borrowerPk",
      lenderPk: "lenderPk",
      principal: "principal",
      rate_bps: "max_rate_bps",
      encX: "encX",
      encY: "encY",
      salt_t: "saltT.out",
    },
    lane: { on: "1", base: "base" },
    intr: { rate_bps: "max_rate_bps", principal: "principal" },
    ltv: { v: "vat.v", owed: "intr.owed", liq_bps: "ltv_bps" },
    tree: { leaf: "lock.lock", pathIndices: "lockIndex" },
  };
  for (const [comp, fields] of Object.entries(want))
    for (const [name, from] of Object.entries(fields))
      assert.equal(field(SRC, comp, name), from, `${comp}.${name}`);
  for (const line of [
    "b === blindH.out;",
    "tree.root === root;",
    "base === principal;",
    "ltv.over === 0;",
    "relayer_fee === 0;",
  ])
    assert.ok(SRC.includes(`    ${line}\n`), line);
});

test("the sync helpers equal the frozen Step A models", async () => {
  const l = { field: 5n, ownerPk: 6n, ns: 7n, amount: 1_000_000n, b: 8n, unlockS: 1_700_000_015n };
  assert.deepEqual(lock5(C, l), await frozenLock5(l));
  const t = {
    owed: 2n,
    maturityS: 3n,
    borrowerPk: 4n,
    lenderPk: 5n,
    principal: 6n,
    rateBps: 7n,
    encX: 8n,
    encY: 9n,
    saltT: 10n,
  };
  assert.deepEqual(terms2(C, t), await frozenTerms2(t));
  assert.equal(padLeaf(C, 11n, 12n), await frozenPad(11n, 12n));
  assert.equal(dummyNull(C, 13n), await frozenDummy(13n));
  assert.equal(offerBlind(C, 14n, 15n, 16n), await frozenOfferBlind(14n, 15n, 16n));
});

test("ruling R5: the lender's lock fixes the enc point the delivery and terms use", () => {
  const c = loanSettleCase(C);
  assert.equal(c.input.b, offerBlind(C, c.input.ns, c.input.encX, c.input.encY));
  assert.equal(
    loanSettleRefusal(C, withOwnEncPoint(C, c.input)),
    "the lock blind does not bind the enc point",
  );
});

test("every fixture is accepted by the model and fixtures.json is current", () => {
  for (const [name, c] of Object.entries(loanSettleCases(C))) {
    assert.equal(loanSettleRefusal(C, c.input), null, name);
    assert.deepEqual(FIXTURES.cases[name].publics.map(BigInt), c.publics, name);
  }
  assert.deepEqual(FIXTURES.public_order, OUTPUTS);
});

test("the flat fee is F at any principal from 10 F, 0 at rate 0, and no witness under 10 F", () => {
  for (const principal of [10n * F, 1_000_000n, 9_999_999n]) {
    const c = loanSettleCase(C, { ...FLAT, principal, collAmt: 50_000_000n });
    assert.equal(loanSettleRefusal(C, c.input), null);
    assert.equal(c.parts.fee, F);
  }
  assert.equal(loanSettleCase(C, { bps: 0n, feeMin: F, feeMax: F }).parts.fee, 0n);
  assert.match(loanSettleRefusal(C, loanSettleCase(C, { ...FLAT, principal: 10n * F - 1n }).input), /10%/);
  assert.match(
    loanSettleRefusal(C, loanSettleCase(C, { bps: 1n, feeMin: F, feeMax: 2n * F }).input),
    /fee_min/,
  );
});

test("the LTV line is on owed at the claimed price", () => {
  const owed = loanSettleCase(C).parts.owed;
  const line = (collAmt) => loanSettleCase(C, { ltv: 10_000n, collAmt });
  assert.equal(loanSettleRefusal(C, line(owed).input), null);
  assert.equal(loanSettleRefusal(C, line(owed - 1n).input), "over the LTV line");
  assert.ok(owed > 1_000_000n);
  assert.equal(loanSettleRefusal(C, line(1_000_000n).input), "over the LTV line");
  const c = loanSettleCase(C);
  assert.notEqual(loanSettleCase(C, { pClaim: 2n }).publics[3], c.publics[3]);
  assert.equal(loanSettleCase(C, { pClaim: 2n }).publics[4], c.publics[4]);
});

test("only this loan's round-0 lock in the tree settles, at any leaf", () => {
  const c = loanSettleCase(C);
  assert.equal(loanSettleRefusal(C, lockOfRound(C, c, 1n)), "the lock is not in the tree");
  assert.equal(loanSettleRefusal(C, { ...c.input, root: c.input.root + 1n }), "the lock is not in the tree");
  assert.equal(
    loanSettleRefusal(C, { ...c.input, loanKey: c.input.loanKey + 1n }),
    "the lock is not in the tree",
  );
  const deep = loanSettleCase(C, { before: 777 });
  assert.equal(deep.input.lockIndex, 777n);
  assert.equal(loanSettleRefusal(C, deep.input), null);
  assert.equal(deep.publics[1], c.publics[1]);
});

test("two nullifiers and four leaves, all distinct, none the constant leaf, pads from the note path", async () => {
  const seed = Uint8Array.from({ length: 32 }, (_, i) => 40 + i);
  const [a, b] = await Promise.all([padFromSeed(seed, 3), padFromSeed(seed, 4)]);
  const c = loanSettleCase(C, {
    ...FLAT,
    padPk0: a.pk,
    padBlind0: a.blinding,
    padPk1: b.pk,
    padBlind1: b.blinding,
  });
  const leaves = [c.parts.principalNote, c.parts.feeNote, c.parts.pad0, c.parts.pad1];
  assert.deepEqual([c.parts.pad0, c.parts.pad1], [a.leaf, b.leaf]);
  assert.equal(new Set(leaves).size, 4);
  assert.equal(leaves.includes(await constantLeaf()), false);
  assert.notEqual(c.parts.nLock, c.parts.nDummy);
  assert.notEqual(loanSettleCase(C, { dummySeed: 999n }).parts.nDummy, c.parts.nDummy);
});

test("the lender opens the delivery and a keeper rebuilds the terms from hRest", async () => {
  const c = loanSettleCase(C, { offer: { encScalar: 4242n } });
  const p = c.parts;
  assert.deepEqual(openDelivery(C, 4242n, p.E[0], p.E[1], p.ct1, p.ct2), {
    collAmt: c.input.collAmt,
    collBlind: c.input.collBlind,
  });
  const outer = {
    owed: p.owed,
    maturityS: p.maturity,
    borrowerPk: c.input.borrowerPk,
    lenderPk: c.input.lenderPk,
    hRest: p.hRest,
  };
  assert.equal(await termsOuter(outer), p.termsCommit);
});
