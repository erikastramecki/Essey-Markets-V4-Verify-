import assert from "node:assert/strict";
import { before, test } from "node:test";

import { loadCrypto, pkOf } from "../../../../scripts/v3/spikes/crypto.mjs";
import { ZERO_LEAF, spend } from "../../joinsplit/ref.mjs";
import {
  NOW_S,
  PUBLICS,
  U64_MAX,
  loanLockField,
  lock5,
  merkleRoot,
  poolTree,
  reclaimInput,
  reclaimModel,
  treeWith,
} from "../../reclaim/reclaim-ref.mjs";
import { flatOpening } from "../fee-flat.mjs";
import { lock5 as frozenLock5 } from "../lock5.mjs";
import { constantLeaf } from "../pad.mjs";

const F = 100_000n;
const FLAT = (() => {
  const o = flatOpening(F);
  return { bps: o.feeBps, feeMin: o.feeMin, feeMax: o.feeMax };
})();
const EARLY = { unlockS: NOW_S + 15n };

let C;
before(async () => {
  C = await loadCrypto();
});

const model = (o) => reclaimModel(C, reclaimInput(C, o));
const refusal = (input) => {
  const m = reclaimModel(C, input);
  assert.equal(m.ok, false, "the model accepted the input");
  return m.error;
};

test("lock5 here is the frozen Lock5 of ref/lock5.mjs", async () => {
  const o = { field: 5n, ownerPk: 21n, ns: 22n, amount: 1_000_000n, b: 23n, unlockS: NOW_S };
  assert.deepEqual(lock5(C, o), await frozenLock5(o));
});

test("poolTree reaches the root js4's two-note tree reaches, and every path folds back to it", () => {
  const ins = [
    { amount: 5n, sk: 1n, blind: 2n },
    { amount: 6n, sk: 3n, blind: 4n },
  ];
  const s = spend(C, ins);
  const tree = poolTree(C, s.notes);
  assert.equal(tree.root, s.input.root);
  assert.deepEqual(tree.pathOf(0), s.input.inPathElements[0]);
  const leaves = [7n, 8n, 9n, 10n, 11n];
  const five = poolTree(C, leaves);
  for (const i of [0, 3, 4]) assert.equal(merkleRoot(C, leaves[i], BigInt(i), five.pathOf(i)), five.root);
  assert.equal(poolTree(C, [ZERO_LEAF]).root, poolTree(C, []).root);
});

test("an on-time reclaim pays 0 and returns the whole lock; the publics are rootOut, N, nDummy, hCtx, hOut", () => {
  const input = reclaimInput(C, { ...FLAT, amount: 10n * F, unlockS: NOW_S });
  const m = reclaimModel(C, input);
  assert.equal(m.ok, true);
  assert.equal(m.fee, 0n);
  assert.equal(input.outAmt, 10n * F);
  assert.deepEqual(Object.keys(m.row), PUBLICS);
  assert.equal(m.row.rootOut, input.root);
  assert.deepEqual(m.nulls, [m.row.N, m.row.nDummy]);
  assert.equal(m.leaves.length, 4);
});

test("an early reclaim pays exactly the bond F; a lock under 10 F cannot leave early but can on time", () => {
  const early = model({ ...FLAT, ...EARLY, amount: 10n * F });
  assert.equal(early.ok, true);
  assert.equal(early.fee, F);
  const input = reclaimInput(C, { ...FLAT, ...EARLY, amount: 10n * F });
  assert.equal(input.outAmt, 9n * F);
  assert.match(refusal(reclaimInput(C, { ...FLAT, ...EARLY, amount: 10n * F - 1n })), /10% of the base/);
  assert.equal(model({ ...FLAT, unlockS: NOW_S, amount: 1n }).fee, 0n);
});

test("the bond switches at unlock_s: now_s = unlock_s - 1 pays F, now_s = unlock_s pays 0", () => {
  for (const [nowS, fee] of [
    [NOW_S - 1n, F],
    [NOW_S, 0n],
    [NOW_S + 1n, 0n],
  ])
    assert.equal(model({ ...FLAT, nowS, unlockS: NOW_S, amount: 10n * F }).fee, fee);
});

test("an early reclaim that keeps the bond, or pays half, has no witness", () => {
  const input = reclaimInput(C, { ...FLAT, ...EARLY, amount: 10n * F });
  assert.match(refusal({ ...input, outAmt: 10n * F }), /does not balance/);
  assert.match(refusal({ ...input, outAmt: input.outAmt + F / 2n }), /does not balance/);
});

test("a rate-0 config charges nothing early; a live config that is not flat has no early witness", () => {
  assert.equal(model({ bps: 0n, feeMin: F, feeMax: F, ...EARLY }).fee, 0n);
  const rate = { bps: 37n, feeMin: 1n, feeMax: 1_000n };
  assert.match(refusal(reclaimInput(C, { ...rate, ...EARLY })), /fee_min == fee_max/);
  assert.equal(model({ ...rate, unlockS: NOW_S }).ok, true);
});

test("the relayer fee comes out of the refund; one unit more has no witness", () => {
  const input = reclaimInput(C, { amount: 1_000n, relayerFee: 30n });
  assert.equal(input.outAmt, 970n);
  assert.equal(reclaimModel(C, input).ok, true);
  assert.match(refusal({ ...input, outAmt: 971n }), /does not balance/);
  assert.match(refusal({ ...input, relayer_fee: U64_MAX + 1n }), /relayer_fee/);
});

test("a lock opened under another field, owner, unlock_s or amount is not under root", () => {
  const input = reclaimInput(C, { index: 3, others: [1n, 2n, 3n, 4n, 5n] });
  assert.equal(reclaimModel(C, input).ok, true);
  for (const other of [
    { field: input.field + 1n },
    { ownerSk: 999n },
    { unlock_s: input.unlock_s + 15n },
    { amount: input.amount - 1n, base: input.amount - 1n },
    { lockIndex: 2n },
  ])
    assert.match(refusal({ ...input, ...other }), /not under root/);
});

test("an offer lock and a bid lock reclaim with identical hCtx and hOut: nothing tells them apart", () => {
  const same = { ownerSk: 70n, ns: 71n, amount: 500_000n, b: 72n, unlockS: NOW_S, encHash: 77n };
  const offer = model({ ...same, field: loanLockField(C, 0x1234n, 0n) });
  const bid = model({ ...same, field: 0x5a1e0001n });
  assert.equal(offer.ok && bid.ok, true);
  assert.equal(offer.row.hCtx, bid.row.hCtx);
  assert.equal(offer.row.hOut, bid.row.hOut);
  assert.equal(offer.row.nDummy, bid.row.nDummy);
  assert.notEqual(offer.row.N, bid.row.N);
});

test("now_s, the relayer, its fee and the ciphertext hash each move hCtx and nothing else", () => {
  const input = reclaimInput(C, { amount: 1_000n });
  const want = reclaimModel(C, input).row;
  for (const [k, v] of [
    ["now_s", input.now_s - 15n],
    ["relayerField", input.relayerField + 1n],
    ["encHash", input.encHash + 1n],
  ]) {
    const got = reclaimModel(C, { ...input, [k]: v }).row;
    assert.notEqual(got.hCtx, want.hCtx, k);
    assert.deepEqual({ ...got, hCtx: 0n }, { ...want, hCtx: 0n }, k);
  }
  const fee7 = reclaimModel(C, { ...input, relayer_fee: 7n, outAmt: input.outAmt - 7n }).row;
  assert.notEqual(fee7.hCtx, want.hCtx);
});

test("pads and the dummy move with their seeds, and no leaf is the constant Poseidon3(0, 0, 0)", async () => {
  const a = model({});
  const b = model({ padPk0: 91n, padBlind1: 92n, dummySeed: 93n });
  assert.notEqual(a.leaves[2], b.leaves[2]);
  assert.notEqual(a.leaves[3], b.leaves[3]);
  assert.notEqual(a.row.nDummy, b.row.nDummy);
  assert.equal(a.leaves.includes(await constantLeaf()), false);
});

test("the borrower who opened an offer cannot reclaim it: the lock needs the owner's sk, not its pk", () => {
  const input = reclaimInput(C, {});
  const pk = pkOf(C, input.ownerSk);
  assert.match(refusal({ ...input, ownerSk: pk }), /not under root/);
});

test("treeWith puts the leaf at its index and the rest at the pool's zero leaf", () => {
  const t = treeWith(C, 42n, 2, [1n]);
  assert.deepEqual(t.leaves, [1n, ZERO_LEAF, 42n]);
  assert.equal(merkleRoot(C, 42n, t.lockIndex, t.lockPath), t.root);
});
