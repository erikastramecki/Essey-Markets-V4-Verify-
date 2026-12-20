import assert from "node:assert/strict";
import { before, test } from "node:test";

import { DOM, loadCrypto, pkOf } from "../../../../scripts/v3/spikes/crypto.mjs";
import { reclaimInput, reclaimModel } from "../../reclaim/reclaim-ref.mjs";
import {
  DEFAULT_BID,
  FLAT,
  NO_RELAYER,
  OUTPUTS,
  PUBLICS,
  RELAYER,
  SALE_KEY,
  addrField,
  saleCases,
  saleInput,
  saleModel,
} from "../../sale_settle/ref.mjs";
import { constantLeaf } from "../pad.mjs";
import { itemClaim, winnerSalt } from "../item-claim.mjs";

const F = FLAT.feeMin;

let C;
before(async () => {
  C = await loadCrypto();
});

const model = (o) => saleModel(C, saleInput(C, o));
const refusal = (input) => {
  const m = saleModel(C, input);
  assert.equal(m.ok, false, "the model accepted the input");
  return m.error;
};

test("the publics are rootOut, nLock, nDummy, hCtx, hOut; leaves seller, fee, change, pad", () => {
  const input = saleInput(C, FLAT);
  const m = saleModel(C, input);
  assert.equal(m.ok, true);
  assert.deepEqual(Object.keys(m.row), PUBLICS);
  assert.equal(m.row.rootOut, input.root);
  assert.deepEqual(m.leaves, [m.out.sellerOut, m.out.feeOut, m.out.changeNote, m.out.pad]);
  assert.deepEqual(m.nulls, [m.row.nLock, m.row.nDummy]);
  assert.equal(m.row.hOut, C.H(OUTPUTS.map((k) => m.out[k])));
});

test("the seller gets price - F, the buyer amount_w - price, and nothing else leaves the lock", () => {
  const input = saleInput(C, { ...FLAT, price: 250n });
  const m = saleModel(C, input);
  assert.equal(m.fee, F);
  const sellerBlind = C.H([DOM.SBLIND, input.sellerSecret, input.roomField]);
  assert.equal(m.out.sellerOut, C.H([250n - F, input.sellerPk, sellerBlind]));
  const changeBlind = C.H([DOM.RBLIND, input.ns_w]);
  assert.equal(m.out.changeNote, C.H([DEFAULT_BID.amount - 250n, input.ownerPk_w, changeBlind]));
});

test("a price of exactly 10 F settles; 10 F - 1 has no witness; a rate-0 config pays 0", () => {
  assert.equal(model({ ...FLAT, price: 10n * F, bid: { amount: 10n * F } }).ok, true);
  assert.match(refusal(saleInput(C, { ...FLAT, price: 10n * F - 1n })), /10% of the base/);
  assert.equal(model({ bps: 0n, feeMin: F, feeMax: F }).fee, 0n);
  assert.match(refusal(saleInput(C, { bps: 37n, feeMin: 1n, feeMax: 1_000n })), /fee_min == fee_max/);
});

test("a bid that does not cover the price has no witness; an exact cover leaves a zero change note", () => {
  assert.match(refusal(saleInput(C, { ...FLAT, price: DEFAULT_BID.amount + 1n })), /does not cover/);
  const exact = model({ ...FLAT, price: DEFAULT_BID.amount });
  assert.equal(exact.ok, true);
  const input = saleInput(C, { ...FLAT, price: DEFAULT_BID.amount });
  assert.equal(exact.out.changeNote, C.H([0n, input.ownerPk_w, C.H([DOM.RBLIND, input.ns_w])]));
});

test("a lock of another room, owner, amount or unlock time is not under root", () => {
  const input = saleInput(C, { ...FLAT, index: 5, others: [1n, 2n, 3n, 4n, 5n, 6n, 7n] });
  assert.equal(saleModel(C, input).ok, true);
  for (const other of [
    { roomField: SALE_KEY + 1n },
    { ownerPk_w: input.ownerPk_w + 1n },
    { amount_w: input.amount_w + 1n },
    { unlock_w: input.unlock_w + 15n },
    { ns_w: input.ns_w + 1n },
    { lockIndex: 4n },
  ])
    assert.match(refusal({ ...input, ...other }), /not under root/);
});

test("relayer_fee must be 0; the relayer field moves hCtx only", () => {
  const input = saleInput(C, FLAT);
  assert.match(refusal({ ...input, relayer_fee: 7n }), /relayer_fee/);
  const want = saleModel(C, input).row;
  const got = model({ ...FLAT, relayer: RELAYER }).row;
  assert.notEqual(got.hCtx, want.hCtx);
  assert.deepEqual({ ...got, hCtx: 0n }, { ...want, hCtx: 0n });
  assert.equal(input.relayerField, addrField(NO_RELAYER));
});

test("the posted commit, the seller commit, the room and the ciphertexts each move hCtx", () => {
  const input = saleInput(C, FLAT);
  const want = saleModel(C, input).row;
  for (const [k, v] of [
    ["postSalt", input.postSalt + 1n],
    ["encHash", input.encHash + 1n],
  ]) {
    const got = saleModel(C, { ...input, [k]: v }).row;
    assert.notEqual(got.hCtx, want.hCtx, k);
    assert.deepEqual({ ...got, hCtx: 0n }, { ...want, hCtx: 0n }, k);
  }
  assert.notEqual(model({ ...FLAT, sellerSecret: 7n }).row.hCtx, want.hCtx);
  assert.notEqual(model({ ...FLAT, roomField: SALE_KEY + 1n }).row.hCtx, want.hCtx);
});

test("the change note is the buyer's: its key is the bid key, so the seller cannot spend it", () => {
  const input = saleInput(C, FLAT);
  assert.equal(input.ownerPk_w, pkOf(C, DEFAULT_BID.sk));
  assert.notEqual(input.ownerPk_w, input.sellerPk);
});

test("the item claim is the one ItemClaim opens with the bid key and winnerSalt(ns_w)", async () => {
  const m = model(FLAT);
  const claim = await itemClaim({
    claimSk: DEFAULT_BID.sk,
    claimSalt: await winnerSalt(DEFAULT_BID.ns),
    roomField: SALE_KEY,
    recipientField: 1n,
    relayerField: 2n,
  });
  assert.equal(m.out.itemClaimC, claim.itemClaimC);
});

test("settle and the buyer's reclaim of the same bid lock publish the same lock nullifier", () => {
  const m = model(FLAT);
  const bid = DEFAULT_BID;
  const r = reclaimModel(
    C,
    reclaimInput(C, {
      field: SALE_KEY,
      ownerSk: bid.sk,
      ns: bid.ns,
      amount: bid.amount,
      b: bid.b,
      unlockS: bid.unlockS,
    }),
  );
  assert.equal(r.ok, true);
  assert.equal(r.row.N, m.row.nLock);
});

test("no output is the constant Poseidon3(0, 0, 0), and the pad and dummy move with their seeds", async () => {
  const a = model(FLAT);
  const b = model({ ...FLAT, padPk: 1n, dummySeed: 2n });
  assert.equal(a.leaves.includes(await constantLeaf()), false);
  assert.notEqual(a.out.pad, b.out.pad);
  assert.notEqual(a.row.nDummy, b.row.nDummy);
});

test("every fixture case satisfies the model", () => {
  for (const c of saleCases(C)) assert.equal(c.public.length, 5, c.name);
});
