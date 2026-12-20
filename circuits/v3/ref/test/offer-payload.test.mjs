import assert from "node:assert/strict";
import { test } from "node:test";

import { secp256k1 } from "@noble/curves/secp256k1.js";

import { flatOpening } from "../fee-flat.mjs";
import { js4Out0, lock5, lockField, offerBlind } from "../lock5.mjs";
import {
  ENC_BYTES,
  INFO,
  PAYLOAD_BYTES,
  PLAIN,
  SLOT,
  acceptUnlock,
  fillerEnc,
  joinPayload,
  lockBlind,
  offerEncs,
  offerKeys,
  openBox,
  packAmount,
  packEncPoint,
  packPayload,
  packRecovery,
  readOffer,
  reclaimFee,
  sealBox,
  splitPayload,
  unlockAfter,
  unpackAmount,
  unpackEncPoint,
  unpackRecovery,
} from "../offer-payload.mjs";
import { deriveNoteKey } from "../pad.mjs";
import { DOM, babyjub, poseidon } from "../z1-domains.mjs";

const seed = Uint8Array.from({ length: 32 }, (_, i) => 200 - i);
const keyPair = () => {
  const secret = secp256k1.utils.randomSecretKey();
  return { secret, pub: secp256k1.getPublicKey(secret, true) };
};

async function encPointOf(encSk) {
  const bj = await babyjub();
  const P = bj.mulPointEscalar(bj.Base8, encSk);
  return { x: bj.F.toObject(P[0]), y: bj.F.toObject(P[1]) };
}

async function makeOffer({ index = 9, principal = 1_000_000n, deadlineMs = 1_796_079_087_974n } = {}) {
  const { sk, blinding } = deriveNoteKey(seed, index);
  const k = await offerKeys(sk, blinding);
  const enc = await encPointOf(k.encSk);
  const unlockS = unlockAfter(deadlineMs);
  const field = await lockField(4242n, 0n);
  const payload = packPayload({
    ownerPk: k.ownerPk,
    ns: k.ns,
    aux: await packEncPoint(enc.x, enc.y),
    unlockS,
  });
  const recovery = packRecovery({ amount: principal, field, unlockS, index: BigInt(index) });
  return { k, enc, unlockS, field, payload, recovery, principal, deadlineMs };
}

test("the payload fits two slots and the recovery fills one exactly", () => {
  assert.equal(PLAIN, 55);
  assert.equal(PAYLOAD_BYTES, 104);
  assert.ok(PAYLOAD_BYTES <= 2 * PLAIN);
  const r = packRecovery({ amount: 1n, field: 2n, unlockS: 3n, index: (1n << 53n) - 1n });
  assert.equal(r.length, PLAIN);
  assert.deepEqual(unpackRecovery(r), { amount: 1n, field: 2n, unlockS: 3n, index: (1n << 53n) - 1n });
});

test("the borrower opens slots 0 and 2, rebuilds the lock, and it is the transfer's out0", async () => {
  const o = await makeOffer();
  const borrower = keyPair();
  const lender = keyPair();
  const encs = offerEncs({
    payload: o.payload,
    changeEnc: fillerEnc(),
    recovery: o.recovery,
    counterpartyPub: borrower.pub,
    ownPub: lender.pub,
  });
  const got = readOffer(encs, borrower.secret);
  assert.equal(got.ownerPk, o.k.ownerPk);
  assert.equal(got.ns, o.k.ns);
  assert.equal(got.unlockS, o.unlockS);
  const enc = await unpackEncPoint(got.aux);
  assert.deepEqual(enc, o.enc);
  const opened = await lock5({
    field: o.field,
    ownerPk: got.ownerPk,
    ns: got.ns,
    amount: o.principal,
    b: await offerBlind(got.ns, enc.x, enc.y),
    unlockS: got.unlockS,
  });
  const sent = await lock5({
    field: o.field,
    ownerPk: o.k.ownerPk,
    ns: o.k.ns,
    amount: o.principal,
    b: o.k.b,
    unlockS: o.unlockS,
  });
  assert.equal(opened.lock, await js4Out0(o.principal, sent.lockPk, o.k.b));
});

test("only the owner opens the recovery box; only the borrower opens the payload; the note scanner opens none", async () => {
  const o = await makeOffer();
  const [borrower, lender, stranger] = [keyPair(), keyPair(), keyPair()];
  const encs = offerEncs({
    payload: o.payload,
    changeEnc: fillerEnc(),
    recovery: o.recovery,
    counterpartyPub: borrower.pub,
    ownPub: lender.pub,
  });
  assert.deepEqual(unpackRecovery(openBox(encs[SLOT.recovery], lender.secret, INFO.lockRec)), {
    amount: o.principal,
    field: o.field,
    unlockS: o.unlockS,
    index: 9n,
  });
  assert.equal(openBox(encs[SLOT.recovery], borrower.secret, INFO.lockRec), null);
  assert.equal(readOffer(encs, lender.secret), null);
  assert.equal(readOffer(encs, stranger.secret), null);
  for (const i of [SLOT.partA, SLOT.partB, SLOT.recovery])
    for (const who of [borrower, lender]) assert.equal(openBox(encs[i], who.secret, INFO.noteV1), null);
});

test("every offer ciphertext has a transfer filler's shape: 128 bytes from a fresh valid point", async () => {
  const o = await makeOffer();
  const encs = offerEncs({
    payload: o.payload,
    changeEnc: fillerEnc(),
    recovery: o.recovery,
    counterpartyPub: keyPair().pub,
    ownPub: keyPair().pub,
  });
  const heads = new Set();
  for (const e of [...encs, fillerEnc()]) {
    assert.equal(e.length, ENC_BYTES);
    secp256k1.Point.fromBytes(e.subarray(0, 33));
    heads.add(Buffer.from(e.subarray(0, 33)).toString("hex"));
  }
  assert.equal(heads.size, 5);
});

test("a part B with a non-zero tail, or a swapped part, does not join", async () => {
  const o = await makeOffer();
  const [a, b] = splitPayload(o.payload);
  const bad = Uint8Array.from(b);
  bad[PLAIN - 1] = 1;
  assert.equal(joinPayload(a, bad), null);
  assert.deepEqual(joinPayload(a, b), o.payload);
  const borrower = keyPair();
  const swapped = [
    sealBox(b, borrower.pub, INFO.offer),
    fillerEnc(),
    sealBox(a, borrower.pub, INFO.offer),
    fillerEnc(),
  ];
  assert.equal(readOffer(swapped, borrower.secret), null);
});

test("offer keys are fresh per note index and come back from the seed (conditions 2 and 3)", async () => {
  const at = async (i) => {
    const { sk, blinding } = deriveNoteKey(seed, i);
    return offerKeys(sk, blinding);
  };
  const [a, b, again] = [await at(9), await at(10), await at(9)];
  for (const f of ["ownerPk", "ns", "b", "encSk"]) assert.notEqual(a[f], b[f], f);
  assert.deepEqual(again, a);
  assert.deepEqual(a.enc, await encPointOf(a.encSk));
  assert.equal(a.b, await offerBlind(a.ns, a.enc.x, a.enc.y));
});

test("ruling R5: an offer's blind binds ns and the enc point, a bid's binds ns alone", async () => {
  const H = await poseidon();
  const o = await makeOffer();
  assert.equal(o.k.b, H([DOM.LOCKB, o.k.ns, H([o.enc.x, o.enc.y])]));
  assert.equal(await lockBlind(o.k.ns), H([DOM.LOCKB, o.k.ns]));
  assert.notEqual(o.k.b, await lockBlind(o.k.ns));
});

test("the lock blind binds the lender's enc point (ruling R5): another point gives another leaf", async () => {
  const o = await makeOffer();
  const other = await encPointOf(o.k.encSk + 1n);
  const swapped = await offerBlind(o.k.ns, other.x, other.y);
  assert.notEqual(swapped, o.k.b);
  const at = (b) =>
    lock5({ field: o.field, ownerPk: o.k.ownerPk, ns: o.k.ns, amount: o.principal, b, unlockS: o.unlockS });
  assert.notEqual((await at(swapped)).lock, (await at(o.k.b)).lock);
});

test("a bid's aux carries its amount", () => {
  const aux = packAmount(1_234_567n);
  assert.equal(unpackAmount(aux), 1_234_567n);
  const bad = Uint8Array.from(aux);
  bad[0] = 1;
  assert.equal(unpackAmount(bad), null);
});

test("the time lock: unlock on the grid strictly after the deadline, accepted; at the deadline, refused", () => {
  const d = 1_796_079_087_974n;
  const u = unlockAfter(d);
  assert.equal(u % 15n, 0n);
  assert.ok(u * 1000n > d && (u - 15n) * 1000n <= d);
  assert.equal(acceptUnlock(u, d), true);
  assert.equal(acceptUnlock(1_796_079_090n, 1_796_079_090_000n), false);
  assert.equal(acceptUnlock(unlockAfter(1_796_079_090_000n), 1_796_079_090_000n), true);
});

test("reclaim pays the bond F before unlock_s and nothing from unlock_s on; a lock under 10 F cannot leave early", () => {
  const F = 100_000n;
  const opening = flatOpening(F);
  assert.deepEqual(reclaimFee({ nowS: 99n, unlockS: 100n, amount: 10n * F, opening }), { ok: true, fee: F });
  assert.deepEqual(reclaimFee({ nowS: 100n, unlockS: 100n, amount: 10n * F, opening }), {
    ok: true,
    fee: 0n,
  });
  assert.equal(reclaimFee({ nowS: 99n, unlockS: 100n, amount: 10n * F - 1n, opening }).ok, false);
  assert.deepEqual(reclaimFee({ nowS: 100n, unlockS: 100n, amount: 1n, opening }), { ok: true, fee: 0n });
});
