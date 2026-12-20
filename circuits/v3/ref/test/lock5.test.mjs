import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";

import { js4Out0, lock5, lockField, offerBlind } from "../lock5.mjs";
import { CIRCUITS, DOM, poseidon } from "../z1-domains.mjs";

test("an offer's blind is Poseidon3(DOM_LOCKB, ns, Poseidon2(encX, encY)) and moves with each coordinate", async () => {
  const H = await poseidon();
  const b = await offerBlind(22n, 31n, 32n);
  assert.equal(b, H([DOM.LOCKB, 22n, H([31n, 32n])]));
  assert.notEqual(await offerBlind(22n, 33n, 32n), b);
  assert.notEqual(await offerBlind(22n, 31n, 33n), b);
  assert.notEqual(await offerBlind(23n, 31n, 32n), b);
});

const base = { ownerPk: 21n, ns: 22n, amount: 1_000_000n, b: 23n, unlockS: 1_796_079_105n };

test("an offer is a transfer: js4 out0 with outPk0 = lockPk and outBlind0 = b is the lock leaf", async () => {
  const field = await lockField(77n, 0n);
  const l = await lock5({ ...base, field });
  assert.equal(await js4Out0(base.amount, l.lockPk, base.b), l.lock);
});

test("the lock nullifier is Poseidon3(DOM_LNULL, ns, lock)", async () => {
  const H = await poseidon();
  const l = await lock5({ ...base, field: 5n });
  assert.equal(l.N, H([DOM.LNULL, base.ns, l.lock]));
});

test("unlock_s, the field and the owner each move the key, the leaf and the nullifier", async () => {
  const a = await lock5({ ...base, field: await lockField(77n, 0n) });
  for (const other of [
    { ...base, field: await lockField(77n, 0n), unlockS: base.unlockS + 15n },
    { ...base, field: await lockField(78n, 0n) },
    { ...base, field: await lockField(77n, 1n) },
    { ...base, field: await lockField(77n, 0n), ownerPk: 99n },
  ]) {
    const b = await lock5(other);
    assert.notEqual(b.lockPk, a.lockPk);
    assert.notEqual(b.lock, a.lock);
    assert.notEqual(b.N, a.N);
  }
});

test("a Lock4 key (Poseidon4, no unlock_s) never equals the Lock5 key", async () => {
  const H = await poseidon();
  const l = await lock5({ ...base, field: 5n, unlockS: 0n });
  assert.notEqual(H([DOM.LOCK, 5n, base.ownerPk, H([base.ns])]), l.lockPk);
});

test("amount and unlock_s are u64", async () => {
  await assert.rejects(lock5({ ...base, field: 5n, amount: 1n << 64n }), /u64/);
  await assert.rejects(lock5({ ...base, field: 5n, unlockS: 1n << 64n }), /u64/);
});

test("Lock5 in lock.circom hashes the key fields in the ref's order", () => {
  const text = readFileSync(join(CIRCUITS, "lib/lock.circom"), "utf8");
  const body = text.slice(text.indexOf("template Lock5"), text.indexOf("template CollLockNote"));
  const pk = [...body.matchAll(/pk\.inputs\[(\d)\] <== ([^;]+);/g)].map((m) => m[2]);
  assert.deepEqual(pk, ["DOM_LOCK()", "field", "ownerPk", "nsH.out", "unlock_s"]);
  assert.match(body, /unlockR\.in <== unlock_s;/);
});
