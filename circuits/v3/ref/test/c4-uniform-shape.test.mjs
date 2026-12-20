// coll_lock (padded, coordinator ruling Q1) and reclaim_coll against the Z1 freeze rows (§3.7, §7 item 2):
// 2 nullifiers, 4 leaves, publics in order, digests term for term. No compile.

import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";

import { DOM, loadCrypto } from "../../../../scripts/v3/spikes/crypto.mjs";
import { COLL_LOCK } from "../../coll_lock/mutants.mjs";
import { PUBLIC_ORDER as CL_ORDER, collLockCase, collLockOut } from "../../coll_lock/ref.mjs";
import { fixtureDoc } from "../../joinsplit/harness.mjs";
import { listErrors, mutated } from "../../joinsplit/mutants.run.mjs";
import {
  KIND,
  KIT_ENCS,
  PUBLIC_ORDER as RC_ORDER,
  reclaimCollCase,
  reclaimCollCases,
} from "../../reclaim_coll/ref.mjs";
import { constantLeaf, dummyNull, padFromSeed, padLeaf } from "../pad.mjs";
import { CIRCUITS } from "../z1-domains.mjs";

const C = await loadCrypto();
const read = (file) => readFileSync(join(CIRCUITS, file), "utf8");
const termsOf = (src, component) =>
  [...src.matchAll(new RegExp(`${component}\\.inputs\\[(\\d+)\\] <== ([\\w.]+(?:\\(\\))?);`, "g"))].map(
    (m) => m[2],
  );
const outputsOf = (src) => [...src.matchAll(/^ {4}signal output (\w+);/gm)].map((m) => m[1]);
const seed = Uint8Array.from({ length: 32 }, (_, i) => i + 1);

test("coll_lock publics: lock, hOut, hCtx, root, n0, n1; hOut folds change, fee note and two pads", () => {
  assert.deepEqual(CL_ORDER, ["lock", "hOut", "hCtx", "root", "n0", "n1"]);
  const src = read("coll_lock/coll_lock.circom");
  assert.deepEqual(outputsOf(src), ["lock", "hOut", "hCtx"]);
  assert.match(src, /component main \{public \[root, n0, n1\]\} = CollLock\(20\);/);
  assert.deepEqual(termsOf(src, "ho"), ["DOM_CL()", "change", "fee_note", "pad0.out", "pad1.out"]);
  assert.deepEqual(termsOf(src, "hc"), [
    "DOM_CL()",
    "loanKey",
    "fee_commit",
    "lane.ephX",
    "lane.ephY",
    "lane.fee_ct",
    "extHash",
    "relayer_fee",
  ]);
  const c = collLockCase(C);
  const { change, fee_note: feeNote, pad0, pad1 } = c.leaves;
  assert.equal(c.row.hOut, C.H([DOM.CL, change, feeNote, pad0, pad1]));
  assert.equal(collLockOut(C, c.leaves), c.row.hOut);
  assert.deepEqual(c.publics.slice(4), c.nullifiers);
  assert.equal(c.publics.length, 6);
});

test("reclaim_coll publics: lock, N, nDummy, loanKeyPub, hOut, hCtx, with the freeze digests", () => {
  assert.deepEqual(RC_ORDER, ["lock", "N", "nDummy", "loanKeyPub", "hOut", "hCtx"]);
  const src = read("reclaim_coll/reclaim_coll.circom");
  assert.deepEqual(outputsOf(src), RC_ORDER);
  assert.deepEqual(termsOf(src, "ho"), ["KIND()", "outN.out", "lane.fee_note", "pad0.out", "pad1.out"]);
  assert.deepEqual(termsOf(src, "hc"), [
    "KIND()",
    "loan_key",
    "fee_commit",
    "lane.ephX",
    "lane.ephY",
    "lane.fee_ct",
    "relayerField",
    "relayer_fee",
    "encHash",
  ]);
  const c = reclaimCollCase(C);
  const m = c.move;
  assert.equal(c.row.hOut, C.H([17n, m.outNote, m.fee_note, m.pad0, m.pad1]));
  assert.equal(
    c.row.hCtx,
    C.H([17n, m.loanKey, m.fee_commit, m.ephX, m.ephY, m.fee_ct, m.relayerField, m.relayer_fee, m.encHash]),
  );
  assert.equal(KIT_ENCS.length, 4);
});

test("pads and dummies are step A's PadLeaf and DummyNull (ref/pad.mjs)", async () => {
  const cl = collLockCase(C);
  assert.equal(cl.leaves.pad0, await padLeaf(cl.input.padPk0, cl.input.padBlind0));
  assert.equal(cl.leaves.pad1, await padLeaf(cl.input.padPk1, cl.input.padBlind1));
  const rc = reclaimCollCase(C);
  assert.equal(rc.move.pad0, await padLeaf(rc.input.padPk0, rc.input.padBlind0));
  assert.equal(rc.row.nDummy, await dummyNull(rc.input.dummySeed));
});

test("pads drawn from the note path: fresh leaves per proof, none the constant leaf", async () => {
  const [p0, p1, p2, p3] = await Promise.all([0, 1, 2, 3].map((i) => padFromSeed(seed, i)));
  const pads = (a, b) => ({ padPk0: a.pk, padBlind0: a.blinding, padPk1: b.pk, padBlind1: b.blinding });
  const first = collLockCase(C, pads(p0, p1));
  const second = collLockCase(C, pads(p2, p3));
  assert.equal(first.row.lock, second.row.lock);
  assert.notEqual(first.row.hOut, second.row.hOut);
  const exits = [
    reclaimCollCase(C, { ...pads(p0, p1), dummySeed: 5n }),
    reclaimCollCase(C, { ...pads(p2, p3), dummySeed: 6n }),
  ];
  assert.equal(exits[0].row.N, exits[1].row.N);
  assert.notEqual(exits[0].row.nDummy, exits[1].row.nDummy);
  const zero = await constantLeaf();
  const leaves = [
    ...Object.values(first.leaves),
    ...Object.values(second.leaves),
    ...exits.flatMap((e) => [e.move.outNote, e.move.fee_note, e.move.pad0, e.move.pad1]),
  ];
  assert.equal(leaves.length, 16);
  assert.ok(!leaves.includes(zero));
});

test("the committed reclaim_coll fixtures are what gen-fixtures.mjs prints", () => {
  const committed = JSON.parse(read("reclaim_coll/fixtures.json"));
  assert.deepEqual(committed, fixtureDoc("reclaim_coll", KIND, RC_ORDER, reclaimCollCases(C)));
});

test("the coll_lock mutant list applies to the staged sources, anchors every constraint line, and names real checks", () => {
  assert.deepEqual(listErrors(COLL_LOCK.mutants), []);
  for (const m of COLL_LOCK.mutants) assert.deepEqual(Object.keys(mutated(read(m.file), m)), ["text"], m.id);
  assert.equal(COLL_LOCK.nPublic, 6);
  const anchors = COLL_LOCK.mutants.filter((m) => m.file === COLL_LOCK.main).map((m) => m.edits[0][0]);
  const lines = read(COLL_LOCK.main)
    .split("\n")
    .map((l) => l.replace(/\/\/.*$/, "").trim())
    .filter((l) => /<==|===/.test(l));
  for (const line of lines)
    assert.ok(
      anchors.some((find) => find.includes(line) || line.includes(find.trim())),
      `no mutant for: ${line}`,
    );
  const names = new Set(COLL_LOCK.checks(C).map((c) => c.name));
  for (const m of COLL_LOCK.mutants) for (const by of m.by ?? []) assert.ok(names.has(by), `${m.id}: ${by}`);
});
