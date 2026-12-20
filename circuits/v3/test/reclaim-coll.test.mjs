import { readFileSync, rmSync } from "node:fs";
import { dirname, join } from "node:path";
import { before, describe, test } from "node:test";
import assert from "node:assert/strict";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { DOM, R, feeBundle, loadCrypto, lock4, pkOf } from "../../../scripts/v3/spikes/crypto.mjs";
import { collLockCase, collLockPk } from "../coll_lock/ref.mjs";
import { fixtureDoc, loadFixtures } from "../joinsplit/harness.mjs";
import {
  KIND,
  KIT_ENCS,
  NO_RELAYER,
  OUTPUTS,
  PUBLIC_ORDER,
  SCALARS,
  collNullifier,
  dummyNullifier,
  encHash,
  reclaimCollCase,
  reclaimCollCases,
  reclaimCollCtx,
  reclaimCollOut,
  reclaimCollRow,
} from "../reclaim_coll/ref.mjs";
import { BUILD, CIR, compile, expectWitnessFail, signal, witness, writeText } from "./kit.mjs";

const MAIN = join(CIR, "reclaim_coll/reclaim_coll.circom");
const FIXTURES = join(CIR, "reclaim_coll/fixtures.json");
const MAIN_LINE = "\ncomponent main = ReclaimColl();\n";
const U64_MAX = (1n << 64n) - 1n;
// The fee > 0 sentinel config (37, 0, 5%); fee_max is 5% of the 1_000_000 collateral.
const SENTINEL = { bps: 37n, feeMin: 0n, feeMax: 50_000n };
const LOCKED = { collAmt: 1_000_000n, loanKey: 0x10a4n, borrowerSk: 70n, collBlind: 31n };

// Each edit is [anchor, replacement]; an anchor that does not match exactly once is an error.
function checkerSource(edits = []) {
  let source = readFileSync(MAIN, "utf8");
  for (const [from, to] of edits) {
    assert.equal(source.split(from).length, 2, `mutant anchor must match once: ${from}`);
    source = source.replace(from, to);
  }
  const parts = source.split(MAIN_LINE);
  assert.equal(parts.length, 2, "main line must match once");
  const inputs = SCALARS.map((s) => `    signal input ${s};`).join("\n");
  const wires = SCALARS.map((s) => `    c.${s} <== ${s};`).join("\n");
  const checks = OUTPUTS.map((p, i) => `    c.${p} === pub[${i}];`).join("\n");
  return `${parts.join("\n")}
template ReclaimCollCheck() {
    signal input pub[${OUTPUTS.length}];
${inputs}

    component c = ReclaimColl();
${wires}
${checks}
}

component main {public [pub]} = ReclaimCollCheck();
`;
}

function compileChecker(name = "check", edits = []) {
  const file = join(CIR, `reclaim_coll/_mutant_${name}.circom`);
  writeText(file, checkerSource(edits));
  try {
    return compile(file, join(BUILD, `reclaim-coll-${name}`));
  } finally {
    rmSync(file, { force: true });
  }
}

function includedFiles(file, seen = new Set()) {
  if (seen.has(file)) return seen;
  seen.add(file);
  for (const m of readFileSync(file, "utf8").matchAll(/include "([^"]+)";/g)) {
    if (!m[1].startsWith("circomlib/")) includedFiles(join(dirname(file), m[1]), seen);
  }
  return seen;
}

describe("ReclaimColl, kind 17", { timeout: 900_000 }, () => {
  let C;
  let built;
  let checker;
  let honest;
  let stored;

  const outputs = (w) => Object.fromEntries(OUTPUTS.map((p) => [p, signal(built, w, p)]));
  const accepts = async (input) => outputs(await witness(built, input));
  const pubOf = (input, over = {}) => {
    const row = { ...reclaimCollRow(C, input).row, ...over };
    return OUTPUTS.map((p) => row[p]);
  };
  // Move fixes `lock` to the stored note; every other public value follows the witness.
  const againstStored = (input, lock = stored) =>
    pubOf(input, { lock, N: collNullifier(C, input.loan_key, lock) });

  before(async () => {
    C = await loadCrypto();
    built = compile(MAIN, join(BUILD, "reclaim-coll"));
    checker = compileChecker();
    honest = reclaimCollCase(C, LOCKED);
    const lockPk = collLockPk(C, LOCKED.loanKey, pkOf(C, LOCKED.borrowerSk));
    stored = collLockCase(C, {
      in0: 700_000n,
      in1: 400_000n,
      amt: LOCKED.collAmt,
      cAmt: 100_000n,
      lockPk,
      b: LOCKED.collBlind,
      loanKey: LOCKED.loanKey,
    }).row.lock;
  });

  test("limits: 6 public outputs, Poseidon arity 9 at most, under 2^17 constraints", () => {
    assert.equal(built.counts.publicInputs, 0);
    assert.equal(built.counts.publicOutputs, 6);
    assert.equal(checker.counts.nPublic, 6);
    assert.ok(built.counts.nPublic <= 8);
    assert.ok(built.counts.total < 2 ** 17);
    const arities = [...includedFiles(MAIN)].flatMap((f) =>
      [...readFileSync(f, "utf8").matchAll(/Poseidon\((\d+)\)/g)].map((m) => Number(m[1])),
    );
    assert.equal(Math.max(...arities), 9);
    console.log("RECLAIM-COLL constraints", JSON.stringify({ main: built.counts, checker: checker.counts }));
  });

  test("a lock built by the CollLock reference is reclaimed, and the public lock is that value", async () => {
    const w = await witness(built, honest.input);
    assert.deepEqual(outputs(w), honest.row);
    assert.deepEqual(
      [1, 2, 3, 4, 5, 6].map((i) => BigInt(w[i])),
      PUBLIC_ORDER.map((p) => honest.row[p]),
    );
    assert.equal(honest.row.lock, stored);
    assert.equal(honest.row.loanKeyPub, LOCKED.loanKey);
    assert.equal(honest.input.outAmt, LOCKED.collAmt);
    assert.equal(honest.move.outNote, C.H([LOCKED.collAmt, honest.input.outPk, honest.input.outB]));
    await witness(checker, { ...honest.input, pub: againstStored(honest.input) });
  });

  test("the committed fixtures are what the reference produces, and the circuit agrees", async () => {
    const cases = reclaimCollCases(C);
    assert.deepEqual(loadFixtures(FIXTURES), fixtureDoc("reclaim_coll", KIND, PUBLIC_ORDER, cases));
    for (const [name, c] of Object.entries(cases)) {
      const out = await accepts(c.input);
      OUTPUTS.forEach((p, i) => assert.equal(out[p], c.publics[i], `${name} ${p}`));
      assert.equal(c.publics[4], reclaimCollOut(C, c.move), name);
      assert.equal(c.publics[5], reclaimCollCtx(C, c.move), name);
      assert.equal(c.move.relayerField, NO_RELAYER, name);
    }
  });

  test("owner: the stored lock does not open without borrowerSk", async () => {
    const input = honest.input;
    const otherSk = { ...input, borrowerSk: input.borrowerSk + 1n };
    const pkOnly = { ...input, borrowerSk: pkOf(C, input.borrowerSk) };
    for (const bad of [otherSk, pkOnly]) {
      assert.notEqual(reclaimCollRow(C, bad).row.lock, stored);
      await expectWitnessFail(checker, { ...bad, pub: againstStored(bad) });
    }
  });

  test("opening: a wrong loan_key, amount or blinding does not open the stored lock", async () => {
    const input = honest.input;
    const bad = [
      { ...input, loan_key: input.loan_key + 1n },
      { ...input, collAmt: input.collAmt + 1n, outAmt: input.outAmt + 1n },
      { ...input, collAmt: input.collAmt - 1n, outAmt: input.outAmt - 1n },
      { ...input, collBlind: input.collBlind + 1n },
    ];
    for (const b of bad) {
      await accepts(b);
      await expectWitnessFail(checker, { ...b, pub: againstStored(b) });
    }
  });

  test("leaf domain: a DOM_LOCK bid/offer lock does not pass as the collateral lock", async () => {
    const input = honest.input;
    const pk = pkOf(C, input.borrowerSk);
    const zeroSlot = C.H([input.collAmt, C.H([DOM.LOCK, input.loan_key, pk, 0n]), input.collBlind]);
    const offer = lock4(C, input.loan_key, pk, 0n, input.collAmt, input.collBlind).lock;
    for (const lock of [zeroSlot, offer]) {
      await expectWitnessFail(checker, { ...input, pub: againstStored(input, lock) });
    }
  });

  test("conservation: for every sampled lock, zero included, only the full amount comes out", async () => {
    const amounts = [0n, 1n, 2n, 5n, 1000n, LOCKED.collAmt, (1n << 32n) + 3n, U64_MAX];
    const deltas = [1n, 2n, 12_345n, 1n << 40n];
    for (const collAmt of amounts) {
      const c = reclaimCollCase(C, { ...LOCKED, collAmt });
      assert.equal(c.move.outNote, C.H([collAmt, c.input.outPk, c.input.outB]));
      assert.equal((await accepts(c.input)).hOut, reclaimCollOut(C, c.move));
      const wrong = deltas.flatMap((d) => [collAmt + d, collAmt - d]).filter((a) => a >= 0n && a <= U64_MAX);
      if (collAmt > 2n) wrong.push(0n);
      assert.ok(wrong.length >= 4, `collAmt ${collAmt}`);
      for (const outAmt of wrong) await expectWitnessFail(built, { ...c.input, outAmt });
    }
    const minted = { ...reclaimCollCase(C, { ...LOCKED, collAmt: 0n }).input, outAmt: 12_345n };
    await expectWitnessFail(built, minted);
  });

  test("ranges: a lock and an output of 2^64 are rejected", async () => {
    const big = reclaimCollCase(C, { ...LOCKED, collAmt: 1n << 64n });
    assert.equal(big.input.outAmt, 1n << 64n);
    await expectWitnessFail(built, big.input);
  });

  test("relayer fee: every sampled non-zero relayer fee is rejected, conserved or not", async () => {
    const input = honest.input;
    const fees = [1n, 2n, 3n, 7n, 100n, 65_537n, 1n << 32n, input.collAmt, U64_MAX, R - 1n];
    for (const fee of fees) {
      const conserved = (input.collAmt - fee + R) % R;
      await expectWitnessFail(built, { ...input, relayer_fee: fee, outAmt: conserved });
      await expectWitnessFail(built, { ...input, relayer_fee: fee });
    }
    const one = { ...input, relayer_fee: 1n, outAmt: input.collAmt - 1n };
    assert.equal(one.outAmt + one.relayer_fee, input.collAmt);
    await expectWitnessFail(built, one);
  });

  test("fee base: every sampled base other than 0 is rejected, so no fee leaves the collateral", async () => {
    const bases = [1n, 2n, 9n, 10n, 100n, 101n, 10_000n, 20_000n, LOCKED.collAmt, 5_000_000n];
    const tenth = { bps: 1000n, feeMin: 0n, feeMax: U64_MAX };
    for (const base of bases) {
      const charged = reclaimCollCase(C, { ...LOCKED, ...tenth, base });
      assert.equal(charged.fee.fee, base / 10n);
      assert.equal(charged.input.outAmt, LOCKED.collAmt - base / 10n);
      await expectWitnessFail(built, charged.input);
      const free = reclaimCollCase(C, { ...LOCKED, base });
      assert.equal(free.input.outAmt, LOCKED.collAmt);
      await expectWitnessFail(built, free.input);
    }
    const ten = reclaimCollCase(C, { ...LOCKED, ...tenth, base: 100n });
    assert.equal(ten.fee.fee, 10n);
    await expectWitnessFail(built, ten.input);
    await expectWitnessFail(
      built,
      reclaimCollCase(C, { ...LOCKED, ...SENTINEL, base: LOCKED.collAmt }).input,
    );
  });

  test("fee lane: under the fee > 0 sentinel config the fee note is a base-0 note of amount 0", async () => {
    for (const spec of [SENTINEL, { bps: 1000n, feeMin: 50n, feeMax: 1_000_000n }]) {
      const c = reclaimCollCase(C, { ...LOCKED, ...spec });
      assert.equal(c.fee.fee, 0n);
      assert.equal(c.input.base, 0n);
      assert.equal(c.input.outAmt, LOCKED.collAmt);
      const w = await witness(built, c.input);
      assert.deepEqual(outputs(w), c.row);
      assert.equal(signal(built, w, "lane.fee"), 0n);
      const zeroNote = C.H([0n, c.fee.feePk, C.H([DOM.FBLIND, c.fee.Sx])]);
      assert.equal(c.move.fee_note, zeroNote);
      assert.equal(signal(built, w, "hOut"), reclaimCollOut(C, { ...c.move, fee_note: zeroNote }));
      assert.equal(c.move.fee_ct, C.H([DOM.FBLIND, c.fee.Sx, 1n]));
      assert.notEqual(c.row.hCtx, honest.row.hCtx);
      await expectWitnessFail(built, { ...c.input, outAmt: LOCKED.collAmt - 3700n });
    }
    await expectWitnessFail(built, reclaimCollCase(C, { ...LOCKED, bps: 1001n, feeMax: 50_000n }).input);
  });

  test("a fee opening that does not match fee_commit is rejected", async () => {
    const input = reclaimCollCase(C, { ...LOCKED, ...SENTINEL }).input;
    await expectWitnessFail(built, { ...input, fee_commit: input.fee_commit + 1n });
    await expectWitnessFail(built, { ...input, fee_salt: input.fee_salt + 1n });
    await expectWitnessFail(built, { ...input, cfg_version: input.cfg_version + 1n });
    await expectWitnessFail(built, { ...input, fee_bps: 0n, fee_min: 0n, fee_max: 0n });
  });

  test("nullifier: N = Poseidon3(DOM_CNULL, loan_key, lock), one per lock", async () => {
    const first = await accepts(honest.input);
    assert.equal(first.N, C.H([DOM.CNULL, LOCKED.loanKey, stored]));
    assert.notEqual(first.N, C.H([DOM.LNULL, LOCKED.loanKey, stored]));
    const again = reclaimCollCase(C, {
      ...LOCKED,
      ...SENTINEL,
      outPk: 99n,
      outB: 98n,
      relayerField: 77n,
      eph: 5n,
    });
    const second = await accepts(again.input);
    assert.equal(second.lock, stored);
    assert.equal(second.N, first.N);
    assert.notEqual(second.hOut, first.hOut);
    assert.notEqual(second.hCtx, first.hCtx);
    const others = [
      { ...LOCKED, loanKey: LOCKED.loanKey + 1n },
      { ...LOCKED, collBlind: LOCKED.collBlind + 1n },
      { ...LOCKED, collAmt: LOCKED.collAmt + 1n },
      { ...LOCKED, borrowerSk: LOCKED.borrowerSk + 1n },
    ];
    const seen = new Set([first.N]);
    for (const o of others) {
      const c = reclaimCollCase(C, o);
      const out = await accepts(c.input);
      assert.equal(out.N, collNullifier(C, o.loanKey, c.row.lock));
      seen.add(out.N);
    }
    assert.equal(seen.size, others.length + 1);
    const otherKey = { ...honest.input, loan_key: LOCKED.loanKey + 1n };
    const pub = pubOf(otherKey, { lock: stored, N: first.N });
    await expectWitnessFail(checker, { ...otherKey, pub });
  });

  test("each tampered public value is rejected", async () => {
    const input = honest.input;
    const pub = pubOf(input);
    await witness(checker, { ...input, pub });
    for (let i = 0; i < OUTPUTS.length; i++) {
      const bad = [...pub];
      bad[i] = (bad[i] + 1n) % R;
      await expectWitnessFail(checker, { ...input, pub: bad });
    }
  });

  test("hCtx binds kind, loan_key, the fee commit, the fee lane values, the relayer, its fee and encHash", async () => {
    const input = honest.input;
    const pub = pubOf(input);
    const m = honest.move;
    assert.equal(
      pub[5],
      C.H([17n, m.loanKey, m.fee_commit, m.ephX, m.ephY, m.fee_ct, NO_RELAYER, 0n, encHash(KIT_ENCS)]),
    );
    const moved = [
      { ...input, relayerField: 77n },
      { ...input, eph: 5n },
      { ...input, encHash: input.encHash + 1n },
      reclaimCollCase(C, { ...LOCKED, ...SENTINEL }).input,
    ];
    for (const other of moved) {
      const out = await accepts(other);
      assert.equal(out.hCtx, reclaimCollRow(C, other).row.hCtx);
      assert.notEqual(out.hCtx, pub[5]);
      const keepCtx = pubOf(other, { hCtx: pub[5] });
      await expectWitnessFail(checker, { ...other, pub: keepCtx });
    }
    const fee = feeBundle(C, { base: 0n, eph: 5n });
    for (const term of ["ephX", "ephY", "fee_ct"]) {
      assert.notEqual(reclaimCollCtx(C, { ...m, [term]: fee[term] }), pub[5], term);
    }
    const others = [
      { relayer_fee: 7n },
      { relayerField: 77n },
      { loanKey: m.loanKey + 1n },
      { encHash: m.encHash + 1n },
    ];
    for (const paid of others) {
      const moveCtx = reclaimCollCtx(C, { ...m, ...paid });
      await expectWitnessFail(checker, { ...input, pub: pubOf(input, { hCtx: moveCtx }) });
    }
  });

  test("hOut binds the output note, the fee note and both pads, in leaf order", async () => {
    const input = honest.input;
    const pub = pubOf(input);
    const m = honest.move;
    assert.equal(pub[4], C.H([17n, m.outNote, m.fee_note, m.pad0, m.pad1]));
    assert.equal(m.pad0, C.H([0n, input.padPk0, input.padBlind0]));
    const moved = [
      { ...input, outPk: 99n },
      { ...input, outB: 99n },
      { ...input, eph: 5n },
      { ...input, padPk0: 91n },
      { ...input, padBlind1: 94n },
      {
        ...input,
        padPk0: input.padPk1,
        padBlind0: input.padBlind1,
        padPk1: input.padPk0,
        padBlind1: input.padBlind0,
      },
    ];
    for (const other of moved) {
      const out = await accepts(other);
      assert.equal(out.hOut, reclaimCollRow(C, other).row.hOut);
      assert.notEqual(out.hOut, pub[4]);
      await expectWitnessFail(checker, { ...other, pub: pubOf(other, { hOut: pub[4] }) });
    }
    assert.notEqual(reclaimCollOut(C, { ...m, pad0: C.H([0n, 0n, 0n]) }), pub[4]);
  });

  test("nDummy is Poseidon2(DOM_DUMMY, seed): a fresh seed gives a fresh nullifier, and a free value is refused", async () => {
    const first = await accepts(honest.input);
    assert.equal(first.nDummy, C.H([DOM.DUMMY, honest.input.dummySeed]));
    const again = { ...honest.input, dummySeed: honest.input.dummySeed + 1n, padPk0: 91n, padPk1: 93n };
    const second = await accepts(again);
    assert.equal(second.N, first.N);
    assert.notEqual(second.nDummy, first.nDummy);
    assert.notEqual(second.hOut, first.hOut);
    assert.equal(second.nDummy, dummyNullifier(C, again.dummySeed));
    const free = pubOf(honest.input, { nDummy: first.N });
    await expectWitnessFail(checker, { ...honest.input, pub: free });
    const seedAsNull = pubOf(honest.input, { nDummy: honest.input.dummySeed });
    await expectWitnessFail(checker, { ...honest.input, pub: seedAsNull });
  });

  test("encHash: the reference hash is keccak256 of the BCS bytes mod r, and follows every byte and the order", () => {
    const bcs = [KIT_ENCS.length, ...KIT_ENCS.flatMap((e) => [0x80, 1, ...e])];
    const digest = BigInt(`0x${Buffer.from(keccak_256(Uint8Array.from(bcs))).toString("hex")}`);
    assert.ok(digest >= R, "the sample digest must exercise the reduction");
    assert.equal(encHash(KIT_ENCS), digest % R);
    assert.equal(honest.input.encHash, encHash(KIT_ENCS));
    const a = new Uint8Array(128).fill(0x11);
    const b = new Uint8Array(128).fill(0x22);
    const lastByte = Uint8Array.from(a);
    lastByte[127] ^= 1;
    const seen = new Set(
      [KIT_ENCS, [a, b], [b, a], [b, b], [a, lastByte], [lastByte, a], [a], [a, a, a]].map(encHash),
    );
    assert.equal(seen.size, 8);
  });

  test("encHash: a proof made for one set of ciphertexts does not pass for another", async () => {
    const junk = Array.from({ length: 4 }, () => new Uint8Array(128).fill(0xee));
    const mine = honest.input;
    const theirs = { ...mine, encHash: encHash(junk) };
    const [a, b] = [await accepts(mine), await accepts(theirs)];
    assert.notEqual(a.hCtx, b.hCtx);
    assert.deepEqual({ ...b, hCtx: a.hCtx }, a);
    assert.equal(b.hCtx, reclaimCollCtx(C, { ...honest.move, encHash: encHash(junk) }));
    await witness(checker, { ...mine, pub: pubOf(mine) });
    await expectWitnessFail(checker, { ...mine, pub: pubOf(theirs) });
    await expectWitnessFail(checker, { ...theirs, pub: pubOf(mine) });
  });

  // Red evidence: each mutant loses the term, and a witness for other ciphertexts is accepted.
  test("mutants: encHash dropped from hCtx, or replaced by a constant, accepts another encHash", async () => {
    const mine = honest.input;
    const theirs = { ...mine, encHash: mine.encHash + 1n };
    const m = honest.move;
    const eight = [17n, m.loanKey, m.fee_commit, m.ephX, m.ephY, m.fee_ct, NO_RELAYER, 0n];
    const mutants = {
      "enc-dropped": {
        edits: [
          ["    component hc = Poseidon(9);\n", "    component hc = Poseidon(8);\n"],
          ["    hc.inputs[8] <== encHash;\n", ""],
        ],
        hCtx: C.H(eight),
      },
      "enc-constant": {
        edits: [["    hc.inputs[8] <== encHash;\n", "    hc.inputs[8] <== 0;\n"]],
        hCtx: C.H([...eight, 0n]),
      },
    };
    for (const [name, { edits, hCtx }] of Object.entries(mutants)) {
      const mutant = compileChecker(name, edits);
      for (const input of [mine, theirs]) {
        const pub = pubOf(input, { hCtx });
        await expectWitnessFail(checker, { ...input, pub });
        await witness(mutant, { ...input, pub });
      }
    }
  });
});
