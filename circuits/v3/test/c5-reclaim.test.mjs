import { readFileSync, rmSync } from "node:fs";
import { join } from "node:path";
import { before, describe, test } from "node:test";
import assert from "node:assert/strict";
import { R, loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import {
  ARRAYS,
  ENCS,
  LEVELS,
  NOW_S,
  PUBLICS,
  SCALARS,
  U64_MAX,
  encHash,
  loanLockField,
  reclaimInput,
  reclaimModel,
  reclaimRow,
} from "../reclaim/reclaim-ref.mjs";
import { BUILD, CIR, compile, expectWitnessFail, signal, witness, writeText } from "./kit.mjs";

const RECLAIM = join(CIR, "reclaim/reclaim.circom");
const MAIN_LINE = "\ncomponent main = Reclaim(20);\n";
const F = 25n;
const FLAT = { bps: 1n, feeMin: F, feeMax: F };
const EARLY = { unlockS: NOW_S + 15n };
const OTHERS = [1n, 2n, 3n, 4n, 5n, 6n];

function replaceOnce(src, from, to) {
  const parts = src.split(from);
  assert.equal(parts.length, 2, `anchor must match once: ${from}`);
  return parts.join(to);
}

function compileTemp(name, src) {
  const file = join(CIR, `reclaim/_mutant_${name}.circom`);
  writeText(file, src);
  try {
    return compile(file, join(BUILD, `reclaim-${name}`));
  } finally {
    rmSync(file, { force: true });
  }
}

function checkerSource() {
  const body = replaceOnce(readFileSync(RECLAIM, "utf8"), MAIN_LINE, "\n");
  const lines = (xs, f) => xs.map(f).join("\n");
  return `${body}
template ReclaimCheck() {
    signal input pub[${PUBLICS.length}];
${lines(ARRAYS, (a) => `    signal input ${a}[${LEVELS}];`)}
${lines(SCALARS, (s) => `    signal input ${s};`)}

    component c = Reclaim(${LEVELS});
    for (var i = 0; i < ${LEVELS}; i++) {
${lines(ARRAYS, (a) => `        c.${a}[i] <== ${a}[i];`)}
    }
${lines(SCALARS, (s) => `    c.${s} <== ${s};`)}
${lines(PUBLICS, (p, i) => `    c.${p} === pub[${i}];`)}
}

component main {public [pub]} = ReclaimCheck();
`;
}

function outputs(built, w) {
  return Object.fromEntries(PUBLICS.map((p) => [p, signal(built, w, p)]));
}

describe("C5 Reclaim(20), Z1", { timeout: 900_000 }, () => {
  let C;
  let built;
  let checker;
  let honest;

  const accepts = async (circuit, input) => outputs(circuit, await witness(circuit, input));
  const matchesRef = async (input) => assert.deepEqual(await accepts(built, input), reclaimRow(C, input));
  const refused = async (input) => {
    assert.equal(reclaimModel(C, input).ok, false, "the reference accepts this input");
    await expectWitnessFail(built, input);
  };
  const at = (xs, i, v) => xs.map((x, k) => (k === i ? v : x));

  before(async () => {
    C = await loadCrypto();
    built = compile(RECLAIM, join(BUILD, "reclaim"));
    checker = compileTemp("check", checkerSource());
    honest = reclaimInput(C, { ...FLAT, ...EARLY, amount: 1_000n, index: 4, others: OTHERS, relayerFee: 7n });
  });

  test("limits: 5 public outputs, no public input, Poseidon arity at most 9, under 2^16 constraints", () => {
    assert.equal(built.counts.publicInputs, 0);
    assert.equal(built.counts.publicOutputs, 5);
    assert.equal(checker.counts.nPublic, 5);
    assert.ok(built.counts.total < 2 ** 16);
    const files = ["reclaim/reclaim.circom", "lib/lock.circom", "lib/fee_flat.circom", "lib/pad.circom"];
    const arities = files.flatMap((f) =>
      [...readFileSync(join(CIR, f), "utf8").matchAll(/Poseidon\((\d+)\)/g)].map((m) => Number(m[1])),
    );
    assert.equal(Math.max(...arities), 9);
    console.log("C5 constraints", JSON.stringify({ reclaim: built.counts, checker: checker.counts }));
  });

  test("public signals are rootOut, N, nDummy, hCtx, hOut in that order and match the reference", async () => {
    const w = await witness(built, honest);
    const row = reclaimRow(C, honest);
    assert.deepEqual(
      [1, 2, 3, 4, 5].map((i) => BigInt(w[i])),
      PUBLICS.map((p) => row[p]),
    );
    await witness(checker, { ...honest, pub: PUBLICS.map((p) => row[p]) });
  });

  test("the bond: early pays exactly F, on time pays 0, as the reference says", async () => {
    const early = reclaimInput(C, { ...FLAT, ...EARLY, amount: 10n * F });
    assert.equal(early.outAmt, 9n * F);
    await matchesRef(early);
    for (const nowS of [NOW_S, NOW_S + 15n]) {
      const onTime = reclaimInput(C, { ...FLAT, unlockS: NOW_S, nowS, amount: 10n * F });
      assert.equal(onTime.outAmt, 10n * F);
      await matchesRef(onTime);
    }
    await matchesRef(reclaimInput(C, { ...FLAT, nowS: NOW_S - 1n, unlockS: NOW_S, amount: 10n * F }));
  });

  test("an early reclaim that keeps the bond, or a lock under 10 F leaving early, has no witness", async () => {
    const early = reclaimInput(C, { ...FLAT, ...EARLY, amount: 10n * F });
    await refused({ ...early, outAmt: 10n * F });
    await refused(reclaimInput(C, { ...FLAT, ...EARLY, amount: 10n * F - 1n }));
    await matchesRef(reclaimInput(C, { ...FLAT, unlockS: NOW_S, amount: 1n }));
  });

  test("a rate-0 config pays 0 early; a live config that is not flat has no early witness", async () => {
    await matchesRef(reclaimInput(C, { bps: 0n, feeMin: F, feeMax: F, ...EARLY }));
    const rate = { bps: 37n, feeMin: 1n, feeMax: 1_000n };
    await refused(reclaimInput(C, { ...rate, ...EARLY }));
    await matchesRef(reclaimInput(C, { ...rate, unlockS: NOW_S }));
  });

  test("base must be the lock amount, q and r 0, and the opening must match fee_commit", async () => {
    await refused({ ...honest, base: honest.amount + 10_000n });
    await refused({ ...honest, q: 1n });
    await refused({ ...honest, fee_salt: honest.fee_salt + 1n });
    await refused({ ...honest, fee_commit: honest.fee_commit + 1n });
  });

  test("a lock not under root, or opened under another field, owner, unlock time or index, has no witness", async () => {
    await matchesRef(honest);
    for (const other of [
      { root: honest.root + 1n },
      { field: honest.field + 1n },
      { ownerSk: honest.ownerSk + 1n },
      { unlock_s: honest.unlock_s + 15n },
      { ns: honest.ns + 1n },
      { lockIndex: honest.lockIndex + 1n },
      { lockPath: at(honest.lockPath, 0, honest.lockPath[0] + 1n) },
    ])
      await refused({ ...honest, ...other });
  });

  test("an offer lock and a bid lock give the same hCtx and hOut", async () => {
    const same = { amount: 500n, unlockS: NOW_S, encHash: encHash(ENCS) };
    const offer = await accepts(built, reclaimInput(C, { ...same, field: loanLockField(C, 0x1234n, 0n) }));
    const bid = await accepts(built, reclaimInput(C, { ...same, field: 0x5a1e0001n }));
    assert.equal(offer.hCtx, bid.hCtx);
    assert.equal(offer.hOut, bid.hOut);
  });

  test("the relayer fee comes out of the refund; a field-negative fee or an out-of-range now_s has no witness", async () => {
    assert.equal(honest.outAmt, 1_000n - F - 7n);
    await refused({ ...honest, outAmt: honest.outAmt + 1n });
    await refused({ ...honest, relayer_fee: R - 100n, outAmt: honest.outAmt + 107n });
    await refused(
      reclaimInput(C, { ...FLAT, unlockS: NOW_S, nowS: U64_MAX + 1n, amount: 1_000n, relayerFee: 7n }),
    );
  });

  test("pads and the dummy move with their seeds as the reference says", async () => {
    for (const spec of [{ padPk0: 1n }, { padBlind1: 2n }, { dummySeed: 3n }])
      await matchesRef(reclaimInput(C, { ...spec }));
  });

  test("each tampered public signal is rejected, and so is a private input moved under fixed publics", async () => {
    const pub = PUBLICS.map((p) => reclaimRow(C, honest)[p]);
    for (let i = 0; i < PUBLICS.length; i++)
      await expectWitnessFail(checker, { ...honest, pub: at(pub, i, (pub[i] + 1n) % R) });
    for (const change of [
      { now_s: honest.now_s - 15n },
      { relayerField: 1n },
      { encHash: honest.encHash + 1n },
      { outPk: 99n },
      { padPk1: 99n },
      { dummySeed: 99n },
      { eph: 5n },
    ])
      await expectWitnessFail(checker, { ...honest, ...change, pub });
  });

  test("every hCtx and hOut term moves its digest and nothing else", async () => {
    const want = reclaimRow(C, honest);
    const terms = [
      ["hCtx", "hc.inputs[0] <== VERSION();"],
      ["hCtx", "hc.inputs[1] <== fee_commit;"],
      ["hCtx", "hc.inputs[2] <== relayerField;"],
      ["hCtx", "hc.inputs[3] <== relayer_fee;"],
      ["hCtx", "hc.inputs[4] <== now_s;"],
      ["hCtx", "hc.inputs[5] <== encHash;"],
      ["hOut", "ho.inputs[0] <== outN.out;"],
      ["hOut", "ho.inputs[1] <== lane.fee_note;"],
      ["hOut", "ho.inputs[2] <== pad0.out;"],
      ["hOut", "ho.inputs[3] <== pad1.out;"],
      ["hOut", "ho.inputs[4] <== lane.ephX;"],
      ["hOut", "ho.inputs[5] <== lane.ephY;"],
      ["hOut", "ho.inputs[6] <== lane.fee_ct;"],
    ];
    const src = readFileSync(RECLAIM, "utf8");
    for (const [i, [digest, anchor]] of terms.entries()) {
      const m = compileTemp(`term-${i}`, replaceOnce(src, anchor, anchor.replace(/<== .*;/, "<== 0;")));
      const got = await accepts(m, honest);
      for (const p of PUBLICS) {
        if (p === digest) assert.notEqual(got[p], want[p], `${anchor} must move ${p}`);
        else assert.equal(got[p], want[p], `${anchor} must leave ${p}`);
      }
    }
  });
});
