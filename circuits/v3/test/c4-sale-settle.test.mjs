import { readFileSync } from "node:fs";
import { join } from "node:path";
import { before, describe, test } from "node:test";
import assert from "node:assert/strict";
import { R, loadCrypto, ser } from "../../../scripts/v3/spikes/crypto.mjs";
import { ENCS, U64_MAX, encDigest, encHash } from "../reclaim/reclaim-ref.mjs";
import { SALE, accepts, checkerSource, compileTemp } from "../sale_settle/harness.mjs";
import {
  DEFAULT_BID,
  FLAT,
  OUTPUTS,
  PUBLICS,
  SALE_KEY,
  saleCases,
  saleInput,
  saleModel,
  saleRow,
} from "../sale_settle/ref.mjs";
import { BUILD, CIR, compile, expectWitnessFail, witness } from "./kit.mjs";

const F = FLAT.feeMin;
const OTHERS = [11n, 12n, 13n, 14n, 15n, 16n, 17n];

describe("C4 SaleSettle(20), Z1", { timeout: 900_000 }, () => {
  let C;
  let built;
  let checker;
  let honest;

  const pubOf = (input) => PUBLICS.map((p) => saleRow(C, input)[p]);
  const matchesRef = async (input) => assert.deepEqual(await accepts(built, input), saleRow(C, input));
  const refused = async (input) => {
    assert.equal(saleModel(C, input).ok, false, "the reference accepts this input");
    await expectWitnessFail(built, input);
  };
  const at = (xs, i, v) => xs.map((x, k) => (k === i ? v : x));

  before(async () => {
    C = await loadCrypto();
    built = compile(SALE, join(BUILD, "sale-settle"));
    checker = compileTemp("check", checkerSource());
    honest = saleInput(C, { ...FLAT, index: 5, others: OTHERS });
  });

  test("limits: 5 public outputs, no public input, Poseidon arity at most 9, under 2^16 constraints", () => {
    assert.equal(built.counts.publicInputs, 0);
    assert.equal(built.counts.publicOutputs, 5);
    assert.equal(checker.counts.nPublic, 5);
    assert.ok(built.counts.total < 2 ** 16);
    const files = [
      "sale_settle/sale_settle.circom",
      "lib/lock.circom",
      "lib/fee_flat.circom",
      "lib/pad.circom",
    ];
    const arities = files.flatMap((f) =>
      [...readFileSync(join(CIR, f), "utf8").matchAll(/Poseidon\((\d+)\)/g)].map((m) => Number(m[1])),
    );
    assert.equal(Math.max(...arities), 9);
    console.log("C4 constraints", JSON.stringify({ sale_settle: built.counts, checker: checker.counts }));
  });

  test("the committed fixtures are the reference's cases, and the circuit reproduces each", async () => {
    const doc = JSON.parse(readFileSync(join(CIR, "sale_settle/fixtures.json"), "utf8"));
    assert.deepEqual(doc.cases, ser(saleCases(C)));
    assert.deepEqual(doc.public_order, PUBLICS);
    assert.deepEqual(doc.output_order, OUTPUTS);
    for (const c of doc.cases) {
      const w = await witness(built, c.input);
      assert.deepEqual(
        [1, 2, 3, 4, 5].map((i) => String(w[i])),
        c.public,
        c.name,
      );
      await witness(checker, { ...c.input, pub: c.public });
    }
  });

  test("the flat fee: F at three prices, 0 under a rate-0 config, matching the reference", async () => {
    for (const price of [10n * F, 270n, 300n]) {
      const input = saleInput(C, { ...FLAT, price });
      assert.equal(saleModel(C, input).fee, F);
      await matchesRef(input);
    }
    await matchesRef(saleInput(C, { bps: 0n, feeMin: F, feeMax: F }));
  });

  test("a price under 10 F has no witness, also with base lifted to 10 F", async () => {
    const low = saleInput(C, { ...FLAT, price: 10n * F - 1n });
    await refused(low);
    await refused({ ...low, base: 10n * F });
  });

  test("a live config that is not flat, a wrong opening or q != 0 has no witness", async () => {
    await refused(saleInput(C, { bps: 37n, feeMin: 1n, feeMax: 1_000n }));
    await refused({ ...honest, fee_min: F + 1n, fee_max: F + 1n });
    await refused({ ...honest, q: 1n });
  });

  test("a bid lock not under root, of another room, owner, unlock time or index has no witness", async () => {
    await matchesRef(honest);
    for (const other of [
      { root: honest.root + 1n },
      { roomField: SALE_KEY + 1n },
      { ownerPk_w: honest.ownerPk_w + 1n },
      { unlock_w: honest.unlock_w + 15n },
      { lockIndex: honest.lockIndex - 1n },
      { lockPath: at(honest.lockPath, 3, honest.lockPath[3] + 1n) },
    ])
      await refused({ ...honest, ...other });
  });

  test("a bid that does not cover the price has no witness; an exact cover settles with a zero change", async () => {
    await refused(saleInput(C, { ...FLAT, price: DEFAULT_BID.amount + 1n }));
    await matchesRef(saleInput(C, { ...FLAT, price: DEFAULT_BID.amount }));
  });

  test("relayer_fee is fixed to 0", async () => {
    for (const fee of [1n, 7n, U64_MAX, R - 1n]) await refused({ ...honest, relayer_fee: fee });
  });

  test("pads and dummies move with their seeds as the reference says; no leaf is Poseidon3(0, 0, 0)", async () => {
    const zero = C.H([0n, 0n, 0n]);
    for (const spec of [{ padPk: 1n }, { padBlind: 2n }, { dummySeed: 3n }]) {
      const input = saleInput(C, { ...FLAT, ...spec });
      await matchesRef(input);
      assert.equal(saleModel(C, input).leaves.includes(zero), false);
    }
  });

  test("encHash mirror: keccak256(bcs(encs)) mod r of the four ciphertexts finish inserts", () => {
    assert.ok(encDigest(ENCS) >= R);
    assert.equal(saleInput(C).encHash, encHash(ENCS));
    assert.notEqual(encHash([ENCS[1], ENCS[0], ENCS[2], ENCS[3]]), encHash(ENCS));
  });

  test("each tampered public signal is rejected, and so is a private input moved under fixed publics", async () => {
    const pub = pubOf(honest);
    await witness(checker, { ...honest, pub });
    for (let i = 0; i < PUBLICS.length; i++)
      await expectWitnessFail(checker, { ...honest, pub: at(pub, i, (pub[i] + 1n) % R) });
    const moved = [
      { price: honest.price + 1n, base: honest.price + 1n },
      { postSalt: honest.postSalt + 1n },
      { sellerPk: 99n },
      { sellerSecret: 99n },
      { padPk: 99n },
      { dummySeed: 99n },
      { eph: 5n },
      { relayerField: 1n },
      { encHash: honest.encHash + 1n },
    ];
    for (const change of moved) await expectWitnessFail(checker, { ...honest, ...change, pub });
  });
});
