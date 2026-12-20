import { readFileSync } from "node:fs";
import { join } from "node:path";
import { before, describe, test } from "node:test";
import assert from "node:assert/strict";
import { DOM, R, feeBundle, loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import {
  compileMutant,
  domainReturn,
  fixtureDoc,
  loadFixtures,
  poolSource,
  poseidonArities,
  proveBig,
} from "../joinsplit/harness.mjs";
import {
  EXT_TRANSFER,
  EXT_WITHDRAW,
  FRESH,
  JS4_FEES,
  JS4_SPECS,
  NO_ADDRESS,
  PUBLIC_ORDER,
  RELAYER,
  extHash,
  js4Case,
  js4Cases,
} from "../joinsplit/ref.mjs";
import { BUILD, CIR, REPO, compile, expectWitnessFail, signal, witness } from "./kit.mjs";

const JS4 = join(CIR, "joinsplit/js4.circom");
const FIXTURES = join(CIR, "joinsplit/fixtures.json");
const OUTS = ["rootOut", "n0Out", "n1Out", "hOut", "hCtx"];
const U64 = 1n << 64n;
const WIDE = 1_000_000_000n;

describe("A07 JS4", { timeout: 900_000 }, () => {
  let C;
  let built;
  let cases;

  const publicsOf = (b, w) => OUTS.map((name) => signal(b, w, name));
  const feeInputs = (spec) => feeBundle(C, spec).inputs;

  // Real circuit refuses `bad`; the circuit with one constraint removed takes it.
  async function onlyThisConstraintStops(name, edits, bad) {
    await expectWitnessFail(built, bad);
    const mutant = compileMutant(JS4, name, edits);
    await witness(mutant, bad);
  }

  before(async () => {
    C = await loadCrypto();
    cases = js4Cases(C);
    built = compile(JS4, join(BUILD, "a07-js4"));
  });

  test("js4_public_len_le_8: 5 publics in pool order, under 2^17 constraints, Poseidon arity <= 16", () => {
    console.log("A07 JS4 constraints", built.counts);
    assert.equal(built.counts.publicInputs, 0);
    assert.equal(built.counts.publicOutputs, 5);
    assert.ok(built.counts.nPublic <= 8);
    assert.ok(built.counts.total < 2 ** 17, `constraints ${built.counts.total}`);
    const arities = poseidonArities(JS4);
    console.log(
      "A07 JS4 Poseidon arities",
      [...new Set(arities)].sort((a, b) => a - b),
    );
    assert.ok(arities.length > 0 && arities.every((n) => n <= 16));
    assert.equal(DOM.JS, domainReturn("DOM_JS"));
    assert.equal(DOM.JSO, domainReturn("DOM_JSO"));
  });

  test("the committed fixtures are what the reference produces", () => {
    assert.deepEqual(loadFixtures(FIXTURES), fixtureDoc("js4", 10, PUBLIC_ORDER, cases));
    assert.deepEqual(Object.keys(cases), Object.keys(JS4_FEES));
    for (const [name, fee] of Object.entries(JS4_FEES)) assert.equal(cases[name].fee, fee, name);
  });

  test("every fixture satisfies the circuit and yields the reference publics", async () => {
    for (const [name, c] of Object.entries(cases)) {
      const w = await witness(built, c.input);
      assert.deepEqual(publicsOf(built, w), c.publics, name);
    }
  });

  test("js4_fold_matches_move: pool.move folds the same rows in the same order", () => {
    const pool = poolSource();
    const expected = [
      "poseidon_bn254(&vector[domains::dom_jso(), out0, out1, fee_note, pad])",
      "poseidon_bn254(&vector[ domains::dom_js(), public_amount, ext_hash, fee_commit, eph_x, eph_y, fee_ct, cfg_version, relayer_fee, ])",
      "let ext = ext_hash(relayer_fee, recipient, relayer, 0, kind);",
      "let h_out = h_out_js(outs[0], outs[1], outs[2], outs[3]);",
      "let h_ctx = h_ctx_js( public_amount, ext, commit, eph_x, eph_y, fee_ct, version, relayer_fee as u256, );",
      "pay(p, relayer_fee, relayer, ctx);",
      "pack(&vector[root, n0, n1, h_out, h_ctx])",
      "const EXT_TRANSFER: u8 = 1;",
      "const EXT_WITHDRAW: u8 = 2;",
      "if (amount == 0) 0 else domains::r() - (amount as u256)",
    ];
    for (const line of expected) assert.ok(pool.includes(line), `pool.move no longer has: ${line}`);
    const c = cases.withdraw_bps100;
    const m = c.move;
    assert.equal(C.H([DOM.JSO, m.outs[0], m.outs[1], m.outs[2], m.outs[3]]), c.publics[3]);
    const ext = { relayerFee: 0n, recipient: FRESH, relayer: NO_ADDRESS, nonceOrRound: 0n };
    assert.equal(m.ext_hash, extHash({ ...ext, kind: EXT_WITHDRAW }));
    assert.notEqual(m.ext_hash, extHash({ ...ext, kind: EXT_TRANSFER }));
    assert.equal(m.public_amount, R - m.amount);
    const rows = [DOM.JS, m.public_amount, m.ext_hash, m.fee_commit, m.eph_x, m.eph_y, m.fee_ct];
    assert.equal(C.H([...rows, m.cfg_version, m.relayer_fee]), c.publics[4]);
  });

  test("the reference extHash is the SDK's and the one ext_tests.move asserts", async () => {
    const { tsImport } = await import("tsx/esm/api");
    const sdk = await tsImport(join(REPO, "packages/sdk-v3/src/v3/ext.ts"), import.meta.url);
    const move = readFileSync(join(REPO, "move/v3/pool/tests/ext_tests.move"), "utf8");
    const withdraw = { relayerFee: 0n, recipient: FRESH, relayer: RELAYER, nonceOrRound: 0n, kind: 2 };
    const vectors = [
      [withdraw, 1375616822908363561948847109310681712252433696391041244513041308516869597944n],
      [{ ...withdraw, relayer: NO_ADDRESS }, null],
      [{ ...withdraw, recipient: NO_ADDRESS, kind: 1 }, null],
      [{ ...withdraw, recipient: `0x${"ff".repeat(32)}` }, null],
      [{ ...withdraw, relayerFee: 7n }, null],
      [
        {
          relayerFee: 7n,
          recipient: `0x${"11".repeat(31)}22`,
          relayer: `0x${"0a".repeat(32)}`,
          nonceOrRound: 0x0102030405060708n,
          kind: 200,
        },
        20900075004989896527024502699671543624057797385823538175246756765019712490827n,
      ],
    ];
    for (const [ext, pinned] of vectors) {
      const mine = extHash(ext);
      assert.equal(mine, sdk.extHash(ext));
      if (pinned === null) continue;
      assert.equal(mine, pinned);
      assert.ok(move.includes(`${pinned},`), `ext_tests.move does not assert ${pinned}`);
    }
    assert.equal(sdk.NO_ADDRESS, NO_ADDRESS);
    assert.equal(BigInt(sdk.EXT_TRANSFER), EXT_TRANSFER);
    assert.equal(BigInt(sdk.EXT_WITHDRAW), EXT_WITHDRAW);
    for (const c of Object.values(cases)) {
      const m = c.move;
      const ext = { relayerFee: m.relayer_fee, recipient: m.recipient, relayer: m.relayer, nonceOrRound: 0n };
      assert.equal(m.ext_hash, sdk.extHash({ ...ext, kind: Number(m.ext_kind) }));
    }
  });

  // Ruling 2. The prover keeps the 7 in out1 and tells the circuit the relayer fee is 0, while
  // the caller still hands pool.move a fee of 7 (same ext). Only hCtx's ninth term sees that.
  test("js4_relayer_fee_bound: a witness fee other than the fee Move pays moves hCtx", async () => {
    const honest = cases.withdraw_relayer_fee;
    const cheat = cases.withdraw_relayer_fee_witness0;
    assert.equal(honest.input.relayer_fee, 7n);
    assert.equal(cheat.input.relayer_fee, 0n);
    assert.equal(cheat.input.extHash, honest.input.extHash);
    assert.equal(cheat.input.outAmount1, honest.input.outAmount1 + 7n);
    assert.equal(cheat.move.relayer_fee, 7n);

    const m = cheat.move;
    const rows = [DOM.JS, m.public_amount, m.ext_hash, m.fee_commit, m.eph_x, m.eph_y, m.fee_ct];
    const moveCtx = C.H([...rows, m.cfg_version, m.relayer_fee]);
    assert.equal(honest.publics[4], moveCtx);
    const real = publicsOf(built, await witness(built, cheat.input));
    assert.notEqual(real[4], moveCtx);
    assert.equal(real[4], C.H([...rows, m.cfg_version, 0n]));

    const unbound = compileMutant(JS4, "relayer-fee-unbound", [
      ["    component hc = Poseidon(9);\n", "    component hc = Poseidon(8);\n"],
      ["    hc.inputs[8] <== relayer_fee;\n", ""],
    ]);
    const old = publicsOf(unbound, await witness(unbound, cheat.input));
    const oldHonest = publicsOf(unbound, await witness(unbound, honest.input));
    assert.equal(old[4], oldHonest[4]);
    assert.equal(old[4], C.H([...rows, m.cfg_version]));
  });

  test("js4_transfer_base0 and js4_fee_zero_note_present", async () => {
    const charged = cases.transfer_bps100_base0;
    assert.equal(charged.input.fee_bps, 100n);
    assert.equal(charged.input.base, 0n);
    assert.equal(charged.fee, 0n);
    const sum = charged.input.inAmount[0] + charged.input.inAmount[1];
    assert.equal(charged.input.outAmount0 + charged.input.outAmount1, sum);
    const zeroFeeNote = feeBundle(C, { base: 0n, bps: 100n, feeMin: 0n, feeMax: WIDE }).fee_note;
    assert.equal(charged.move.outs[2], zeroFeeNote);
    assert.notEqual(zeroFeeNote, 0n);
    assert.notEqual(cases.withdraw_fee0.move.outs[2], 0n);

    const dodge = {
      ...cases.withdraw_bps100.input,
      ...feeInputs({ base: 0n, bps: 100n, feeMin: 0n, feeMax: WIDE }),
    };
    dodge.outAmount1 += cases.withdraw_bps100.fee;
    await onlyThisConstraintStops("base", [["    base === wd;\n", ""]], dodge);
  });

  test("js4_withdraw_conserves", async () => {
    const c = cases.withdraw_bps100;
    const i = c.input;
    assert.equal(i.inAmount[0] + i.inAmount[1], i.outAmount0 + i.outAmount1 + c.fee + i.wd + i.relayer_fee);
    const rf = cases.transfer_relayer_fee.input;
    assert.equal(rf.inAmount[0] + rf.inAmount[1], rf.outAmount0 + rf.outAmount1 + 7n);

    await expectWitnessFail(built, { ...i, outAmount1: i.outAmount1 + 1n });
    await expectWitnessFail(built, { ...i, outAmount1: i.outAmount1 + c.fee });
    await onlyThisConstraintStops(
      "conservation",
      [["    js.sumIns + publicAmount === outAmount0 + outAmount1 + lane.fee + relayer_fee;\n", ""]],
      { ...i, outAmount0: i.outAmount0 + 1_000n },
    );
  });

  test("the withdraw flag is boolean and pins publicAmount to -wd", async () => {
    const t = cases.transfer_fee0.input;
    const w = cases.withdraw_bps100.input;

    await onlyThisConstraintStops("bool", [["    wB.in <== withdraw;", "    wB.in <== 0;"]], {
      ...t,
      withdraw: 2n,
    });
    await onlyThisConstraintStops(
      "transfer-public-amount",
      [["    (1 - withdraw) * publicAmount === 0;\n", ""]],
      { ...t, publicAmount: 5n, outAmount1: t.outAmount1 + 5n },
    );
    await onlyThisConstraintStops("transfer-wd", [["    (1 - withdraw) * wd === 0;\n", ""]], {
      ...t,
      wd: 100n,
      base: 100n,
    });
    const underBase = {
      ...w,
      ...feeInputs({ base: 1n, bps: 100n, feeMin: 0n, feeMax: WIDE }),
      wd: 1n,
      outAmount1: w.outAmount1 + cases.withdraw_bps100.fee,
    };
    await onlyThisConstraintStops(
      "withdraw-public-amount",
      [["    withdraw * (publicAmount + wd) === 0;\n", ""]],
      underBase,
    );
    await expectWitnessFail(built, { ...w, publicAmount: w.wd });
  });

  test("js4_fee_bps_100_correct, js4_fee_clamp_min_max, fee switch at 0 and at the 10% cap", async () => {
    assert.equal(cases.withdraw_fee0.fee, 0n);
    assert.equal(cases.withdraw_bps100.fee, 1_000n);
    assert.equal(cases.withdraw_cap_bps1000.fee, cases.withdraw_cap_bps1000.input.wd / 10n);
    assert.equal(cases.withdraw_clamp_min.fee, 5_000n);
    assert.equal(cases.withdraw_clamp_max.fee, 300n);
    const base = JS4_SPECS.withdraw_bps100;
    const over = js4Case(C, { ...base, fee: { bps: 1001n, feeMin: 0n, feeMax: WIDE } });
    await expectWitnessFail(built, over.input);
    const flat = js4Case(C, { ...base, fee: { bps: 100n, feeMin: 10_001n, feeMax: WIDE } });
    assert.equal(flat.fee, 10_001n);
    await expectWitnessFail(built, flat.input);
    const i = cases.withdraw_bps100.input;
    await expectWitnessFail(built, { ...i, q: i.q + 1n, outAmount1: i.outAmount1 - 1n });
  });

  test("js4_fee_wrong_commit_fails", async () => {
    const c = cases.withdraw_bps100;
    await expectWitnessFail(built, { ...c.input, fee_commit: c.input.fee_commit + 1n });
    const free = feeBundle(C, { base: c.input.wd, bps: 0n, feeMin: 0n, feeMax: WIDE });
    assert.notEqual(free.fee_commit, c.input.fee_commit);
    await expectWitnessFail(built, {
      ...c.input,
      ...free.inputs,
      fee_commit: c.input.fee_commit,
      outAmount1: c.input.outAmount1 + c.fee,
    });
    await expectWitnessFail(built, { ...c.input, fee_pk: c.input.fee_pk + 1n });
    await expectWitnessFail(built, { ...c.input, cfg_version: c.input.cfg_version + 1n });
  });

  test("js4_amount_2pow64_fails", async () => {
    const i = cases.transfer_fee0.input;
    const sum = i.inAmount[0] + i.inAmount[1];
    await expectWitnessFail(built, { ...i, outAmount0: U64, outAmount1: (sum - U64 + R) % R });
    await expectWitnessFail(built, { ...i, outAmount0: R - 1n, outAmount1: sum + 1n });
    const w = cases.withdraw_fee0.input;
    await expectWitnessFail(built, {
      ...w,
      wd: U64,
      base: U64,
      publicAmount: R - U64,
      outAmount1: (w.outAmount1 + w.wd - U64 + R) % R,
    });
    await onlyThisConstraintStops(
      "relayer-fee-range",
      [["    component rf = Range(64);\n    rf.in <== relayer_fee;\n", ""]],
      { ...i, relayer_fee: R - 10n, outAmount1: i.outAmount1 + 10n },
    );
  });

  test("js4_withdraw_base_2pow64_fails: accepted at 2^64 - 1, refused at 2^64", async () => {
    const half = { amount: U64 / 2n, sk: 2n, blind: 3n };
    const ins = [half, { ...half, sk: 4n, blind: 5n }];
    const shape = { ...JS4_SPECS.withdraw_fee0, ins, out0: { amount: 0n, pk: 21n, blind: 22n } };
    const edge = js4Case(C, { ...shape, wd: U64 - 1n });
    assert.equal(edge.input.outAmount1, 1n);
    assert.deepEqual(publicsOf(built, await witness(built, edge.input)), edge.publics);

    const over = js4Case(C, { ...shape, wd: U64 });
    assert.equal(over.input.base, U64);
    assert.equal(over.input.publicAmount, R - U64);
    assert.equal(over.input.outAmount1, 0n);
    assert.ok(over.input.inAmount.every((a) => a < U64));
    await expectWitnessFail(built, over.input);
  });

  test("js4_dup_nullifier_fails", async () => {
    const i = cases.transfer_fee0.input;
    const twice = {
      ...i,
      n1: i.n0,
      inAmount: [i.inAmount[0], i.inAmount[0]],
      inPrivateKey: [i.inPrivateKey[0], i.inPrivateKey[0]],
      inBlinding: [i.inBlinding[0], i.inBlinding[0]],
      inPathIndices: [i.inPathIndices[0], i.inPathIndices[0]],
      inPathElements: [i.inPathElements[0], i.inPathElements[0]],
      outAmount1: 2n * i.inAmount[0] - i.outAmount0,
    };
    await expectWitnessFail(built, twice);
    await expectWitnessFail(built, { ...i, n0: i.n0 + 1n });
    await expectWitnessFail(built, { ...i, inPrivateKey: [i.inPrivateKey[0] + 1n, i.inPrivateKey[1]] });
  });

  test("js4_unknown_path_fails, and a zero-amount input skips the root check", async () => {
    const i = cases.transfer_fee0.input;
    const badPath = i.inPathElements.map((row) => [...row]);
    badPath[0][3] += 1n;
    await expectWitnessFail(built, { ...i, inPathElements: badPath });
    await expectWitnessFail(built, { ...i, root: i.root + 1n });

    const z = cases.withdraw_zero_input;
    assert.equal(z.input.inAmount[1], 0n);
    const junk = z.input.inPathElements.map((row) => [...row]);
    junk[1][3] += 1n;
    const w = await witness(built, { ...z.input, inPathElements: junk });
    assert.deepEqual(publicsOf(built, w), z.publics);
    const junk0 = z.input.inPathElements.map((row) => [...row]);
    junk0[0][3] += 1n;
    await expectWitnessFail(built, { ...z.input, inPathElements: junk0 });
  });

  test("js4_pad_zero, and hOut / hCtx bind every row", async () => {
    const c = cases.withdraw_bps100;
    const i = c.input;
    const m = c.move;
    assert.equal(m.outs[3], C.H([0n, i.padPk, i.padBlind]));
    assert.notEqual(m.outs[3], C.H([1n, i.padPk, i.padBlind]));

    const base = await witness(built, i);
    const [, , , hOut, hCtx] = publicsOf(built, base);
    const changes = [
      [{ extHash: i.extHash + 1n }, false, true],
      [{ padBlind: i.padBlind + 1n }, true, false],
      [{ padPk: i.padPk + 1n }, true, false],
      [{ outPk0: i.outPk0 + 1n }, true, false],
      [{ outBlind1: i.outBlind1 + 1n }, true, false],
      [{ outAmount0: i.outAmount0 + 1n, outAmount1: i.outAmount1 - 1n }, true, false],
      [{ eph: i.eph + 1n }, true, true],
      [{ relayer_fee: 1n, outAmount1: i.outAmount1 - 1n }, true, true],
    ];
    for (const [patch, outMoves, ctxMoves] of changes) {
      const got = publicsOf(built, await witness(built, { ...i, ...patch }));
      assert.equal(got[3] !== hOut, outMoves, `hOut ${Object.keys(patch)}`);
      assert.equal(got[4] !== hCtx, ctxMoves, `hCtx ${Object.keys(patch)}`);
    }
  });

  test("js4_honest_verifies: Groth16 publics are [root, n0, n1, hOut, hCtx]", async () => {
    const c = cases.withdraw_bps100;
    const proved = await proveBig(built, c.input);
    assert.equal(proved.ok, true);
    assert.equal(proved.nPublic, 5);
    assert.deepEqual(proved.publicSignals.map(BigInt), c.publics);

    const [root, n0, n1, hOut, hCtx] = c.publics;
    assert.equal(proved.verifyWith([hOut, hCtx, root, n0, n1]), false);
    assert.equal(proved.verifyWith([root, n1, n0, hOut, hCtx]), false);
    const transferCtx = C.H([
      DOM.JS,
      0n,
      cases.transfer_fee0.move.ext_hash,
      c.move.fee_commit,
      c.move.eph_x,
      c.move.eph_y,
      c.move.fee_ct,
      c.move.cfg_version,
      0n,
    ]);
    assert.equal(proved.verifyWith([root, n0, n1, hOut, transferCtx]), false);
    for (let k = 0; k < 5; k++) {
      const bumped = [...c.publics];
      bumped[k] = (bumped[k] + 1n) % R;
      assert.equal(proved.verifyWith(bumped), false, `public ${PUBLIC_ORDER[k]}`);
    }
  });
});
