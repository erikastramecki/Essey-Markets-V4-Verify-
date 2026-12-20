// Reference for circuits/v3/joinsplit/js4.circom and the fold pool.move joinsplit recomputes.
// Poseidon is circomlibjs (SP-02: equal to sui::poseidon::poseidon_bn254 on arities 1-16).

import { createRequire } from "node:module";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { DOM, R, commitmentOf, feeBundle, nullifierOf } from "../../../scripts/v3/spikes/crypto.mjs";

const require = createRequire(import.meta.url);
const HERE = dirname(fileURLToPath(import.meta.url));
const { keccak256 } = require(join(HERE, "../node_modules/js-sha3"));

export const LEVELS = 20;
export const EXT_TRANSFER = 1n;
export const EXT_WITHDRAW = 2n;
export const PUBLIC_ORDER = ["root", "n0", "n1", "hOut", "hCtx"];
export const NO_ADDRESS = `0x${"0".repeat(64)}`;
// The addresses move/v3/pool/tests/harness.move names FRESH and RELAYER.
export const FRESH = "0xf2e5";
export const RELAYER = "0xe1a7";
// privacy_v3::merkle_tree zero_leaf. A fixture root is then a root the Move tree really reaches.
export const ZERO_LEAF = BigInt(`0x${keccak256("tornado")}`) % R;

function le64(v) {
  const out = new Uint8Array(8);
  new DataView(out.buffer).setBigUint64(0, BigInt(v), true);
  return out;
}

function addressBytes(address) {
  const hex = address.replace(/^0x/i, "").padStart(64, "0");
  if (!/^[0-9a-fA-F]{64}$/.test(hex)) throw new Error(`${address} is not a 32-byte address`);
  return Buffer.from(hex, "hex");
}

// Mirror of packages/sdk-v3/src/v3/ext.ts extHash, which is pool.move ext_hash:
// keccak256(bcs(Ext { relayer_fee, recipient, relayer, nonce_or_round, kind })) mod R.
export function extHash({ relayerFee, recipient, relayer, nonceOrRound, kind }) {
  const bytes = new Uint8Array([
    ...le64(relayerFee),
    ...addressBytes(recipient),
    ...addressBytes(relayer),
    ...le64(nonceOrRound),
    Number(kind),
  ]);
  return BigInt(`0x${keccak256(bytes)}`) % R;
}

// The two input notes as the first pair of a pool tree, the shape one pool::deposit leaves.
export function spend(C, ins) {
  const notes = ins.map((n) => commitmentOf(C, n.amount, n.sk, n.blind));
  const paths = [[notes[1]], [notes[0]]];
  let node = C.H(notes);
  let zero = ZERO_LEAF;
  for (let k = 1; k < LEVELS; k++) {
    zero = C.H([zero, zero]);
    paths[0].push(zero);
    paths[1].push(zero);
    node = C.H([node, zero]);
  }
  return {
    notes,
    input: {
      root: node,
      n0: nullifierOf(C, notes[0], ins[0].sk, 0n),
      n1: nullifierOf(C, notes[1], ins[1].sk, 1n),
      inAmount: ins.map((n) => n.amount),
      inPrivateKey: ins.map((n) => n.sk),
      inBlinding: ins.map((n) => n.blind),
      inPathIndices: [0n, 1n],
      inPathElements: paths,
    },
  };
}

export function publicAmountOf(withdrawAmount) {
  return withdrawAmount === 0n ? 0n : R - withdrawAmount;
}

// out1's amount is whatever conserves: sum(in) - wd - fee - witnessFee - out0.
// `relayerFee` is what the caller hands pool.move (in ext and paid out). `witnessFee` is what the
// prover gives the circuit. They differ only in the case that shows a mismatch cannot verify.
export function js4Case(C, spec) {
  const { ins, out0, out1, pad, wd = 0n, relayerFee = 0n, fee: feeSpec = {} } = spec;
  const witnessFee = spec.witnessFee ?? relayerFee;
  const recipient = wd === 0n ? NO_ADDRESS : FRESH;
  const relayer = relayerFee === 0n ? NO_ADDRESS : RELAYER;
  const { notes, input: js } = spend(C, ins);
  const fee = feeBundle(C, { base: wd, ...feeSpec });
  const outAmount1 = ins[0].amount + ins[1].amount - wd - fee.fee - witnessFee - out0.amount;
  if (outAmount1 < 0n) throw new Error("inputs do not cover the outputs");
  const publicAmount = publicAmountOf(wd);
  const kind = wd === 0n ? EXT_TRANSFER : EXT_WITHDRAW;
  const ext = extHash({ relayerFee, recipient, relayer, nonceOrRound: 0n, kind });
  const leaves = [
    C.H([out0.amount, out0.pk, out0.blind]),
    C.H([outAmount1, out1.pk, out1.blind]),
    fee.fee_note,
    C.H([0n, pad.pk, pad.blind]),
  ];
  const hOut = C.H([DOM.JSO, ...leaves]);
  const hCtx = C.H([
    DOM.JS,
    publicAmount,
    ext,
    fee.fee_commit,
    fee.ephX,
    fee.ephY,
    fee.fee_ct,
    fee.cfg,
    witnessFee,
  ]);
  return {
    input: {
      ...js,
      publicAmount,
      extHash: ext,
      withdraw: wd === 0n ? 0n : 1n,
      wd,
      outAmount0: out0.amount,
      outPk0: out0.pk,
      outBlind0: out0.blind,
      outAmount1,
      outPk1: out1.pk,
      outBlind1: out1.blind,
      padPk: pad.pk,
      padBlind: pad.blind,
      relayer_fee: witnessFee,
      ...fee.inputs,
    },
    publics: [js.root, js.n0, js.n1, hOut, hCtx],
    move: {
      in_notes: notes,
      outs: leaves,
      eph_x: fee.ephX,
      eph_y: fee.ephY,
      fee_ct: fee.fee_ct,
      fee_commit: fee.fee_commit,
      cfg_version: fee.cfg,
      public_amount: publicAmount,
      amount: wd,
      relayer_fee: relayerFee,
      recipient,
      relayer,
      ext_kind: kind,
      ext_hash: ext,
    },
    fee: fee.fee,
  };
}

const INS = [
  { amount: 600_000n, sk: 2n, blind: 3n },
  { amount: 400_000n, sk: 4n, blind: 5n },
];
const SHAPE = {
  ins: INS,
  out0: { amount: 250_000n, pk: 21n, blind: 22n },
  out1: { pk: 23n, blind: 24n },
  pad: { pk: 12n, blind: 13n },
};
const WD = 100_000n;
const WIDE = 1_000_000_000n;

export const JS4_SPECS = {
  transfer_fee0: { ...SHAPE },
  transfer_bps100_base0: { ...SHAPE, fee: { bps: 100n, feeMin: 0n, feeMax: WIDE } },
  transfer_relayer_fee: { ...SHAPE, relayerFee: 7n },
  withdraw_fee0: { ...SHAPE, wd: WD },
  withdraw_bps100: { ...SHAPE, wd: WD, fee: { bps: 100n, feeMin: 0n, feeMax: WIDE } },
  withdraw_cap_bps1000: { ...SHAPE, wd: WD, fee: { bps: 1000n, feeMin: 0n, feeMax: WIDE } },
  withdraw_clamp_min: { ...SHAPE, wd: WD, fee: { bps: 100n, feeMin: 5_000n, feeMax: WIDE } },
  withdraw_clamp_max: { ...SHAPE, wd: WD, fee: { bps: 100n, feeMin: 0n, feeMax: 300n } },
  withdraw_zero_input: {
    ...SHAPE,
    ins: [INS[0], { amount: 0n, sk: 4n, blind: 5n }],
    wd: WD,
    fee: { bps: 100n, feeMin: 0n, feeMax: WIDE },
  },
  withdraw_relayer_fee: { ...SHAPE, wd: WD, relayerFee: 7n, fee: { bps: 100n, feeMin: 0n, feeMax: WIDE } },
  withdraw_relayer_fee_witness0: {
    ...SHAPE,
    wd: WD,
    relayerFee: 7n,
    witnessFee: 0n,
    fee: { bps: 100n, feeMin: 0n, feeMax: WIDE },
  },
};

export const JS4_FEES = {
  transfer_fee0: 0n,
  transfer_bps100_base0: 0n,
  transfer_relayer_fee: 0n,
  withdraw_fee0: 0n,
  withdraw_bps100: 1_000n,
  withdraw_cap_bps1000: 10_000n,
  withdraw_clamp_min: 5_000n,
  withdraw_clamp_max: 300n,
  withdraw_zero_input: 1_000n,
  withdraw_relayer_fee: 1_000n,
  withdraw_relayer_fee_witness0: 1_000n,
};

export function js4Cases(C) {
  const cases = {};
  for (const [name, spec] of Object.entries(JS4_SPECS)) cases[name] = js4Case(C, spec);
  return cases;
}
