// ReclaimColl mutant list (MUT-SS). Each entry is one edit of a scratch copy; nothing here touches the tree.
// `by` names the check in mutants.checks.mjs that must turn red; without it any check may.
// `equivalent: true` means equivalent in witnesses: no input is accepted by the mutant and refused by the
// merged circuit, or yields other public signals. `reason` cites the file:line that forces it.
// encHash is bound by hc.inputs[8] alone, so the mutants that unbind that slot must be KILLED.

import { JS4_MUTANTS } from "../joinsplit/mutants.mjs";
import { reclaimCollChecks } from "./mutants.checks.mjs";
import { KIT_ENCS, NO_RELAYER, encHash } from "./ref.mjs";

const RC = "reclaim_coll/reclaim_coll.circom";
const LOCK = "lib/lock.circom";
const NOTE = "lib/note.circom";
const PAD = "lib/pad.circom";

const OTHER = "accepted: other loan, owner, amount, output, relayer and ephemeral";
const PADS = "accepted: other pads and dummy seed";
const BIG = "refused: lock and output of 2^64";
const ENCS = ["accepted: other ciphertexts", "accepted: ciphertext hash r - 1"];
const SLOT = "    hc.inputs[8] <== encHash;\n";
const PIN = `relayer_fee === 0 (${RC}:80)`;
const NO_FEE = `base === 0 (${RC}:81) makes rateCap 0 (lib/fee_lane.circom:108), so the unchanged FeeLane forces lane.fee 0 (fee ranged lib/fee_lane.circom:105, feeCap.out === 1 lib/fee_lane.circom:116)`;
const SAME_AMOUNT = `collAmt === outAmt + lane.fee + relayer_fee (${RC}:97) with lane.fee 0 (${RC}:81, lib/fee_lane.circom:116) and ${PIN} makes collAmt equal outAmt`;
const BALANCE = " === outAmt + lane.fee + relayer_fee;\n";

const at =
  (file) =>
  (id, edits, more = {}) => ({ id, file, edits, ...more });
const m = at(RC);
const lock = at(LOCK);
const note = at(NOTE);
const by = (...names) => ({ by: names });
const same = (reason) => ({ equivalent: true, reason });
const drop = (line) => [[line, ""]];
const part = (find, replace) => [[find, replace]];
const wire = (to, from, other) => [[`    ${to} <== ${from};\n`, `    ${to} <== ${other};\n`]];
const swap = (a, b, x, y) => [
  [`    ${a} <== ${x};\n    ${b} <== ${y};\n`, `    ${a} <== ${y};\n    ${b} <== ${x};\n`],
];

// One mutant per hash term (the term set to 0, or to 1 where it already is 0) and one per neighbour pair.
function hashTerms(make, prefix, component, terms, more = {}) {
  const slot = (k) => `${component}.inputs[${k}]`;
  const unbound = terms.map((from, k) =>
    make(`${prefix}-${k}-unbound`, wire(slot(k), from, from === "0" ? "1" : "0"), more[k] ?? {}),
  );
  const swapped = terms
    .slice(1)
    .map((from, k) => make(`${prefix}-${k}-${k + 1}-swapped`, swap(slot(k), slot(k + 1), terms[k], from)));
  return [...unbound, ...swapped];
}

const LEAF = [
  m("loan-key-echo-zero", wire("loanKeyPub", "loan_key", "0")),
  m("loan-key-echo-is-amount", wire("loanKeyPub", "loan_key", "collAmt")),
  m("owner-key-unbound", wire("owner.sk", "borrowerSk", "0")),
  m("leaf-amount-unbound", wire("L.collAmt", "collAmt", "0")),
  m("leaf-loan-key-unbound", wire("L.loanKey", "loan_key", "0")),
  m("leaf-amount-loan-key-swapped", swap("L.collAmt", "L.loanKey", "collAmt", "loan_key")),
  m("leaf-owner-is-secret-key", wire("L.borrowerPk", "owner.pk", "borrowerSk")),
  m("leaf-owner-unbound", wire("L.borrowerPk", "owner.pk", "0")),
  m("leaf-blind-unbound", wire("L.collBlind", "collBlind", "0")),
  m("lock-is-lock-pk", wire("lock", "L.note", "L.lockPk")),
  ...hashTerms(m, "null", "n", ["DOM_CNULL()", "loan_key", "L.note"]),
  m("null-domain-lnull", wire("n.inputs[0]", "DOM_CNULL()", "DOM_LNULL()")),
  m("null-is-lock", wire("N", "n.out", "L.note")),
  m("null-loan-key-is-enc-hash", wire("n.inputs[1]", "loan_key", "encHash")),
  m("dummy-seed-unbound", wire("dn.seed", "dummySeed", "0")),
  m("dummy-is-seed", wire("nDummy", "dn.out", "dummySeed"), by(PADS)),
  m("dummy-is-null", wire("nDummy", "dn.out", "n.out")),
];

const FEE = [
  m(
    "relayer-fee-pin-off",
    drop("    relayer_fee === 0;\n"),
    by("refused: relayer fee 1 taken from the output"),
  ),
  m(
    "base-free",
    drop("    base === 0;\n"),
    by("refused: fee base 100 at 10 percent", "refused: fee base 100 with the fee off"),
  ),
  m(
    "lane-base-zero",
    wire("lane.base", "base", "0"),
    same(`base === 0 (${RC}:81) stays, so every accepted input already wires 0 into lane.base (${RC}:83)`),
  ),
  m("lane-bps-zero", wire("lane.fee_bps", "fee_bps", "0"), by("fixture: reclaim_fee_bps37")),
  m("lane-min-zero", wire("lane.fee_min", "fee_min", "0"), by("fixture: reclaim_fee_cap_bps1000")),
  m("lane-max-zero", wire("lane.fee_max", "fee_max", "0"), by("fixture: reclaim_fee_bps37")),
  m("lane-min-max-swapped", swap("lane.fee_min", "lane.fee_max", "fee_min", "fee_max")),
  m("lane-fee-pk-zero", wire("lane.fee_pk", "fee_pk", "0")),
  m("lane-treasury-xy-swapped", swap("lane.tX", "lane.tY", "tX", "tY")),
  m("lane-salt-zero", wire("lane.fee_salt", "fee_salt", "0")),
  m("lane-cfg-version-zero", wire("lane.cfg_version", "cfg_version", "0")),
  m("lane-eph-zero", wire("lane.eph", "eph", "0")),
  m("lane-q-zero", wire("lane.q", "q", "0"), by("refused: fee q 1")),
  m("lane-r-zero", wire("lane.r", "r", "0"), by("refused: fee r 1")),
  m("lane-fee-commit-zero", wire("lane.fee_commit", "fee_commit", "0")),
  m("lane-fee-commit-is-enc-hash", wire("lane.fee_commit", "fee_commit", "encHash")),
];

const VALUE = [
  m(
    "conservation-off",
    drop(`    collAmt${BALANCE}`),
    by("refused: output raised by 1", "refused: output lowered by 1"),
  ),
  m("conservation-no-output", part(BALANCE, " === lane.fee + relayer_fee;\n")),
  m("conservation-no-fee", part(BALANCE, " === outAmt + relayer_fee;\n"), same(NO_FEE)),
  m(
    "conservation-no-relayer-fee",
    part(BALANCE, " === outAmt + lane.fee;\n"),
    same(`${PIN} stays, so the dropped term is 0 in every accepted input`),
  ),
  m("out-amount-unbound", wire("outN.amount", "outAmt", "0")),
  m("out-pk-unbound", wire("outN.pk", "outPk", "0")),
  m("out-blind-unbound", wire("outN.blinding", "outB", "0")),
  m("out-blind-is-enc-hash", wire("outN.blinding", "outB", "encHash")),
  m("out-pk-blind-swapped", swap("outN.pk", "outN.blinding", "outPk", "outB")),
];

const OUT = ["KIND()", "outN.out", "lane.fee_note", "pad0.out", "pad1.out"];
const PADDING = [
  m("pad0-pk-unbound", wire("pad0.pk", "padPk0", "0")),
  m("pad0-blind-unbound", wire("pad0.blinding", "padBlind0", "0")),
  m("pad1-pk-unbound", wire("pad1.pk", "padPk1", "0")),
  m("pad1-blind-unbound", wire("pad1.blinding", "padBlind1", "0")),
  m("pad1-pk-is-pad0-pk", wire("pad1.pk", "padPk1", "padPk0")),
  m("pad0-pk-blind-swapped", swap("pad0.pk", "pad0.blinding", "padPk0", "padBlind0")),
  ...hashTerms(m, "hout", "ho", OUT),
  m("hout-kind-is-2", wire("ho.inputs[0]", "KIND()", "2")),
  m("hout-arity-4", [
    ["    component ho = Poseidon(5);\n", "    component ho = Poseidon(4);\n"],
    ...drop("    ho.inputs[4] <== pad1.out;\n"),
  ]),
  m("hout-is-lock", wire("hOut", "ho.out", "L.note")),
];

const CTX = [
  "KIND()",
  "loan_key",
  "fee_commit",
  "lane.ephX",
  "lane.ephY",
  "lane.fee_ct",
  "relayerField",
  "relayer_fee",
  "encHash",
];
const CONTEXT = [
  ...hashTerms(m, "hctx", "hc", CTX, {
    7: same(`${PIN} stays, so every accepted input already hashes 0 in this slot`),
  }),
  m("hctx-kind-is-2", wire("hc.inputs[0]", "KIND()", "2")),
  m("hctx-loan-key-const", wire("hc.inputs[1]", "loan_key", String(0x1234)), by(OTHER)),
  m("hctx-relayer-const", wire("hc.inputs[6]", "relayerField", String(NO_RELAYER)), by(OTHER)),
  m("hctx-relayer-fee-is-7", wire("hc.inputs[7]", "relayer_fee", "7"), by("fixture: reclaim_fee_off")),
  m("hctx-relayer-is-enc-hash", wire("hc.inputs[6]", "relayerField", "encHash")),
  m("hctx-arity-8", [
    ["    component hc = Poseidon(9);\n", "    component hc = Poseidon(8);\n"],
    ...drop(SLOT),
  ]),
  m("hctx-enc-hash-const", wire("hc.inputs[8]", "encHash", String(encHash(KIT_ENCS))), by(...ENCS)),
  m("hctx-enc-hash-is-loan-key", wire("hc.inputs[8]", "encHash", "loan_key")),
  m("hctx-enc-hash-is-relayer", wire("hc.inputs[8]", "encHash", "relayerField")),
  m("hctx-enc-hash-is-fee-commit", wire("hc.inputs[8]", "encHash", "fee_commit")),
  m(
    "enc-hash-ranged",
    part(SLOT, `${SLOT}    component encR = U64();\n    encR.in <== encHash;\n`),
    by(ENCS[1]),
  ),
  m("hctx-is-null", wire("hCtx", "hc.out", "n.out")),
];

const COLL_LEAF = [
  lock(
    "coll-range-off",
    wire("amt.in", "collAmt", "0"),
    same(`${SAME_AMOUNT}, which Note ranges (${NOTE}:15)`),
  ),
  ...hashTerms(lock, "coll-pk", "pk", ["DOM_LOCK_COLL()", "loanKey", "borrowerPk", "0"]),
  lock("coll-pk-domain-lock", wire("pk.inputs[0]", "DOM_LOCK_COLL()", "DOM_LOCK()")),
  ...hashTerms(lock, "coll-note", "n", ["collAmt", "pk.out", "collBlind"]),
  lock("coll-note-is-lock-pk", wire("note", "n.out", "pk.out")),
];

const NOTES = [
  note("note-pk-key-unbound", wire("h.inputs[0]", "sk", "0")),
  note("note-pk-is-secret-key", wire("pk", "h.out", "sk")),
  note("note-amount-unbound", wire("h.inputs[0]", "amount", "0")),
  note("note-out-is-pk", wire("out", "h.out", "pk")),
];

const pad = at(PAD);
const PAD_LIB = [
  pad("pad-amount-one", wire("h.inputs[0]", "0", "1")),
  pad("pad-pk-unbound", wire("h.inputs[1]", "pk", "0")),
  pad("pad-blind-unbound", wire("h.inputs[2]", "blinding", "0")),
  pad("dummy-domain-unbound", wire("h.inputs[0]", "DOM_DUMMY()", "0")),
  pad("dummy-domain-cnull", wire("h.inputs[0]", "DOM_DUMMY()", "DOM_CNULL()")),
  pad("dummy-hash-seed-unbound", wire("h.inputs[1]", "seed", "0")),
];

const SHARED_MORE = {
  "note-range-off": same(`${SAME_AMOUNT}, which CollLockNote ranges (${LOCK}:98)`),
  "u64-is-65-bits": by(BIG),
};
const SHARED = JS4_MUTANTS.filter((x) => x.id in SHARED_MORE || x.id === "note-pk-blind-swapped").map(
  ({ id, file, edits }) => ({ id, file, edits, ...SHARED_MORE[id] }),
);

export const RECLAIM_COLL_MUTANTS = [
  ...LEAF,
  ...FEE,
  ...VALUE,
  ...PADDING,
  ...CONTEXT,
  ...COLL_LEAF,
  ...NOTES,
  ...PAD_LIB,
  ...SHARED,
];

export const RECLAIM_COLL = {
  main: RC,
  nPublic: 6,
  mutants: RECLAIM_COLL_MUTANTS,
  checks: reclaimCollChecks,
  scratch: "/srv/essey/wt/MUTSS-mut/reclaim_coll",
  sources: ["lib", "reclaim_coll"],
};
