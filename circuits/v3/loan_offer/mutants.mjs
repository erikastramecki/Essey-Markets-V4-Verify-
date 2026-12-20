// LoanOffer mutant list (MUT-LO). Each entry is one edit of a scratch copy; nothing here touches the tree.
// `by` names the check in mutants.checks.mjs that must turn red; without it any check may.
// `equivalent: true` means equivalent in witnesses: no assignment, P' included, is accepted by the mutant and
// refused by the merged circuit, or yields other public signals. `reason` cites the file:line that forces it.

import { readFileSync } from "node:fs";
import { JS4_MUTANTS } from "../joinsplit/mutants.mjs";
import { LOCK_BID } from "../lock_bid/mutants.mjs";
import { loanOfferChecks } from "./mutants.checks.mjs";

const LO = "loan_offer/loan_offer.circom";
const MAIN = "component main {public [root, n0, n1]}";
const HONEST = JSON.parse(readFileSync(new URL("./fixtures.json", import.meta.url), "utf8")).cases
  .offer_below_max.input;
const OTHER = "accepted: other request, offer, keys, change, fee config, ext and relayer fee";
const PUBLICS = "probe: 7 public signals";
const OVER_MAX = "refused: rate one above the maximum";
const IDENTITY = "refused: enc key is the identity";
const BASE_ZERO = `base === 0 (${LO}:163)`;

const REQ = [
  ["principal", "principal"],
  ["max-rate", "max_rate_bps"],
  ["term", "term_ms"],
  ["borrower", "borrowerPk"],
  ["coll-note", "collNote0"],
  ["salt", "salt_req"],
];
const OFFER = [
  ["domain", "DOM_OFFER()"],
  ["rate", "rate_bps"],
  ["salt", "salt"],
  ["lender", "lenderPk"],
  ["enc-hash", "encH.out"],
];
const LOCK_FIELD = [
  ["domain", "DOM_ROUND()"],
  ["loan-key", "loanKey"],
  ["round", "round"],
];
const CTX = [
  ["domain", "DOM_A1()"],
  ["req", "req.out"],
  ["lock-field", "lf.out"],
  ["offer", "offer.out"],
  ["fee-commit", "fee_commit"],
  ["fee-eph-x", "lane.ephX"],
  ["fee-eph-y", "lane.ephY"],
  ["fee-ct", "lane.fee_ct"],
  ["ext", "extHash"],
  ["relayer-fee", "relayer_fee"],
];

const m = (id, edits, more = {}) => ({ id, file: LO, edits, ...more });
const wire = (to, from, other) => [[`    ${to} <== ${from};\n`, `    ${to} <== ${other};\n`]];
const pair = (a, b, x, y, x2, y2) => [
  [`    ${a} <== ${x};\n    ${b} <== ${y};\n`, `    ${a} <== ${x2};\n    ${b} <== ${y2};\n`],
];
const swap = (a, b, x, y) => pair(a, b, x, y, y, x);
const drop = (line) => [[line, ""]];
const twice = (name) => wire(`js.${name}[i]`, `${name}[i]`, `${name}[0]`);
const same = (reason) => ({ equivalent: true, reason });

// Every term set to 0 and every neighbour pair swapped; `pinned` terms also held at the honest
// fixture's value, which only a case with other values can tell apart.
function hashTerms(prefix, component, terms, pinned = [], by = {}) {
  const slot = (k) => `${component}.inputs[${k}]`;
  const more = (id) => (by[id] ? { by: by[id] } : {});
  const unbound = terms.map(([label, from], k) => {
    const id = `${prefix}-${label}-unbound`;
    return m(id, wire(slot(k), from, "0"), more(id));
  });
  const swapped = terms.slice(1).map(([label, from], k) => {
    const id = `${prefix}-${terms[k][0]}-${label}-swapped`;
    return m(id, swap(slot(k), slot(k + 1), terms[k][1], from), more(id));
  });
  const fixed = terms
    .map(([label, from], k) => [label, from, k])
    .filter(([, from]) => pinned.includes(from))
    .map(([label, from, k]) => {
      const id = `${prefix}-${label}-is-the-fixture-value`;
      return m(id, wire(slot(k), from, HONEST[from]), { by: [OTHER], ...more(id) });
    });
  return [...unbound, ...swapped, ...fixed];
}

const JOIN_SPLIT = [
  m("js-root-is-n0", wire("js.root", "root", "n0")),
  m("nullifier-wires-swapped", swap("js.nullifier[0]", "js.nullifier[1]", "n0", "n1")),
  m("in-amount-first-twice", twice("inAmount")),
  m("in-key-first-twice", twice("inPrivateKey")),
  m("in-blinding-first-twice", twice("inBlinding")),
  m("in-index-first-twice", twice("inPathIndices")),
  m("in-path-first-twice", [
    [
      "js.inPathElements[i][j] <== inPathElements[i][j];",
      "js.inPathElements[i][j] <== inPathElements[0][j];",
    ],
  ]),
  m("root-not-public", [[MAIN, "component main {public [n0, n1]}"]]),
  m("n0-not-public", [[MAIN, "component main {public [root, n1]}"]]),
  m("n1-not-public", [[MAIN, "component main {public [root, n0]}"]], { by: [PUBLICS] }),
];

const REQUEST = hashTerms(
  "req",
  "req",
  REQ,
  REQ.map(([, from]) => from),
);

const RATE = [
  m("rate-range-off", wire("rateR.in", "rate_bps", "0"), { by: ["refused: rate_bps -1"] }),
  m("max-rate-range-off", wire("maxR.in", "max_rate_bps", "0"), { by: ["refused: max_rate_bps 2^14"] }),
  m("rate-cap-rate-zero", wire("le.in[0]", "rate_bps", "0"), { by: [OVER_MAX] }),
  m("rate-cap-max-is-14-bits-of-ones", wire("le.in[1]", "max_rate_bps", "16383"), { by: [OVER_MAX] }),
  m("rate-cap-sides-swapped", swap("le.in[0]", "le.in[1]", "rate_bps", "max_rate_bps")),
  m("rate-cap-off", drop("    le.out === 1;\n"), { by: [OVER_MAX] }),
  m("principal-nonzero-reads-one", wire("nz.in", "principal", "1"), { by: ["refused: principal 0"] }),
  m("principal-nonzero-off", drop("    nz.out === 0;\n"), { by: ["refused: principal 0"] }),
];

const ENC_KEY = [
  m("enc-curve-x-zero", wire("on.x", "encX", "0")),
  m("enc-curve-y-one", wire("on.y", "encY", "1")),
  m(
    "enc-curve-check-on-identity",
    pair("on.x", "on.y", "encX", "encY", "0", "1"),
    same(
      `P' is on the curve (${LO}:115) and enc is P' doubled three times by the complete addition law (${LO}:127, ${LO}:128), so enc is on the curve without its own BabyCheck`,
    ),
  ),
  m("enc-identity-x-one", wire("id.x", "encX", "1"), { by: [IDENTITY] }),
  m("enc-identity-y-zero", wire("id.y", "encY", "0"), { by: [IDENTITY] }),
];

// loan_offer.circom:111-128. A wiring edit already refuses the honest key; the three that keep it
// are told apart only by a P' the prover picks, which the hint checks supply.
const SUBGROUP = [
  m("hint-x-reads-y", [["mulByInv8Coord(encX, encY, 0);", "mulByInv8Coord(encX, encY, 1);"]]),
  m("hint-y-reads-x", [["mulByInv8Coord(encX, encY, 1);", "mulByInv8Coord(encX, encY, 0);"]]),
  m("eighth-curve-x-zero", wire("onPrime.x", "encPrimeX", "0")),
  m("eighth-curve-y-one", wire("onPrime.y", "encPrimeY", "1")),
  m("eighth-curve-check-on-identity", pair("onPrime.x", "onPrime.y", "encPrimeX", "encPrimeY", "0", "1"), {
    by: ["hint refused: P' off the curve under the order-2 key"],
  }),
  m("dbl1-x-is-enc", wire("d1.x", "encPrimeX", "encX")),
  m("dbl1-y-is-enc", wire("d1.y", "encPrimeY", "encY")),
  m("dbl2-x-skips-dbl1", wire("d2.x", "d1.xout", "encPrimeX")),
  m("dbl2-y-skips-dbl1", wire("d2.y", "d1.yout", "encPrimeY")),
  m("dbl3-x-skips-dbl2", wire("d3.x", "d2.xout", "d1.xout")),
  m("dbl3-y-skips-dbl2", wire("d3.y", "d2.yout", "d1.yout")),
  m("times8-x-off", drop("    d3.xout === encX;\n"), {
    by: ["hint refused: -P', so 8 * P' has another x"],
  }),
  m("times8-y-off", drop("    d3.yout === encY;\n"), { by: ["hint refused: 8 * P' matches x only"] }),
  m("times8-is-times4", [
    ["    d3.xout === encX;\n    d3.yout === encY;\n", "    d2.xout === encX;\n    d2.yout === encY;\n"],
  ]),
];

const OFFER_COMMIT = [
  m("enc-hash-x-unbound", wire("encH.inputs[0]", "encX", "0")),
  m("enc-hash-y-unbound", wire("encH.inputs[1]", "encY", "0")),
  m("enc-hash-swapped", swap("encH.inputs[0]", "encH.inputs[1]", "encX", "encY")),
  ...hashTerms("offer", "offer", OFFER, ["rate_bps", "salt", "lenderPk"]),
  m("offer-domain-is-req", wire("offer.inputs[0]", "DOM_OFFER()", "DOM_REQ()")),
  m("offer-lender-is-borrower", wire("offer.inputs[3]", "lenderPk", "borrowerPk")),
];

const LOCK = [
  ...hashTerms("lf", "lf", LOCK_FIELD, ["loanKey"], { "lf-round-unbound": ["fixture: refi_round_1"] }),
  m("lf-domain-is-offer", wire("lf.inputs[0]", "DOM_ROUND()", "DOM_OFFER()")),
  m("lock-field-unbound", wire("L.field", "lf.out", "0")),
  m("lock-owner-unbound", wire("L.ownerPk", "lenderPk", "0")),
  m("lock-owner-is-borrower", wire("L.ownerPk", "lenderPk", "borrowerPk")),
  m("lock-field-owner-swapped", swap("L.field", "L.ownerPk", "lf.out", "lenderPk")),
  m("lock-ns-unbound", wire("L.ns", "ns", "0")),
  m("lock-amount-is-change", wire("L.amount", "principal", "cAmt")),
  m("lock-blind-unbound", wire("L.b", "b", "0")),
  m("lock-is-its-nullifier", wire("lock", "L.lock", "L.N")),
];

const CHANGE = [
  m("change-amount-is-principal", wire("ch.amount", "cAmt", "principal")),
  m("change-pk-unbound", wire("ch.pk", "cPk", "0")),
  m("change-blind-unbound", wire("ch.blinding", "cBlind", "0")),
  m("change-pk-blind-swapped", swap("ch.pk", "ch.blinding", "cPk", "cBlind")),
  m("change-is-lock", wire("change", "ch.out", "L.lock")),
];

const FEE_CFG = { by: ["fixture: fee_cfg_at_cap_bps"] };
const FEE = [
  m("base-free", drop("    base === 0;\n"), { by: ["refused: fee base 100"] }),
  m(
    "lane-base-zero",
    wire("lane.base", "base", "0"),
    same(`${BASE_ZERO} stays, so every accepted input already wires 0 into lane.base (${LO}:165)`),
  ),
  m("lane-bps-zero", wire("lane.fee_bps", "fee_bps", "0"), FEE_CFG),
  m("lane-min-zero", wire("lane.fee_min", "fee_min", "0"), FEE_CFG),
  m("lane-max-zero", wire("lane.fee_max", "fee_max", "0"), FEE_CFG),
  m("lane-min-max-swapped", swap("lane.fee_min", "lane.fee_max", "fee_min", "fee_max"), FEE_CFG),
  m("lane-pk-zero", wire("lane.fee_pk", "fee_pk", "0")),
  m("lane-treasury-point-swapped", swap("lane.tX", "lane.tY", "tX", "tY")),
  m("lane-salt-zero", wire("lane.fee_salt", "fee_salt", "0")),
  m("lane-version-zero", wire("lane.cfg_version", "cfg_version", "0")),
  m("lane-eph-zero", wire("lane.eph", "eph", "0")),
  m("lane-q-zero", wire("lane.q", "q", "0"), { by: ["refused: fee q 1"] }),
  m("lane-r-zero", wire("lane.r", "r", "0"), { by: ["refused: fee r 1"] }),
  m("lane-commit-zero", wire("lane.fee_commit", "fee_commit", "0")),
  m("fee-note-is-change", wire("fee_note", "lane.fee_note", "ch.out")),
];

const CONSERVATION = [
  m("relayer-fee-range-off", wire("rf.in", "relayer_fee", "0"), {
    by: ["refused: relayer_fee -1 funds extra change", "refused: relayer_fee 2^64"],
  }),
  m("relayer-fee-range-65", [["    component rf = U64();\n", "    component rf = Range(65);\n"]], {
    by: ["refused: relayer_fee 2^64"],
  }),
  m("conservation-off", drop("    js.sumIns === principal + cAmt + lane.fee + relayer_fee;\n"), {
    by: ["refused: lock raised by 1", "refused: change raised by 1"],
  }),
  m("conservation-no-principal", [["js.sumIns === principal + cAmt", "js.sumIns === cAmt"]]),
  m("conservation-no-change", [[" === principal + cAmt + lane.fee", " === principal + lane.fee"]]),
  m(
    "conservation-no-fee",
    [[" + cAmt + lane.fee + relayer_fee;\n", " + cAmt + relayer_fee;\n"]],
    same(
      `${BASE_ZERO} makes rateCap 0 (lib/fee_lane.circom:108); the unchanged FeeLane then forces lane.fee = 0 in every accepted input (fee ranged lib/fee_lane.circom:105, feeScaled <= rateCap lib/fee_lane.circom:116)`,
    ),
  ),
  m("conservation-no-relayer-fee", [[" + lane.fee + relayer_fee;\n", " + lane.fee;\n"]], {
    by: ["refused: prover keeps the relayer fee"],
  }),
];

const CONTEXT = [
  ...hashTerms("hctx", "hc", CTX, ["fee_commit", "extHash"], {
    "hctx-relayer-fee-unbound": ["fixture: relayer_fee_7"],
    "hctx-fee-commit-is-the-fixture-value": ["fixture: fee_cfg_at_cap_bps"],
  }),
  m("hctx-domain-is-a2", wire("hc.inputs[0]", "DOM_A1()", "DOM_A2()")),
  m("hctx-relayer-fee-is-7", wire("hc.inputs[9]", "relayer_fee", "7"), { by: ["fixture: offer_below_max"] }),
  m("hctx-is-request", wire("hCtx", "hc.out", "req.out")),
];

const LOCK4_BY = {
  "lock4-range-off": ["refused: principal 2^64", "refused: principal wraps the field"],
};
const LOCK4_SAME = {
  "lock4-nullifier-ignores-ns": `the edited hash only feeds the output N (lib/lock.circom:42), which LoanOffer never reads (${LO}:152 takes L.lock only): no constraint on any input changes and no public signal moves`,
};
const LOCK4 = LOCK_BID.mutants
  .filter((x) => x.file === "lib/lock.circom")
  .map(({ id, file, edits }) => ({
    id,
    file,
    edits,
    ...(LOCK4_BY[id] ? { by: LOCK4_BY[id] } : {}),
    ...(LOCK4_SAME[id] ? same(LOCK4_SAME[id]) : {}),
  }));

// The shared-lib mutants are the JS4 list's edits; only the killing check differs per circuit.
const SHARED_BY = {
  "nullifier-unchecked": ["refused: n0 + 1"],
  "dup-nullifier-allowed": ["refused: one note spent in both inputs"],
  "root-check-off": ["refused: path element changed", "refused: root + 1"],
  "root-check-against-itself": ["refused: path element changed"],
  "root-check-on-zero-notes": ["accepted: zero-amount input with a junk path"],
  "note-range-off": ["refused: change 2^64", "refused: change wraps the field"],
  "u64-is-65-bits": ["refused: principal 2^64", "refused: change 2^64", "refused: relayer_fee 2^64"],
  "path-index-21-bits": ["refused: path index 2^20 (second nullifier for one note)"],
};
const SHARED = JS4_MUTANTS.filter((x) => x.file.startsWith("lib/")).map(({ id, file, edits }) => ({
  id,
  file,
  edits,
  ...(SHARED_BY[id] ? { by: SHARED_BY[id] } : {}),
}));

export const LOAN_OFFER_MUTANTS = [
  ...JOIN_SPLIT,
  ...REQUEST,
  ...RATE,
  ...ENC_KEY,
  ...SUBGROUP,
  ...OFFER_COMMIT,
  ...LOCK,
  ...CHANGE,
  ...FEE,
  ...CONSERVATION,
  ...CONTEXT,
  ...LOCK4,
  ...SHARED,
];

export const LOAN_OFFER = {
  main: LO,
  nPublic: 7,
  mutants: LOAN_OFFER_MUTANTS,
  checks: loanOfferChecks,
  scratch: "/srv/essey/wt/MUTLO-mut/loan_offer",
  sources: ["lib", "loan_offer"],
};
