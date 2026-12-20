// LockBid mutant list (MUT-C3). Each entry is one edit of a scratch copy; nothing here touches the tree.
// `by` names the check in mutants.checks.mjs that must turn red. Without `by` any check may.
// `equivalent: true` means equivalent in witnesses, not only in public signals: no input, public or private,
// is accepted by the mutant and refused by the merged circuit, or yields other public signals. `reason` cites
// the file:line that forces it. A mutant that only leaves a private input dangling is not equivalent.

import { readFileSync } from "node:fs";
import { JS4_MUTANTS } from "../joinsplit/mutants.mjs";
import { lockBidChecks } from "./mutants.checks.mjs";

const MAIN = "lock_bid/lock_bid.circom";
const LOCK = "lib/lock.circom";
const RANGE = "lib/range.circom";
const FIXTURES = JSON.parse(readFileSync(new URL("./fixtures.json", import.meta.url), "utf8"));
const HONEST_FEE_COMMIT = FIXTURES.cases.honest.rows.fee_commit;

const PROBE = "probe: 7 public signals, each in a constraint";
const CONSERVE = "    js.sumIns + publicAmount === amount + chg + lane.fee;\n";
const PUBLICS = ["root", "publicAmount", "extHash", "n0", "n1"];
const HOUTS = ["L.lock", "ch.out", "lane.fee_note", "commit.out", "lane.ephX", "lane.ephY", "lane.fee_ct"];
const HCTX = ["roomField", "fee_commit", "relayer_fee"];

const mainLine = (names) => `component main {public [${names.join(", ")}]} = LockBid(20);`;
const drop = (line) => [[line, ""]];
const wire = (to, from, other) => [[`    ${to} <== ${from};\n`, `    ${to} <== ${other};\n`]];
const swap = (a, b, x, y) => [[`${a}${x};\n${b}${y};\n`, `${a}${y};\n${b}${x};\n`]];
const term = (hash, terms, k, other) => wire(`${hash}.inputs[${k}]`, terms[k], other);
const termSwap = (hash, terms, k) =>
  swap(`    ${hash}.inputs[${k}] <== `, `    ${hash}.inputs[${k + 1}] <== `, terms[k], terms[k + 1]);
const main = (id, edits, rest = {}) => ({ id, file: MAIN, edits, ...rest });
const same = (reason) => ({ equivalent: true, reason });
const lib = (id, file, edits, rest = {}) => ({ id, file, edits, ...rest });

// Z1 step A put Lock5 beside Lock4 with the same body lines (lib/lock.circom), so a Lock4 edit is anchored
// from its template header to the edited line; the change itself stays the one or two lines below.
const LOCK4_SRC = readFileSync(new URL("../lib/lock.circom", import.meta.url), "utf8");
const LOCK4_BODY = LOCK4_SRC.slice(
  LOCK4_SRC.indexOf("template Lock4() {"),
  LOCK4_SRC.indexOf("template Lock5() {"),
);
function inLock4([[find, replace]]) {
  const at = LOCK4_BODY.indexOf(find);
  if (at < 0) throw new Error(`Lock4 has no ${JSON.stringify(find)}`);
  const head = LOCK4_BODY.slice(0, at);
  return [[head + find, head + replace]];
}
const lock4 = (id, edits, rest = {}) => lib(id, LOCK, inLock4(edits), rest);

const JOIN_SPLIT = [
  main("js-root-miswired", wire("js.root", "root", "n0")),
  main(
    "js-nullifier-wires-swapped",
    swap("    js.nullifier[0] <== ", "    js.nullifier[1] <== ", "n0", "n1"),
  ),
  ...["inAmount", "inPrivateKey", "inBlinding", "inPathIndices"].map((s) =>
    main(`js-${s}-first-twice`, [[`js.${s}[i] <== ${s}[i];`, `js.${s}[i] <== ${s}[0];`]]),
  ),
  main("js-inPathElements-first-twice", [
    [
      "js.inPathElements[i][j] <== inPathElements[i][j];",
      "js.inPathElements[i][j] <== inPathElements[0][j];",
    ],
  ]),
];

const LOCK_WIRING = [
  main("lock-room-unbound", wire("L.field", "roomField", "0")),
  main("lock-owner-unbound", wire("L.ownerPk", "ownerPk", "0")),
  main("lock-room-owner-swapped", swap("    L.field <== ", "    L.ownerPk <== ", "roomField", "ownerPk")),
  main("lock-ns-unbound", wire("L.ns", "ns", "0")),
  main("lock-amount-is-change", wire("L.amount", "amount", "chg")),
  main("lock-blind-unbound", wire("L.b", "b", "0")),
];

const BID = [
  main("commit-domain-zero", wire("commit.inputs[0]", "DOM_BID()", "0")),
  main("commit-domain-lock", wire("commit.inputs[0]", "DOM_BID()", "DOM_LOCK()")),
  main("commit-bid-unbound", wire("commit.inputs[1]", "v", "0")),
  main("commit-bid-is-deposit", wire("commit.inputs[1]", "v", "amount")),
  main("commit-salt-unbound", wire("commit.inputs[2]", "s", "0")),
  main("commit-bid-salt-swapped", swap("    commit.inputs[1] <== ", "    commit.inputs[2] <== ", "v", "s")),
  main("bid-range-off", wire("vR.in", "v", "0"), { by: ["refused: bid -1"] }),
  main("cover-lo-zero", wire("cover.lo", "v", "0"), { by: ["refused: bid one above the deposit"] }),
  main("cover-hi-is-sum-ins", wire("cover.hi", "amount", "js.sumIns"), {
    by: ["refused: bid one above the deposit"],
  }),
  main("cover-lo-hi-swapped", swap("    cover.lo <== ", "    cover.hi <== ", "v", "amount")),
  main(
    "cover-width-65",
    [["component cover = NonNegDiff(64);", "component cover = NonNegDiff(65);"]],
    same(
      `amount < 2^64 (lib/lock.circom:21 through ${MAIN}:72) and v < 2^64 (${MAIN}:81), so amount - v is under 2^64 or wraps to above R - 2^64: 65 bits admit no input 64 bits refuse`,
    ),
  ),
];

const CHANGE = [
  main("change-amount-is-deposit", wire("ch.amount", "chg", "amount")),
  main("change-pk-unbound", wire("ch.pk", "pkC", "0")),
  main("change-blind-unbound", wire("ch.blinding", "bC", "0")),
  main("change-pk-blind-swapped", swap("    ch.pk <== ", "    ch.blinding <== ", "pkC", "bC")),
];

const BASE_ZERO = `base === 0 (${MAIN}:91)`;
const FEE = [
  main("base-free", drop("    base === 0;\n"), { by: ["refused: fee base 100"] }),
  main(
    "lane-base-zero",
    wire("lane.base", "base", "0"),
    same(`${BASE_ZERO} stays, so every accepted input already wires 0 into lane.base (${MAIN}:93)`),
  ),
  main("lane-bps-zero", wire("lane.fee_bps", "fee_bps", "0"), { by: ["fixture: bps_cap_base0"] }),
  main("lane-min-zero", wire("lane.fee_min", "fee_min", "0"), { by: ["fixture: bps_cap_base0"] }),
  main("lane-max-zero", wire("lane.fee_max", "fee_max", "0"), { by: ["fixture: bps_cap_base0"] }),
  main("lane-min-max-swapped", swap("    lane.fee_min <== ", "    lane.fee_max <== ", "fee_min", "fee_max"), {
    by: ["fixture: bps_cap_base0"],
  }),
  main("lane-fee-pk-zero", wire("lane.fee_pk", "fee_pk", "0")),
  main("lane-treasury-xy-swapped", swap("    lane.tX <== ", "    lane.tY <== ", "tX", "tY")),
  main("lane-salt-zero", wire("lane.fee_salt", "fee_salt", "0")),
  main("lane-cfg-version-zero", wire("lane.cfg_version", "cfg_version", "0")),
  main("lane-eph-zero", wire("lane.eph", "eph", "0")),
  main("lane-q-zero", wire("lane.q", "q", "0"), { by: ["refused: fee q 1"] }),
  main("lane-r-zero", wire("lane.r", "r", "0"), { by: ["refused: fee r 1"] }),
  main("lane-fee-commit-zero", wire("lane.fee_commit", "fee_commit", "0")),
];

const VALUE = [
  main("relayer-fee-range-off", wire("rf.in", "relayer_fee", "0"), {
    by: ["refused: relayer_fee -1 mints one coin of change"],
  }),
  main("public-amount-untied", drop("    publicAmount + relayer_fee === 0;\n"), {
    by: ["refused: publicAmount 5 funds the lock", "refused: relayer fee 7 paid from nothing"],
  }),
  main("public-amount-sign", [["publicAmount + relayer_fee === 0", "publicAmount - relayer_fee === 0"]], {
    by: ["fixture: relayer_fee_7"],
  }),
  main("conservation-off", drop(CONSERVE), {
    by: ["refused: lock raised by 1", "refused: change raised by 1"],
  }),
  main("conservation-no-public-amount", [["    js.sumIns + publicAmount === ", "    js.sumIns === "]], {
    by: ["refused: prover keeps the relayer fee"],
  }),
  main("conservation-no-lock", [[" === amount + chg + lane.fee;\n", " === chg + lane.fee;\n"]]),
  main("conservation-no-change", [[" === amount + chg + lane.fee;\n", " === amount + lane.fee;\n"]]),
  main(
    "conservation-no-fee",
    [[" === amount + chg + lane.fee;\n", " === amount + chg;\n"]],
    same(
      `${BASE_ZERO} makes rateCap 0 (lib/fee_lane.circom:108); the unchanged FeeLane then forces lane.fee = 0 in every accepted input (fee ranged lib/fee_lane.circom:105, feeScaled <= rateCap lib/fee_lane.circom:116)`,
    ),
  ),
];

const DIGESTS = [
  ...HOUTS.map((name, k) => main(`houts-${k}-zero`, term("ho", HOUTS, k, "0"))),
  main("houts-lock-change-swapped", termSwap("ho", HOUTS, 0)),
  main("houts-eph-xy-swapped", termSwap("ho", HOUTS, 4)),
  main("houts-is-lock", wire("hOuts", "ho.out", "L.lock")),
  main("hctx-room-zero", term("hc", HCTX, 0, "0")),
  main("hctx-room-const", term("hc", HCTX, 0, "83"), { by: ["accepted: another room"] }),
  main("hctx-fee-commit-zero", term("hc", HCTX, 1, "0")),
  main("hctx-fee-commit-const", term("hc", HCTX, 1, HONEST_FEE_COMMIT), {
    by: ["fixture: bps_cap_base0"],
  }),
  main("hctx-relayer-fee-zero", term("hc", HCTX, 2, "0"), { by: ["fixture: relayer_fee_7"] }),
  main("hctx-relayer-fee-const", term("hc", HCTX, 2, "7"), { by: ["fixture: honest"] }),
  main("hctx-relayer-fee-is-public-amount", term("hc", HCTX, 2, "publicAmount"), {
    by: ["fixture: relayer_fee_7"],
  }),
  main(
    "hctx-relayer-fee-from-public-amount",
    term("hc", HCTX, 2, "0 - publicAmount"),
    same(
      `publicAmount + relayer_fee === 0 (${MAIN}:109) stays, so 0 - publicAmount is relayer_fee in every accepted input`,
    ),
  ),
  main("hctx-room-fee-commit-swapped", termSwap("hc", HCTX, 0)),
  main("hctx-fee-commit-relayer-fee-swapped", termSwap("hc", HCTX, 1)),
  main("hctx-is-houts", wire("hCtx", "hc.out", "ho.out")),
];

const PUBLIC_SIGNALS = [
  main("ext-hash-unconstrained", drop("    signal extSq <== extHash * extHash;\n"), { by: [PROBE] }),
  ...PUBLICS.map((name) =>
    main(`public-${name}-private`, [[mainLine(PUBLICS), mainLine(PUBLICS.filter((p) => p !== name))]], {
      by: [PROBE],
    }),
  ),
];

const LOCK4 = [
  lock4("lock4-range-off", wire("amt.in", "amount", "0"), {
    by: ["refused: lock amount 2^64"],
  }),
  lock4("lock4-domain-coll", [["pk.inputs[0] <== DOM_LOCK();", "pk.inputs[0] <== DOM_LOCK_COLL();"]]),
  lock4(
    "lock4-room-owner-swapped",
    swap("    pk.inputs[1] <== ", "    pk.inputs[2] <== ", "field", "ownerPk"),
  ),
  lock4("lock4-ns-unhashed", wire("pk.inputs[3]", "nsH.out", "ns")),
  lock4("lock4-amount-unbound", wire("L.inputs[0]", "amount", "0")),
  lock4("lock4-pk-blind-swapped", swap("    L.inputs[1] <== ", "    L.inputs[2] <== ", "pk.out", "b")),
  lock4("lock4-lock-is-pk", wire("lock", "L.out", "pk.out")),
  lock4(
    "lock4-nullifier-ignores-ns",
    wire("n.inputs[1]", "ns", "0"),
    same(
      `the edited hash only feeds the output N (lib/lock.circom:42), which LockBid never reads (${MAIN}:113 takes L.lock only): no constraint on any input changes and no public signal moves`,
    ),
  ),
  lib("nonneg-diff-is-sum", RANGE, [["    diff <== hi - lo;\n", "    diff <== hi + lo;\n"]], {
    by: ["refused: bid one above the deposit"],
  }),
  lib("nonneg-diff-range-off", RANGE, wire("r.in", "diff", "0"), {
    by: ["refused: bid one above the deposit"],
  }),
];

// The shared-lib mutants are the JS4 list's edits; only the killing check differs per circuit.
const SHARED_BY = {
  "nullifier-unchecked": ["refused: n0 + 1"],
  "dup-nullifier-allowed": ["refused: one note spent in both inputs"],
  "root-check-off": ["refused: path element changed", "refused: root + 1"],
  "root-check-against-itself": ["refused: path element changed"],
  "root-check-on-zero-notes": ["accepted: zero-amount input with a junk path"],
  "note-range-off": ["refused: change 2^64", "refused: change wraps the field"],
  "u64-is-65-bits": ["refused: lock amount 2^64", "refused: change 2^64", "refused: relayer_fee 2^64"],
  "path-index-21-bits": ["refused: path index 2^20 (second nullifier for one note)"],
};
const SHARED = JS4_MUTANTS.filter((m) => m.file.startsWith("lib/")).map(({ id, file, edits }) => ({
  id,
  file,
  edits,
  ...(SHARED_BY[id] ? { by: SHARED_BY[id] } : {}),
}));

const LOCK_BID_MUTANTS = [
  ...JOIN_SPLIT,
  ...LOCK_WIRING,
  ...BID,
  ...CHANGE,
  ...FEE,
  ...VALUE,
  ...DIGESTS,
  ...PUBLIC_SIGNALS,
  ...LOCK4,
  ...SHARED,
];

export const LOCK_BID = {
  main: MAIN,
  nPublic: 7,
  mutants: LOCK_BID_MUTANTS,
  checks: lockBidChecks,
  scratch: "/srv/essey/wt/MUTC3-mut/lock_bid",
  sources: ["lib", "lock_bid"],
};
