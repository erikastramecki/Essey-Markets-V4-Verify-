import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

export const SOURCE = join(dirname(fileURLToPath(import.meta.url)), "health.circom");
export const SOURCE_SHA256 = "5b8864534ab128d9578814b5768fcbb8ddf88ce05e69e5161fe98589e83de5c9";

const zero = (lhs, rhs, drops) => [`    ${lhs} <== ${rhs};`, `    ${lhs} <== 0;`, drops];
const cut = (line, drops) => [`    ${line}\n`, "", drops];
const swap = (line, from, to, drops) => [`    ${line}`, `    ${line.replace(from, to)}`, drops];

const HS_ROWS = [
  "mode",
  "loanKey",
  "coll.note",
  "commitIn",
  "addCommit",
  "fee_commit",
  "cfg_version",
  "extHash",
  "hp.out",
];
const HP_ROWS = ["c_dec", "l_dec", "ltv_bps", "liq_bps", "bonus_bps", "keeper_bps", "time_s", "nonce"];
const HA_ROWS = [
  "p_spot",
  "p_ema",
  "expo",
  "out0.out",
  "out1.out",
  "out2.out",
  "lane.fee_note",
  "HEALTH_VERSION()",
];
const HD_ROWS = ["lane.ephX", "lane.ephY", "lane.fee_ct", "lEx", "lEy", "lCt", "dummy0.out", "dummy1.out"];
// [TermsOuter or TermsRest component, port, source], in their wiring order.
const TERMS = [
  ["terms", "owed", "owed"],
  ["terms", "maturity_s", "maturity_s"],
  ["terms", "borrowerPk", "borrowerPk"],
  ["terms", "lenderPk", "lenderPk"],
  ["terms", "hRest", "hRest"],
  ["rest", "principal", "principal"],
  ["rest", "rate_bps", "rate_bps"],
  ["rest", "encX", "lenderEncX"],
  ["rest", "encY", "lenderEncY"],
  ["rest", "salt_t", "salt_t"],
];
const REQ = ["principal", "max_rate_bps", "term_ms", "borrowerPk", "coll.note", "salt_req"];
const BLIND = ["DOM_BLIND()", "collBlind", "i", "nonce"];
const LOCK = ["collAmt", "loanKey", "borrowerPk", "collBlind"];
const RATES = ["ltv", "liq", "bonus", "keeper"];

const rows = (prefix, component, names, what) =>
  names.map((name, k) => [`${prefix}${k}`, ...zero(`${component}.inputs[${k}]`, name, `${name} in ${what}`)]);

const HELPERS = [
  ["B01", ...zero("b.in", "in", "Bps10k: the 14-bit range of the rate")],
  [
    "B02",
    "    capB.in <== cap;\n    component le = LessEqThan(14);",
    "    capB.in <== 0;\n    component le = LessEqThan(14);",
    "Bps10k: the 14-bit range of the constant cap",
  ],
  ["B03", ...cut("le.out === 1;", "Bps10k: rate <= 10000")],
  ...rows("O0", "h", BLIND, "the output blind bD(i)"),
  ["D01", ...zero("tB.in", "time_s", "Deadline: time_s is u64")],
  ["D02", ...zero("mB.in", "maturity_s", "Deadline: maturity_s is u64")],
  ["D03", ...zero("dB.in", "deadline", "Deadline: the 65-bit range of the deadline")],
  ["D04", ...zero("t65.in", "time_s", "Deadline: the 65-bit range of time_s")],
  [
    "D05",
    ...swap("signal deadline <== maturity_s + GRACE_S();", " + GRACE_S()", "", "Deadline: the grace period"),
  ],
  ["D06", ...swap("early <== lt.out;", "lt.out", "0", "Deadline: early (DEFAULT's time gate)")],
  ["D07", ...swap("past <== gt.out;", "gt.out", "0", "Deadline: past (HEARTBEAT's time gate)")],
  ["R01", ...zero("aB.in", "a", "RateSumLe: the 14-bit range of fee_bps")],
  ["R02", ...zero("bB.in", "b", "RateSumLe: the 14-bit range of keeper_bps")],
  ["R03", ...zero("sumB.in", "sum", "RateSumLe: the 15-bit range of the sum")],
  [
    "R04",
    "    capB.in <== cap;\n    component le = LessEqThan(15);",
    "    capB.in <== 0;\n    component le = LessEqThan(15);",
    "RateSumLe: the 15-bit range of bonus_bps",
  ],
  ["R05", ...swap("signal sum <== a + b;", "a + b", "a", "RateSumLe: keeper_bps in the sum")],
  ["R06", ...swap("ok <== le.out;", "le.out", "1", "RateSumLe: the comparison")],
];

const GATES = [
  ["H01", "        is[i].in[1] <== i + 1;", "        is[i].in[1] <== i;", "mode numbering 1..7"],
  ["H02", ...cut("s1 + s2 + s3 + s4 + s5 + s6 + s7 === 1;", "the mode is one-hot")],
  ["H03", ...swap("signal priced <== s4 + s5;", "s4 + s5", "s4", "DEFAULT is a priced mode")],
  ["H04", ...swap("signal seizing <== s4 + s5 + s7;", " + s7", "", "FAULT is a seizing mode")],
  ["H05", ...swap("signal keeping <== s2 + s3 + s6;", " + s6", "", "RELEASE keeps the full amount")],
  ...RATES.map((r, k) => [`H0${6 + k}`, ...zero(`${r}R.in`, `${r}_bps`, `${r}_bps <= 10000`)]),
  ["H10", ...zero("principalR.in", "principal", "principal is u64")],
  ["H11", ...zero("owedR.in", "owed", "owed is u64")],
  ["H12", ...zero("nonceR.in", "nonce", "nonce is u64")],
  ...LOCK.map((name, k) => [`H${13 + k}`, ...zero(`coll.${name}`, name, `${name} in the lock opening`)]),
  ...TERMS.map(([c, port, src], k) => [
    `T${k}`,
    ...zero(`${c}.${port}`, src, `${src} in the two-level terms`),
  ]),
  ["H17", ...cut("s3 * (hRest - rest.out) === 0;", "TOPUP opens hRest")],
  ["H18", ...swap("s3 * (hRest - rest.out) === 0;", "s3", "s2", "TOPUP, not HEARTBEAT, opens hRest")],
  ...rows("Q", "req", REQ, "the request commit"),
  [
    "H33",
    ...swap(
      "signal commitIn <== s1 * (req.out - terms.out) + terms.out;",
      "s1 * (req.out - terms.out) + ",
      "",
      "OPEN opens the request commit",
    ),
  ],
  [
    "H34",
    ...cut(
      "s3 * (168700 * encX2 + encY2 - 1 - 168696 * encXY) === 0;",
      "the lender point is on the curve (equivalent: lib/ecdh_blind.circom:42-44 BabyCheck on lnd.pub in TOPUP)",
    ),
  ],
  ["H35", ...swap("spot.price <== p_spot;", "p_spot", "p_ema", "the spot value uses p_spot")],
  ["H36", ...swap("ema.price <== p_ema;", "p_ema", "p_spot", "the EMA value uses p_ema")],
  [
    "H37",
    ...swap(
      "signal lineDebt <== s1 * (principal - owed) + owed;",
      "s1 * (principal - owed) + ",
      "",
      "OPEN compares principal",
    ),
  ],
  [
    "H38",
    ...swap(
      "signal lineBps <== s1 * (ltv_bps - liq_bps) + liq_bps;",
      "s1 * (ltv_bps - liq_bps) + ",
      "",
      "OPEN uses the LTV line",
    ),
  ],
  ["H39", ...swap("overE.v <== ema.v;", "ema.v", "spot.v", "the EMA check reads the EMA value")],
  [
    "H40",
    ...swap(
      "overE.liq_bps <== liq_bps;",
      "<== liq_bps",
      "<== ltv_bps",
      "the EMA check uses the liquidation line",
    ),
  ],
  ["H41", ...swap("(s1 + s2) * overS.over === 0;", "(s1 + s2)", "s2", "OPEN is under the LTV line")],
  ["H42", ...swap("(s1 + s2) * overS.over === 0;", "(s1 + s2)", "s1", "HEARTBEAT is healthy at spot")],
  [
    "H43",
    ...swap("(s1 + s2) * overS.over === 0;", "(s1 + s2)", "(s1 + s2 + s3)", "TOPUP has no health condition"),
  ],
  ["H44", ...cut("s4 * (1 - overS.over) === 0;", "LIQUIDATE is underwater at spot")],
  ["H45", ...cut("s4 * (1 - overE.over) === 0;", "LIQUIDATE is underwater at EMA")],
  ["H46", ...cut("s1 * noPrincipal.out === 0;", "OPEN has principal >= 1")],
  ["H47", ...cut("s2 * due.past === 0;", "HEARTBEAT is not past maturity plus grace")],
  ["H48", ...swap("s2 * due.past === 0;", "s2", "(s2 + s3)", "TOPUP has no time condition")],
  ["H49", ...cut("s5 * due.early === 0;", "DEFAULT is not before maturity plus grace")],
  ["H50", ...zero("rates.a", "fee_bps", "fee_bps in fee + keeper <= bonus")],
  ["H51", ...zero("rates.b", "keeper_bps", "keeper_bps in fee + keeper <= bonus")],
  ["H52", ...swap("rates.cap <== bonus_bps;", "bonus_bps", "10000", "bonus_bps caps fee + keeper")],
  ["H53", ...cut("seizing * (1 - rates.ok) === 0;", "fee + keeper <= bonus in modes 4, 5, 7")],
  ["H54", ...swap("seizing * (1 - rates.ok) === 0;", "seizing", "priced", "fee + keeper <= bonus in FAULT")],
];

const VALUE = [
  [
    "H55",
    ...swap(
      "signal debt <== priced * owed;",
      "priced * owed",
      "owed",
      "the seize chain runs on 0 outside modes 4, 5",
    ),
  ],
  [
    "H56",
    ...swap(
      "signal prodT <== debt * (10000 + bonus_bps);",
      "(10000 + bonus_bps)",
      "10000",
      "the bonus in the seize target",
    ),
  ],
  [
    "H57",
    ...swap(
      "signal seizePrice <== priced * (p_spot - 1) + 1;",
      "p_spot",
      "p_ema",
      "the seize is priced at spot",
    ),
  ],
  [
    "H58",
    ...swap(
      "signal seizePriced <== priced * capped.out;",
      "capped.out",
      "collFor.out",
      "the seize is capped at collAmt",
    ),
  ],
  [
    "H59",
    ...swap("signal seizeFault <== s7 * collAmt;", "s7 * collAmt", "s7 * 0", "FAULT seizes everything"),
  ],
  ["H60", ...swap("lane.base <== 0;", "0", "seize", "the fee base is 0: seizures pay no fee (Z1 D7)")],
  [
    "H61",
    ...swap("signal prodK <== seize * keeper_bps;", "seize", "collAmt", "the keeper fee base is the seize"),
  ],
  ["H62", ...cut("s3 * (addCommit - add.out) === 0;", "TOPUP opens addCommit under the same lock")],
  ["H63", ...swap("signal added <== s3 * addAmt;", "s3 * addAmt", "addAmt", "addAmt counts in TOPUP only")],
  ["H64", ...swap("signal avail <== collAmt + added;", " + added", "", "TOPUP adds addAmt")],
  [
    "H65",
    ...swap(
      "signal kept <== keeping * avail;",
      "keeping * avail",
      "avail",
      "out0 keeps the amount in modes 2, 3, 6 only",
    ),
  ],
  [
    "H66",
    ...swap(
      "signal seizable <== seizing * avail;",
      "seizing * avail",
      "avail",
      "out1 is 0 outside modes 4, 5, 7",
    ),
  ],
  [
    "H67",
    ...swap("signal relockPk <== (s2 + s3) * coll.lockPk;", "(s2 + s3)", "s2", "TOPUP re-locks under lockPk"),
  ],
  [
    "H68",
    ...swap("signal releasePk <== s6 * borrowerPk;", "borrowerPk", "lenderPk", "RELEASE pays the borrower"),
  ],
  [
    "H69",
    ...swap("signal seizePk <== seizing * lenderPk;", "lenderPk", "borrowerPk", "the seize pays the lender"),
  ],
  [
    "H70",
    ...swap(
      "signal out0Amt <== kept + seize - lane.fee - q_kf;",
      " - q_kf",
      "",
      "the keeper fee comes out of out0",
    ),
  ],
  [
    "H71",
    ...swap(
      "signal out0Amt <== kept + seize - lane.fee - q_kf;",
      " - lane.fee",
      "",
      "the fee comes out of out0",
    ),
  ],
  ["H72", ...swap("out0.blinding <== (1 - s1) * blind0.out;", "(1 - s1) * ", "", "OPEN writes a zero out0")],
  [
    "H73",
    ...swap("out1.amount <== seizable - seize;", "seizable - seize", "0", "the borrower gets the surplus"),
  ],
  [
    "H74",
    ...swap(
      "out1.pk <== seizing * (borrowerPk - padPk1) + padPk1;",
      "(borrowerPk - padPk1)",
      "(lenderPk - padPk1)",
      "the surplus pays the borrower",
    ),
  ],
  [
    "H75",
    ...swap(
      "out1.blinding <== seizing * (blind1.out - padBlind1) + padBlind1;",
      "blind1",
      "blind0",
      "out1 uses bD(1)",
    ),
  ],
  ["H76", ...swap("out2.amount <== q_kf;", "q_kf", "0", "the keeper is paid")],
  [
    "H77",
    ...swap(
      "out1.pk <== seizing * (borrowerPk - padPk1) + padPk1;",
      "seizing * (borrowerPk - padPk1) + padPk1",
      "seizing * borrowerPk",
      "out1 is a pad outside modes 4, 5, 7, not Note(0, 0, 0) (pk)",
    ),
  ],
  [
    "H78",
    ...swap(
      "out1.blinding <== seizing * (blind1.out - padBlind1) + padBlind1;",
      "seizing * (blind1.out - padBlind1) + padBlind1",
      "seizing * blind1.out",
      "out1 is a pad outside modes 4, 5, 7, not Note(0, 0, 0) (blind)",
    ),
  ],
  [
    "H85",
    ...swap(
      "out2.pk <== keeperPk;",
      "keeperPk",
      "seizing * keeperPk",
      "out2 is a pad outside a seizure (pk)",
    ),
  ],
  [
    "H86",
    ...swap(
      "out2.blinding <== keeperBlind;",
      "keeperBlind",
      "seizing * keeperBlind",
      "out2 is a pad outside a seizure (blind)",
    ),
  ],
  [
    "H79",
    "    lnd.pubX <== s3 * (lenderEncX - BASE8_X()) + BASE8_X();\n    lnd.pubY <== s3 * (lenderEncY - BASE8_Y()) + BASE8_Y();",
    "    lnd.pubX <== lenderEncX;\n    lnd.pubY <== lenderEncY;",
    "the lender ECDH runs on Base8 outside TOPUP",
  ],
  ["H80", ...swap("lMask.inputs[1] <== 2;", "2", "1", "the lender mask tag")],
  ["H81", ...swap("signal lEx <== s3 * lnd.Ex;", "s3 * ", "", "lEx is 0 outside TOPUP")],
  [
    "H82",
    ...swap(
      "signal lEy <== s3 * (lnd.Ey - 1) + 1;",
      "s3 * (lnd.Ey - 1) + 1",
      "lnd.Ey",
      "lEy is 1 outside TOPUP",
    ),
  ],
  [
    "H83",
    ...swap("signal lCt <== s3 * (out0Amt + lMask.out);", "out0Amt", "collAmt", "lCt carries the new amount"),
  ],
  [
    "H84",
    ...swap(
      "signal lCt <== s3 * (out0Amt + lMask.out);",
      "s3 * (out0Amt + lMask.out)",
      "out0Amt + lMask.out",
      "lCt is 0 outside TOPUP",
    ),
  ],
];

const DIGESTS = [
  ...rows("S", "hs", HS_ROWS, "hS"),
  ...rows("P", "hp", HP_ROWS, "hP"),
  ...rows("A", "ha", HA_ROWS, "hA"),
  ...rows("E", "hd", HD_ROWS, "hD"),
  ["E8", ...zero("dummy0.seed", "dummySeed0", "the first dummy nullifier's seed")],
  ["E9", ...swap("dummy1.seed <== dummySeed1;", "dummySeed1", "dummySeed0", "two independent dummy seeds")],
];

export const MUTANTS = [...HELPERS, ...GATES, ...VALUE, ...DIGESTS].map(([id, from, to, drops]) => ({
  id,
  from,
  to,
  drops,
}));

export function cleanSource() {
  const source = readFileSync(SOURCE, "utf8");
  const sha = createHash("sha256").update(source).digest("hex");
  if (sha !== SOURCE_SHA256)
    throw new Error(`health.circom is not the source these mutants were written for (${sha})`);
  return source;
}

export function applyMutant(source, mutant) {
  const hits = source.split(mutant.from).length - 1;
  if (hits !== 1) throw new Error(`${mutant.id}: anchor matches ${hits} times`);
  if (mutant.from === mutant.to) throw new Error(`${mutant.id}: no change`);
  const line = source.slice(0, source.indexOf(mutant.from)).split("\n").length;
  return { line, text: source.replace(mutant.from, mutant.to) };
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const source = cleanSource();
  const ids = new Set(MUTANTS.map((m) => m.id));
  if (ids.size !== MUTANTS.length) throw new Error("duplicate mutant id");
  for (const m of MUTANTS) console.log(`${m.id}\th:${applyMutant(source, m).line}\t${m.drops}`);
  console.log(`${MUTANTS.length} mutants, every anchor matches exactly once`);
}
