import { DOM, R, commitmentOf, feeMath, lock4, nullifierOf } from "../../../scripts/v3/spikes/crypto.mjs";
import { LEVELS, PUBLIC_ORDER, loanOfferCase } from "../loan_offer/ref.mjs";

const U64 = 1n << 64n;
const MAX_FEE_BPS = 1000n;
const PAIRS = ["inAmount", "inPrivateKey", "inBlinding", "inPathIndices", "inPathElements"];
const mod = (v) => ((v % R) + R) % R;

export const main = "loan_offer/loan_offer.circom";
export const publicNames = PUBLIC_ORDER;

export const canaries = {
  "rate-le": ["    le.out === 1;\n", ""],
  "principal-nz": ["    nz.out === 0;\n", ""],
  "enc-subgroup": ["    d3.xout === encX;\n    d3.yout === encY;\n", ""],
  "base-zero": ["    base === 0;\n", ""],
  "relayer-u64": ["    component rf = U64();\n    rf.in <== relayer_fee;\n", ""],
  "ctx-relayer": ["    hc.inputs[9] <== relayer_fee;\n", "    hc.inputs[9] <== 0;\n"],
};

// Inputs circom folds into a constant, so they have no r1cs wire.
export const folded = { base: "base === 0 (loan_offer.circom:163) folds base to the constant 0" };

// Wires the inputs do not fix, each triaged: [name pattern, reason, optional value predicate].
export const hints = [
  [
    /^main\.(encPrime[XY]|onPrime\.|d[123]\.)/,
    "enc P' hint chain (loan_offer.circom:113-128): P' plus torsion also passes; it reaches only d3 === enc, no output",
  ],
  [
    /^main\.lane\.ecdh\.(pPrime[XY]|onPrime\.|d[123]\.)/,
    "fee point P' hint chain (lib/ecdh_blind.circom:52-67): P' plus torsion also passes; no output",
  ],
  [
    /\.inv$/,
    "IsZero inverse with in = 0: out = 1 for any inv (circomlib comparators.circom:30-33)",
    (name, at) => at(name.replace(/\.inv$/, ".out")) === 1n,
  ],
];

export function honest(C, r) {
  const l = C.baby.subOrder;
  for (;;) {
    const principal = r.u64() || 1n;
    const cAmt = r.u64();
    const relayerFee = r.pick([0n, r.u64()]);
    const sum = principal + cAmt + relayerFee;
    const single = r.below(4n) === 0n;
    if (sum > (single ? U64 - 1n : 2n * (U64 - 1n))) continue;
    const lo = sum > U64 - 1n ? sum - (U64 - 1n) : 0n;
    const hi = single || sum < U64 - 1n ? sum : U64 - 1n;
    const in0 = single ? sum : lo + r.below(hi - lo + 1n);
    const max = r.below(1n << 14n);
    const c = loanOfferCase(C, {
      in0,
      in1: sum - in0,
      sk0: r.field(),
      blind0: r.field(),
      sk1: r.field(),
      blind1: r.field(),
      principal,
      max_rate_bps: max,
      term_ms: r.u64(),
      borrowerSk: r.field(),
      collNote0: r.field(),
      salt_req: r.field(),
      loanKey: r.field(),
      round: r.u64(),
      rate_bps: r.below(max + 1n),
      salt: r.field(),
      lenderSk: r.field(),
      encSk: 1n + r.below(l - 1n),
      ns: r.field(),
      b: r.field(),
      cAmt,
      cPk: r.field(),
      cBlind: r.field(),
      relayer_fee: relayerFee,
      extHash: r.field(),
      base: 0n,
      bps: r.below(MAX_FEE_BPS + 1n),
      feeMin: r.u64(),
      feeMax: r.u64(),
      eph: 1n + r.below(l - 1n),
    });
    return { input: c.input, publics: c.publics };
  }
}

const feeOf = (x) => feeMath(x.base, x.fee_bps, x.fee_min, x.fee_max);
const feeCommit = (C, x) =>
  C.H([DOM.FEE, x.fee_bps, x.fee_min, x.fee_max, x.fee_pk, x.tX, x.tY, x.fee_salt, x.cfg_version]);
const commitOf = (C, x, i) => commitmentOf(C, x.inAmount[i], x.inPrivateKey[i], x.inBlinding[i]);

function merkleRoot(C, leaf, path, idx) {
  let node = leaf;
  path.forEach((sib, k) => {
    node = (idx >> BigInt(k)) & 1n ? C.H([sib, node]) : C.H([node, sib]);
  });
  return node;
}

function primeOrder(C, x, y) {
  const { F } = C.baby;
  const p = [F.e(x), F.e(y)];
  return !(x === 0n && y === 1n) && C.baby.inSubgroup(p);
}

const xy = (C, p) => [C.baby.F.toObject(p[0]), C.baby.F.toObject(p[1])];

function outputs(C, x, fee) {
  const { baby } = C;
  const lf = C.H([DOM.ROUND, x.loanKey, x.round]);
  const E = xy(C, baby.mulPointEscalar(baby.Base8, x.eph));
  const S = xy(C, baby.mulPointEscalar([baby.F.e(x.tX), baby.F.e(x.tY)], x.eph));
  const req = C.H([x.principal, x.max_rate_bps, x.term_ms, x.borrowerPk, x.collNote0, x.salt_req]);
  const offer = C.H([DOM.OFFER, x.rate_bps, x.salt, x.lenderPk, C.H([x.encX, x.encY])]);
  const feeCt = (fee + C.H([DOM.FBLIND, S[0], 1n])) % R;
  return [
    lock4(C, lf, x.lenderPk, x.ns, x.principal, x.b).lock,
    C.H([x.cAmt, x.cPk, x.cBlind]),
    C.H([fee, x.fee_pk, C.H([DOM.FBLIND, S[0]])]),
    C.H([DOM.A1, req, lf, offer, x.fee_commit, E[0], E[1], feeCt, x.extHash, x.relayer_fee]),
  ];
}

// The A §6.3 statement (v3/docs/specs/A-SPEC.md:301-327) plus the fee lane and A §6.1 join-split rules it embeds.
export function spec(C, x) {
  const why = [];
  const need = (ok, reason) => ok || why.push(reason);
  for (const k of ["principal", "cAmt", "relayer_fee", "fee_min", "fee_max"])
    need(x[k] < U64, `${k} >= 2^64`);
  need(x.principal !== 0n, "principal = 0");
  need(x.max_rate_bps < 1n << 14n && x.rate_bps <= x.max_rate_bps, "rate_bps > max_rate_bps or max >= 2^14");
  need(x.base === 0n, "base != 0");
  need(x.fee_bps <= MAX_FEE_BPS, "fee_bps > 1000");
  const fm = feeOf(x);
  need(x.q === fm.q && x.r === fm.r, "q, r are not base*fee_bps divmod 10^4");
  need(x.fee_commit === feeCommit(C, x), "fee_commit does not open");
  need(primeOrder(C, x.tX, x.tY), "fee point T is not a prime-order non-identity point");
  need(primeOrder(C, x.encX, x.encY), "enc key is not a prime-order non-identity point");
  need(
    x.eph > 0n && x.eph < 1n << 253n && x.eph % C.baby.subOrder !== 0n,
    "eph outside (0, 2^253) or 0 mod l",
  );
  for (const i of [0, 1]) {
    const cm = commitOf(C, x, i);
    need(x.inAmount[i] < U64, `inAmount[${i}] >= 2^64`);
    need(x.inPathIndices[i] < 1n << BigInt(LEVELS), `inPathIndices[${i}] >= 2^${LEVELS}`);
    need(x[`n${i}`] === nullifierOf(C, cm, x.inPrivateKey[i], x.inPathIndices[i]), `n${i} does not open`);
    const under = merkleRoot(C, cm, x.inPathElements[i], x.inPathIndices[i]) === x.root;
    need(x.inAmount[i] === 0n || under, `note ${i} is not under root`);
  }
  need(x.n0 !== x.n1, "n0 = n1");
  need(
    x.inAmount[0] + x.inAmount[1] === x.principal + x.cAmt + fm.fee + x.relayer_fee,
    "value not conserved",
  );
  return { why, outputs: outputs(C, x, fm.fee) };
}

// Re-derives what an attacker would recompute after a change (fee hints, fee_commit, balance, the
// two-leaf tree of ref.mjs, root, nullifiers), except the keys the change set on purpose.
export function rederive(C, x, keep, focus) {
  const fm = feeOf(x);
  if (!keep.has("q")) x.q = fm.q;
  if (!keep.has("r")) x.r = fm.r;
  if (!keep.has("fee_commit")) x.fee_commit = feeCommit(C, x);
  const rest = x.inAmount[0] + x.inAmount[1] - x.principal - fm.fee;
  if (!keep.has("cAmt")) x.cAmt = mod(rest - x.relayer_fee);
  else if (!keep.has("relayer_fee")) x.relayer_fee = mod(rest - x.cAmt);
  const cms = [0, 1].map((i) => commitOf(C, x, i));
  if (!keep.has("inPathElements") && x.inPathIndices[0] === 0n && x.inPathIndices[1] === 1n) {
    x.inPathElements[0][0] = cms[1];
    x.inPathElements[1][0] = cms[0];
  }
  for (const i of [0, 1])
    if (!keep.has(`n${i}`)) x[`n${i}`] = nullifierOf(C, cms[i], x.inPrivateKey[i], x.inPathIndices[i]);
  const order = focus == null ? [0, 1] : [focus, 1 - focus];
  const i = order.find((k) => x.inAmount[k] !== 0n);
  if (!keep.has("root") && i != null) x.root = merkleRoot(C, cms[i], x.inPathElements[i], x.inPathIndices[i]);
  return x;
}

export function extras(C, x) {
  const { baby } = C;
  const l = baby.subOrder;
  const q8 = baby.mulPointEscalar(baby.Generator, l);
  const small = [1n, 2n, 3n, 4n, 5n, 6n, 7n].map((k) => baby.mulPointEscalar(q8, k));
  const pt = (a, b) => [baby.F.e(a), baby.F.e(b)];
  const out = [];
  small.forEach((t, k) => {
    const [ex, ey] = xy(C, t);
    const [mx, my] = xy(C, baby.addPoint(pt(x.encX, x.encY), t));
    const [tx, ty] = xy(C, baby.addPoint(pt(x.tX, x.tY), t));
    out.push([`enc=small${k + 1}`, { encX: ex, encY: ey }]);
    out.push([`enc=mixed${k + 1}`, { encX: mx, encY: my }]);
    out.push([`T=small${k + 1}`, { tX: ex, tY: ey }]);
    out.push([`T=mixed${k + 1}`, { tX: tx, tY: ty }]);
  });
  out.push(["enc=identity", { encX: 0n, encY: 1n }], ["enc=(0,-1)", { encX: 0n, encY: R - 1n }]);
  out.push(["T=identity", { tX: 0n, tY: 1n }], ["T=(0,-1)", { tX: 0n, tY: R - 1n }]);
  out.push(["eph+l", { eph: x.eph + l }], ["eph=l", { eph: l }], ["eph+2l", { eph: x.eph + 2n * l }]);
  out.push(["rate=max+1", { rate_bps: x.max_rate_bps + 1n }]);
  out.push(["rate=max=2^14", { rate_bps: 1n << 14n, max_rate_bps: 1n << 14n }]);
  const take0 = x.principal < x.inAmount[0] ? x.principal : x.inAmount[0];
  const drained = [x.inAmount[0] - take0, x.inAmount[1] - (x.principal - take0)];
  out.push(
    ["principal=0", { principal: 0n }],
    ["principal=0,inputs-principal", { principal: 0n, inAmount: drained }],
  );
  out.push(["principal+2^64,cAmt-2^64", { principal: x.principal + U64, cAmt: mod(x.cAmt - U64) }]);
  out.push(["fee_bps=1001", { fee_bps: 1001n }]);
  out.push(["notes swapped", Object.fromEntries(PAIRS.map((k) => [k, [x[k][1], x[k][0]]]))]);
  out.push(["note0 twice", Object.fromEntries(PAIRS.map((k) => [k, [x[k][0], x[k][0]]]))]);
  return out;
}

// Accepted openings that keep all seven publics and are harmless, each with the reason.
export function benign(C, x, honestInput, where) {
  if (/^eph(\+|$)/.test(where) && (x.eph - honestInput.eph) % C.baby.subOrder === 0n)
    return "eph and eph + k*l give the same E = eph*Base8 and S = eph*T (T has prime order l): one ciphertext";
  const zeroPath = where.match(/^inPathElements\[(\d)\]/);
  if (zeroPath && honestInput.inAmount[Number(zeroPath[1])] === 0n)
    return "zero-amount note: its path is never checked (A §6.1, lib/joinsplit.circom:56-59) and moves no value";
  return null;
}
