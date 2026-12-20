// What LoanOffer must accept and refuse (MUT-LO). Same shape as lock_bid/mutants.checks.mjs:
// joinsplit/mutants.run.mjs runs the list against every mutant, test/mut-lo-checks.test.mjs
// against the merged circuit.

import { readFileSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { R, commitmentOf, nullifierOf, point } from "../../../scripts/v3/spikes/crypto.mjs";
import { compile, witness } from "../test/kit.mjs";
import { FIXTURE_CASES, PUBLIC_ORDER, loanOfferCase } from "./ref.mjs";

const U64 = 1n << 64n;
const FIXTURES = JSON.parse(readFileSync(new URL("./fixtures.json", import.meta.url), "utf8"));
const FUNDED = { in0: U64 - 1n, in1: 2n };
export const OTHER = {
  in0: 5_000n,
  sk0: 29n,
  blind0: 30n,
  in1: 3_000n,
  sk1: 31n,
  blind1: 32n,
  principal: 6_000n,
  max_rate_bps: 900n,
  term_ms: 172_800_500n,
  borrowerSk: 70n,
  collNote0: 71n,
  salt_req: 72n,
  loanKey: 73n,
  round: 2n,
  rate_bps: 450n,
  salt: 74n,
  lenderSk: 75n,
  encSk: 8n,
  ns: 76n,
  b: 77n,
  cAmt: 1_997n,
  cPk: 78n,
  cBlind: 79n,
  relayer_fee: 3n,
  extHash: 68n,
  bps: 100n,
  feeMin: 2n,
  feeMax: 500n,
  eph: 5n,
};

const HINT = /signal (encPrime[XY]) <-- mulByInv8Coord\(encX, encY, [01]\);/g;
const hinted = new Map();

// The witness calculator computes P' = enc / 8 itself, so an input cannot carry a P' the prover
// chose. This copy of the staged source takes P' as an input and keeps every constraint.
function hintedBuild(built) {
  if (!hinted.has(built.dir)) {
    const staged = join(dirname(built.dir), "loan_offer");
    const src = readFileSync(join(staged, "loan_offer.circom"), "utf8");
    if (src.match(HINT)?.length !== 2) throw new Error("the staged LoanOffer has no two hint lines");
    const file = join(staged, "loan_offer_hinted.circom");
    writeFileSync(file, src.replace(HINT, "signal input $1;"));
    hinted.set(built.dir, compile(file, join(built.dir, "hinted")));
  }
  return hinted.get(built.dir);
}

async function accepts(built, input) {
  try {
    await witness(built, input);
    return true;
  } catch (err) {
    if (!/assert failed/i.test(String(err?.message ?? err))) throw err;
    return false;
  }
}

function powMod(base, exp) {
  let out = 1n;
  for (let b = base % R, e = exp; e > 0n; e >>= 1n, b = (b * b) % R) if (e & 1n) out = (out * b) % R;
  return out;
}

// enc = 48 * Base8 so that P' = 6 * Base8 is known without a division. (0, -1) has order 2 and
// (0, zeta) with zeta^8 = -1 is off the curve yet doubles three times onto it.
function hintChecks(C) {
  const eighth = point(C, 6n);
  const keyed = loanOfferCase(C, { encSk: 48n }).input;
  const mirrored = loanOfferCase(C, { encX: keyed.encX, encY: R - keyed.encY }).input;
  const order2 = loanOfferCase(C, { encX: 0n, encY: R - 1n }).input;
  const zeta = powMod(5n, (R - 1n) / 16n);
  const hint = (input, x, y) => ({ ...input, encPrimeX: x, encPrimeY: y });
  const probe = (name, input, want) => ({
    name,
    probe: async (built) => {
      const got = await accepts(hintedBuild(built), input);
      if (got === want) return null;
      return got ? "bad hint accepted" : "honest hint refused";
    },
  });
  return [
    probe("hint: P' = enc / 8 is accepted", hint(keyed, eighth[0], eighth[1]), true),
    probe("hint refused: -P', so 8 * P' has another x", hint(keyed, R - eighth[0], eighth[1]), false),
    probe("hint refused: 8 * P' matches x only", hint(mirrored, eighth[0], eighth[1]), false),
    probe("hint refused: P' off the curve under the order-2 key", hint(order2, 0n, zeta), false),
  ];
}

const publicCount = (built) =>
  built.counts.nPublic === PUBLIC_ORDER.length ? null : `${built.counts.nPublic} public signals`;

export function loanOfferChecks(C) {
  const checks = Object.entries(FIXTURE_CASES).map(([name, over]) => ({
    name: `fixture: ${name}`,
    input: loanOfferCase(C, over).input,
    expect: FIXTURES.cases[name].publics.map(BigInt),
  }));
  const accepted = (name, c) => checks.push({ name: `accepted: ${name}`, input: c.input, expect: c.publics });
  const refused = (name, input) => checks.push({ name: `refused: ${name}`, input, expect: "refused" });
  const refusedCase = (name, over) => refused(name, loanOfferCase(C, over).input);

  accepted("other request, offer, keys, change, fee config, ext and relayer fee", loanOfferCase(C, OTHER));
  const z = loanOfferCase(C, FIXTURE_CASES.single_note);
  z.input.inPathElements[1] = z.input.inPathElements[1].map((x) => x + 7n);
  accepted("zero-amount input with a junk path", z);

  refusedCase("rate one above the maximum", { rate_bps: 1001n });
  refusedCase("rate_bps -1", { rate_bps: R - 1n, max_rate_bps: 100n });
  refusedCase("max_rate_bps 2^14", { max_rate_bps: 16_384n });
  refusedCase("principal 0", { principal: 0n, cAmt: 1000n });
  refusedCase("enc key is the identity", { encX: 0n, encY: 1n });
  // Kills nothing: the witness that would separate `enc-curve-check-on-identity` were that mark wrong.
  refusedCase("enc key off the curve", { encY: point(C, 6n)[1] + 1n });
  refusedCase("lock raised by 1", { principal: 601n });
  refusedCase("change raised by 1", { cAmt: 401n });
  refusedCase("prover keeps the relayer fee", { relayer_fee: 7n });
  refusedCase("relayer_fee -1 funds extra change", { cAmt: 401n, relayer_fee: R - 1n });
  refusedCase("relayer_fee 2^64", { ...FUNDED, principal: 1n, cAmt: 0n, relayer_fee: U64 });
  refusedCase("principal 2^64", { ...FUNDED, principal: U64, cAmt: 1n });
  refusedCase("principal wraps the field", { principal: R - 100n, cAmt: 1100n });
  refusedCase("change 2^64", { ...FUNDED, principal: 1n, cAmt: U64 });
  refusedCase("change wraps the field", { principal: 1100n, cAmt: R - 100n });
  refusedCase("fee base 100", { base: 100n });

  const t = loanOfferCase(C).input;
  refused("fee q 1", { ...t, q: 1n });
  refused("fee r 1", { ...t, r: 1n });
  refused("n0 + 1", { ...t, n0: t.n0 + 1n });
  const twice = loanOfferCase(C, { principal: 1000n }).input;
  for (const k of ["inAmount", "inPrivateKey", "inBlinding", "inPathIndices", "inPathElements"])
    twice[k] = [twice[k][0], twice[k][0]];
  refused("one note spent in both inputs", { ...twice, n1: twice.n0 });
  const badPath = t.inPathElements.map((row) => [...row]);
  badPath[0][3] += 1n;
  refused("path element changed", { ...t, inPathElements: badPath });
  refused("root + 1", { ...t, root: t.root + 1n });

  // Index 2^20 walks the same path as index 0. If accepted, one note has two nullifiers.
  const far = 1n << 20n;
  const note0 = commitmentOf(C, t.inAmount[0], t.inPrivateKey[0], t.inBlinding[0]);
  refused("path index 2^20 (second nullifier for one note)", {
    ...t,
    inPathIndices: [far, t.inPathIndices[1]],
    n0: nullifierOf(C, note0, t.inPrivateKey[0], far),
  });

  // With n1 private, witness[1..7] is unchanged: only the compiled public count shows it.
  checks.push({ name: "probe: 7 public signals", probe: publicCount });
  checks.push(...hintChecks(C));
  return checks;
}
