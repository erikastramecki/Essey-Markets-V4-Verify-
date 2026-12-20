// What loan_action must accept and refuse, as data: an input and either the seven publics ref.mjs gives it or
// "refused", with `at` the text of the LoanAction line that must refuse it. mutants.run.mjs runs the list against
// the circuit and every mutant.

import { interestCircuit } from "../../v3/ref/interest.mjs";
import { PAIR_ACTIONS, ZP_ACTIONS, buildAll, r3LibRefused, r3Refused } from "./gen-inputs.mjs";
import { ACTIONS, PUBLICS, R, publicsOf } from "./ref.mjs";

async function accepted(name, input) {
  const { publics } = await publicsOf(input);
  return { name, input, expect: PUBLICS.map((k) => publics[k]) };
}

const U = (n) => 1n << BigInt(n);

const LINE = "v4-loan_action-loan_action-LoanAction-";

// Inputs the real circuit refuses and the matching deletion accepts. Each name is the mutant id.
function r3Gaps(all, built) {
  const n = all.cases.noop.input;
  const bad = (id, base, over) => ({ name: `r3 ${id}`, input: { ...base, ...over }, expect: "refused" });
  const { open, settle, repay, heartbeat, topup, cancel, reclaim_coll, keeper_read } = Object.fromEntries(
    Object.entries(all.cases).map(([name, made]) => [name, made.input]),
  );
  const refi = all.cases.refi_open.input;
  const matured = interestCircuit(0n, 0n, 1000n);
  const lent = (principal) => {
    const row = interestCircuit(principal, open.max_rate_bps, open.term_ms);
    return { principal, q_term: row.q_term, r_term: row.r_term, q_intr: row.q_intr, r_intr: row.r_intr };
  };
  return [
    ...Object.entries(built).map(([line, input]) => bad(LINE + line, input, {})),
    bad(`${LINE}L450`, reclaim_coll, { collAmt: reclaim_coll.collAmt + 1n }),
    bad(`${LINE}L459`, repay, { lenderPk: repay.lenderPk + 1n }),
    bad(`${LINE}L466`, repay, { saltOld: repay.saltOld + 1n }),
    bad(`${LINE}L484`, settle, { salt_req: settle.salt_req + 1n }),
    bad(`${LINE}L500`, open, lent(0n)),
    bad(`${LINE}L675`, open, lent(3n * open.principal)),
    bad(`${LINE}L781`, topup, { cAmt: topup.cAmt + 1n }),
    bad(`${LINE}L890`, settle, { now_s: settle.close_s - 1n }),
    bad(`${LINE}L897`, cancel, { authSk: 1n }),
    bad(`${LINE}L913`, heartbeat, { expQ: heartbeat.expQ + 300n }),
    bad(`${LINE}L935`, keeper_read, { now_s: keeper_read.hb_expiry_s - 1n }),
    bad(`${LINE}L942`, keeper_read, { relayerField: 0n }),
    bad("v4-loan_action-loan_action-LoanAction-L495", n, {
      term_ms: 1000n,
      q_term: matured.q_term,
      r_term: matured.r_term,
      q_intr: matured.q_intr,
      r_intr: matured.r_intr,
      now_s: U(64) - 1n,
    }),
    bad("v4-loan_action-loan_action-LoanAction-L225", n, { act: 17n }),
    bad("v4-loan_action-loan_action-LoanAction-L276", refi, { pUpSpot: 0n }),
    bad("v4-loan_action-loan_action-LoanAction-L341", open, { hMarket: open.hMarket + 1n }),
    bad("v4-loan_action-loan_action-LoanAction-L881", open, { kWin: 2n }),
    bad("v4-loan_action-loan_action-LoanAction-L323", n, { locked: 2n }),
    bad("v4-loan_action-loan_action-LoanAction-L636", n, { hbK: 2n }),
    bad("v4-loan_action-loan_action-LoanAction-L296", n, { hb_gap_s: U(32) }),
    bad("v4-loan_action-loan_action-LoanAction-L284", n, { gridStart_s: U(64) }),
    bad("v4-loan_action-loan_action-LoanAction-L286", n, { close_s: U(64) }),
    bad("v4-loan_action-loan_action-LoanAction-L288", n, { settle_by_s: U(64) }),
    bad("v4-loan_action-loan_action-LoanAction-L290", n, { hb_expiry_s: U(64) }),
    bad("v4-loan_action-loan_action-LoanAction-L292", n, { hb_at_s: U(64) }),
    bad("v4-loan_action-loan_action-LoanAction-L294", n, { floor_price: U(64) }),
    bad("v4-loan_action-loan_action-LoanAction-L298", n, { pDown: U(64) }),
    bad("v4-loan_action-loan_action-LoanAction-L300", n, { pUpSpot: U(64) }),
    bad("v4-loan_action-loan_action-LoanAction-L302", n, { pUpEma: U(64) }),
    bad("v4-loan_action-loan_action-LoanAction-L304", n, { floorPub: [U(64), n.floorPub[1], n.floorPub[2]] }),
    bad("v4-loan_action-loan_action-LoanAction-L309", n, { addAmt: U(64) }),
    bad("v4-loan_action-loan_action-LoanAction-L685", n, { expQ: U(55) }),
    bad("v4-loan_action-loan_action-LoanAction-L948", n, { nonce: U(64) }),
  ];
}

// The same for the library templates LoanAction instantiates. A range deletion is shown by the value just past the
// range (2^nb, or R - 1 where a comparator still caps it from above); a division by a witness that keeps every other
// division check.
function r3LibGaps(all, built) {
  const bad = (id, base, over) => ({ name: `r3 ${id}`, input: { ...base, ...over }, expect: "refused" });
  const n = all.cases.noop.input;
  const open = all.cases.open.input;
  const dflt = all.cases.default.input;
  const top = interestCircuit(U(64) - 1n, 10_000n, 7_776_000_000n);
  const long = interestCircuit(0n, 0n, 7_776_000_001n);
  const denSpot = 10n ** (open.c_dec + open.expo);
  const denWide = 10n ** (n.c_dec + 11n);
  const short = (dflt.q_seize - 1n) * dflt.keeper_default_bps;
  return [
    ...Object.entries(built).map(([id, input]) => bad(id, input, {})),
    bad("v3-lib-fee_flat-FeeFlat-L107", n, { fee_salt: n.fee_salt + 1n }),
    bad("v3-lib-interest-Interest-L42", n, { max_rate_bps: 10_001n }),
    bad("v3-lib-interest-Interest-L52", n, {
      term_ms: 7_776_000_001n,
      q_term: long.q_term,
      r_term: long.r_term,
    }),
    bad("v3-lib-interest-Interest-L34", n, { max_rate_bps: R - 1n }),
    bad("v3-lib-interest-Interest-L90", n, {
      principal: U(64) - 1n,
      max_rate_bps: 10_000n,
      term_ms: 7_776_000_000n,
      q_term: top.q_term,
      r_term: top.r_term,
      q_intr: top.q_intr,
      r_intr: top.r_intr,
    }),
    bad("v3-lib-value-ValueAt-L122", open, { q_spot: open.q_spot - 1n, r_spot: open.r_spot + denSpot }),
    bad("v3-lib-value-ValueAt-L124", open, { q_spot: open.q_spot + 1n }),
    // n = 0 and q * 10^20 + r = R: the wrapped quotient fits 188 bits and not 128.
    bad("v3-lib-value-ValueAt-L108", n, { expo: 11n, q_spot: R / denWide, r_spot: R % denWide }),
    bad("v3-lib-value-ValueAt-L115", open, { q_spot: open.q_spot + 1n, r_spot: R + open.r_spot - denSpot }),
    bad("v3-lib-value-CollFor-L215", dflt, {
      q_seize: dflt.q_seize - 1n,
      r_seize: dflt.r_seize + dflt.pUpSpot,
      q_kf: short / 10_000n,
      r_kf: short % 10_000n,
    }),
    bad("v3-lib-value-CollFor-L217", dflt, { r_seize: (dflt.r_seize + 1n) % dflt.pUpSpot }),
    bad("v3-lib-value-CollFor-L208", n, { q_seize: 1n, r_seize: R - 1n }),
    bad("v3-lib-value-OverLine-L232", n, { owed: U(64) }),
    bad("v4-lib-health_parts-Bps10k-L35", n, { bonus_bps: 10_001n }),
    bad("v4-lib-health_parts-Bps10k-L27", n, { keeper_liq_bps: R - 1n }),
    bad("v4-lib-health_parts-DeadlineEarly-L61", n, { maturity_s: U(64) }),
    bad("v4-lib-lock_v4-LockV4-L21", n, { lockAmt: U(64) }),
    bad("v4-lib-lock_v4-LockV4-L23", n, { unlock_s: U(64) }),
  ];
}

export async function loanActionChecks() {
  const all = await buildAll();
  const checks = [...r3Gaps(all, await r3Refused()), ...r3LibGaps(all, await r3LibRefused())];
  for (const a of ACTIONS) checks.push(await accepted(a, all.cases[a].input));
  for (const a of PAIR_ACTIONS) checks.push(await accepted(`pair/${a}`, all.pair[a].input));
  for (const a of ZP_ACTIONS) checks.push(await accepted(`zp/${a}`, all.zp[a]));
  for (const [name, input] of Object.entries(all.negatives)) checks.push({ name, input, expect: "refused" });
  for (const [name, m] of Object.entries(all.mutants))
    checks.push(
      m.want.refused
        ? { name, input: m.input, expect: "refused", at: m.want.refused }
        : await accepted(name, m.input),
    );
  return checks;
}
