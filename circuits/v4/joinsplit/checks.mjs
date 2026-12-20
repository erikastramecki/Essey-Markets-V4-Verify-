// What JS4C must accept and refuse. A check is data: an input and either the public signals it must yield or
// "refused". mutants.run.mjs runs the list against every mutant, test/js4c.test.mjs against the circuit.
// Names starting T- are the review's §5 rows (internal caps review notes).

import { R } from "../../../scripts/v3/spikes/crypto.mjs";
import { js4Checks } from "../../v3/joinsplit/mutants.checks.mjs";
import { js4Cases } from "../../v3/joinsplit/ref.mjs";
import {
  T,
  capCase,
  capCt,
  capOf,
  changeBlind,
  ephXOf,
  packParams,
  plainCapCt,
  plainInput,
  plainOf,
  stateOf,
} from "./ref.mjs";

const U64 = 1n << 64n;
export const NOW = 1_800_000_000n;
export const PLAIN_R = 77n;
const OSK = 101n;
const ASK = 202n;
const WRITER_EPH = 7n;

export function world(C) {
  const keys = { ownerPk: C.H([OSK]), agentPk: C.H([ASK]), capKey: 303n };
  return {
    agent: { ...keys, capSk: ASK },
    owner: { ...keys, capSk: OSK },
    limits: { capAct: 100_000n, capWin: 250_000n, winLen: 3_600n, expiry: 2_000_000_000n },
    cap: capOf(C, keys),
    written: ephXOf(C, WRITER_EPH),
  };
}

const OUT0 = { pk: 21n, blind: 22n };
const PAD = { pk: 12n, blind: 13n };
const CAPPED_IN = { amount: 600_000n, sk: 0n, blind: 3n };
const STATE_IN = { amount: 0n, sk: 0n, blind: 0n };
const AGENT_FLAGS = { capped: [1n, 0n], stIn: 1n, stOut: 1n };
const BPS100 = { bps: 100n, feeMin: 0n, feeMax: 1_000_000_000n };

export function agentSpend(C, over = {}) {
  const w = world(C);
  const { amount = 40_000n, total = 50_000n, winStart = NOW - 100n, seq = 3n, ...rest } = over;
  return capCase(C, {
    mode: 1n,
    keys: w.agent,
    flags: AGENT_FLAGS,
    ins: [CAPPED_IN, STATE_IN],
    old: { limits: w.limits, winStart, total, seq, ephX: w.written },
    out0: { ...OUT0, amount },
    out1: {},
    pad: PAD,
    now: NOW,
    ...rest,
  });
}

export function ownerCase(C, over = {}) {
  const w = world(C);
  return capCase(C, {
    mode: 2n,
    keys: w.owner,
    ins: [
      { amount: 600_000n, sk: OSK, blind: 3n },
      { amount: 400_000n, sk: OSK, blind: 5n },
    ],
    out0: { ...OUT0, amount: 250_000n },
    out1: { pk: C.H([OSK]), blind: 24n },
    pad: PAD,
    now: NOW,
    ...over,
  });
}

function plainChecks(C) {
  const cases = js4Cases(C);
  const ct = plainCapCt(C, PLAIN_R);
  // Two fixtures may share one hCtx; its eight rows are then the same, and only the rows are read from the match.
  const byCtx = new Map(Object.values(cases).map((c) => [c.publics[4], c]));
  return js4Checks(C).map((check) => {
    if (check.expect === "refused")
      return {
        ...check,
        name: `plain ${check.name}`,
        input: plainInput(check.input, { now: NOW, capCt: ct }),
      };
    const from = byCtx.get(check.expect[4]);
    const mapped = plainOf(
      C,
      { ...from, input: check.input, publics: check.expect },
      { now: NOW, capCt: ct },
    );
    return { name: `plain ${check.name}`, input: mapped.input, expect: mapped.publics };
  });
}

// Review round 1. RACE: proofs made on the state the base agent spend consumes, each on its own eph (the base is on
// feeBundle's 4). TWIN: a second cap on the first one's capKey under another owner key.
const OTHER_EPH = { fee: { eph: 5n } };
export function raceCases(C) {
  const { limits, written } = world(C);
  return {
    spend: agentSpend(C),
    otherSpend: agentSpend(C, { ...OTHER_EPH, amount: 12_345n }),
    reproved: agentSpend(C, OTHER_EPH),
    raise: ownerCase(C, {
      ins: [{ amount: 600_000n, sk: OSK, blind: 3n }, STATE_IN],
      old: { limits, winStart: NOW - 100n, total: 50_000n, seq: 3n, ephX: written },
      flags: { stIn: 1n, stOut: 1n },
      limits: { ...limits, capWin: 400_000n },
      next: { winStart: NOW - 100n, total: 50_000n },
      fee: { eph: 6n },
    }),
  };
}

const TWIN_SK = OSK + 1n;
export function twinCase(C, over = {}) {
  const w = world(C);
  return ownerCase(C, {
    keys: { ...w.owner, ownerPk: C.H([TWIN_SK]), capSk: TWIN_SK },
    ins: [{ amount: 600_000n, sk: TWIN_SK, blind: 3n }, STATE_IN],
    old: { limits: w.limits, winStart: 0n, total: 0n, seq: 0n, ephX: w.written },
    flags: { stIn: 1n },
    out1: { pk: C.H([TWIN_SK]), blind: 24n },
    ...over,
  });
}

// Review round 2. RETRY: one spend on one state proved twice, as the SDK re-proves it (fresh eph, out0 blinding and
// pad, the next 15 s grid point), beside a plain spend proved twice.
export function retryCases(C) {
  const out0 = (blind, amount) => ({ ...OUT0, blind, amount });
  const plain = (over) =>
    ownerCase(C, { mode: 0n, keys: { ownerPk: 0n, agentPk: 0n, capKey: 0n, capSk: 0n }, ...over });
  return {
    agentA: agentSpend(C, {
      out0: out0(1_111n, 40_000n),
      pad: { pk: 51n, blind: 52n },
      fee: { eph: 1_234_567n },
    }),
    agentB: agentSpend(C, {
      out0: out0(2_222n, 40_000n),
      pad: { pk: 61n, blind: 62n },
      fee: { eph: 7_654_321n },
      now: NOW + 15n,
    }),
    plainA: plain({
      out0: out0(5n, 250_000n),
      out1: { pk: C.H([OSK]), blind: 71n },
      pad: { pk: 1n, blind: 2n },
      fee: { eph: 99n },
      r: 5n,
    }),
    plainB: plain({
      out0: out0(6n, 250_000n),
      out1: { pk: C.H([OSK]), blind: 72n },
      pad: { pk: 3n, blind: 4n },
      fee: { eph: 98n },
      r: 6n,
    }),
  };
}

// SAME-SEQ: the owner sets the cap twice, so two seq-0 states of one cap sit in the tree, written on two ephs.
export function sameSeqCases(C) {
  const { limits } = world(C);
  const set = (eph) =>
    ownerCase(C, { flags: { stOut: 1n }, limits, next: { winStart: 0n, total: 0n }, fee: { eph } });
  const setA = set(4n);
  const setB = set(9n);
  return {
    setA,
    setB,
    onA: agentSpend(C, { old: setA.next }),
    onB: agentSpend(C, { old: setB.next, ins: [{ ...CAPPED_IN, blind: 5n }, STATE_IN] }),
    wrongWriter: agentSpend(C, { old: setA.next, stInEphX: setB.next.ephX }),
  };
}

// CHAIN: the second step spends the change note and the state the first step wrote, on the first call's eph_x.
export function chainCases(C) {
  const w = world(C);
  const first = agentSpend(C);
  const blind = changeBlind(C, w.agent.capKey, first.next.seq, first.next.ephX);
  const change = { amount: first.change, sk: 0n, blind };
  const second = agentSpend(C, {
    ins: [change, STATE_IN],
    old: first.next,
    amount: 10_000n,
    fee: { eph: 8n },
  });
  return { first, second };
}

const LIVE_SEQ = 4n;
const liveStateOf = (C) => ({ ...world(C), winStart: NOW - 100n, total: 90_000n, seq: LIVE_SEQ });

function zeroOwner(C) {
  const { limits, winStart, total, seq, written } = liveStateOf(C);
  return {
    ins: [{ amount: 0n, sk: OSK, blind: 3n }, STATE_IN],
    out0: { ...OUT0, amount: 0n },
    old: { limits, winStart, total, seq, ephX: written },
  };
}

// B3 (2026-12-11, review LOW-2): a zero-spend agent step consumes the state and the capped note that the
// owner's raise, pause, revoke and sweep consume, so before B3 it could win those nullifier races.
export function b3Cases(C) {
  const { limits, winStart, total, seq, written } = liveStateOf(C);
  const live = { limits, winStart, total, seq, ephX: written };
  const onLive = { ins: [{ amount: 600_000n, sk: OSK, blind: 3n }, STATE_IN], old: live };
  const write = (over) => ownerCase(C, { ...onLive, flags: { stIn: 1n, stOut: 1n }, ...over });
  const pause = write({
    limits: { ...limits, capWin: 0n },
    next: { winStart: 0n, total: 0n },
    fee: { eph: 11n },
  });
  const setZeroCap = ownerCase(C, {
    flags: { stOut: 1n },
    limits: { ...limits, capAct: 0n },
    next: { winStart: 0n, total: 0n },
    fee: { eph: 12n },
  });
  const zeroOn = (old) => agentSpend(C, { old, amount: 0n, fee: { eph: 13n } });
  return {
    one: agentSpend(C, { old: live, amount: 1n }),
    zero: zeroOn(live),
    zeroNote: agentSpend(C, { old: live, ins: [{ ...CAPPED_IN, amount: 0n }, STATE_IN], amount: 0n }),
    paused: zeroOn(pause.next),
    zeroCap: zeroOn(setZeroCap.next),
    pause,
    setZeroCap,
    raise: write({ limits: { ...limits, capWin: 400_000n }, next: { winStart, total }, fee: { eph: 14n } }),
    revoke: ownerCase(C, { ...onLive, flags: { stIn: 1n }, fee: { eph: 15n } }),
    sweep: ownerCase(C, {
      ins: [CAPPED_IN, { amount: 400_000n, sk: 0n, blind: 5n }],
      flags: { capped: [1n, 1n] },
      fee: { eph: 16n },
    }),
  };
}

export function js4cChecks(C) {
  const w = world(C);
  const L = w.limits;
  const checks = plainChecks(C);
  const accepted = (name, c) => checks.push({ name, input: c.input, expect: c.publics });
  const refused = (name, c) => checks.push({ name: `refused: ${name}`, input: c.input, expect: "refused" });
  const tRefused = (id, name, c) =>
    checks.push({ name: `${id} refused: ${name}`, input: c.input, expect: "refused" });

  const t = js4Cases(C).transfer_fee0;
  const ct = plainCapCt(C, PLAIN_R);
  const junk = { capSk: 9n, ownerPk: 8n, agentPk: 7n, capKey: 6n, stParams: R - 1n, stSeq: R - 2n };
  accepted("plain: cap inputs are free", plainOf(C, t, { now: NOW, capCt: [R - 1n, 5n], cap: junk }));
  accepted("plain: mode 7 is plain", plainOf(C, t, { now: NOW, capCt: ct, cap: { mode: 7n } }));
  accepted("plain: now_s 2^64 - 1", plainOf(C, t, { now: U64 - 1n, capCt: ct }));
  refused("plain now_s 2^64", plainOf(C, t, { now: U64, capCt: ct, cap: { stWinStart_s: 5n } }));
  refused("plain now_s p - 1", plainOf(C, t, { now: R - 1n, capCt: ct }));
  refused("plain stTotal 2^64", plainOf(C, t, { now: NOW, capCt: ct, cap: { stTotal: U64 } }));
  refused("plain stWinStart_s 2^64", plainOf(C, t, { now: NOW, capCt: ct, cap: { stWinStart_s: U64 } }));

  const plainKeys = { ...w.owner, capSk: 0n };
  const plainMode = (over) => ownerCase(C, { mode: 0n, keys: plainKeys, ...over });
  refused("plain mode opens a capped note", plainMode({ flags: { capped: [1n, 0n] } }));
  refused("plain mode opens a capped note in slot 1", plainMode({ flags: { capped: [0n, 1n] } }));
  refused(
    "plain mode consumes a state",
    plainMode({ ins: [{ amount: 600_000n, sk: OSK, blind: 3n }, STATE_IN], flags: { stIn: 1n } }),
  );
  refused("plain mode writes a state", plainMode({ flags: { stOut: 1n }, limits: L }));

  const base = agentSpend(C);
  accepted("agent: spend under the cap", base);
  accepted(
    "T-EQ agent: spend exactly capAct, total exactly capWin",
    agentSpend(C, { amount: L.capAct, total: 150_000n }),
  );
  tRefused("T-WIN", "total one over capWin", agentSpend(C, { amount: 50_001n, total: 200_000n }));
  tRefused("T-ACT", "spend one over capAct", agentSpend(C, { amount: L.capAct + 1n, total: 0n }));

  const full = { total: L.capWin, amount: L.capAct };
  accepted(
    "T-ROLL agent: the window rolls at exactly winStart + winLen",
    agentSpend(C, { ...full, winStart: NOW - L.winLen }),
  );
  tRefused(
    "T-ROLL",
    "one second before the roll a full window",
    agentSpend(C, { ...full, amount: 1n, winStart: NOW - L.winLen + 1n }),
  );
  accepted(
    "T-ROLL agent: one second before the roll the total carries",
    agentSpend(C, { total: 100_000n, winStart: NOW - L.winLen + 1n }),
  );
  tRefused("T-ROLL", "now_s before winStart", agentSpend(C, { total: 0n, winStart: NOW + 15n }));
  accepted("agent: now_s exactly winStart", agentSpend(C, { winStart: NOW }));

  const expiring = (expiry) =>
    agentSpend(C, {
      old: { limits: { ...L, expiry }, winStart: NOW - 100n, total: 0n, seq: 3n, ephX: w.written },
    });
  accepted("T-EXPIRY agent: now_s + 120 exactly expiry", expiring(NOW + 120n));
  tRefused("T-EXPIRY", "now_s + 120 one past expiry", expiring(NOW + 119n));

  const fees = { wd: 30_000n, relayerFee: 7n, fee: BPS100 };
  const laneFee = 300n;
  const underFees = L.capAct - fees.wd - laneFee - fees.relayerFee;
  accepted(
    "T-FEE agent: out0, the amount paid out, the lane fee and the relayer fee are exactly capAct",
    agentSpend(C, { ...fees, amount: underFees, total: 0n }),
  );
  tRefused(
    "T-FEE",
    "the fees put the spend one over capAct",
    agentSpend(C, { ...fees, amount: underFees + 1n, total: 0n }),
  );
  tRefused(
    "T-FEE",
    "over capAct with the fees left out of the count",
    agentSpend(C, { ...fees, amount: underFees + 1n, total: 0n, next: { total: underFees + 1n + fees.wd } }),
  );
  tRefused(
    "T-FEE",
    "the fees put the total one over capWin",
    agentSpend(C, { ...fees, amount: 50_000n - fees.wd - laneFee - fees.relayerFee + 1n, total: 200_000n }),
  );
  tRefused(
    "T-FEE",
    "the lane fee alone puts the spend one over capAct",
    agentSpend(C, { wd: 30_000n, fee: BPS100, amount: L.capAct - 30_000n - laneFee + 1n, total: 0n }),
  );
  tRefused(
    "T-FEE",
    "the relayer fee alone puts the spend one over capAct",
    agentSpend(C, { relayerFee: 7n, amount: L.capAct - 6n, total: 0n }),
  );
  // Caps circuits review round 2: a witness that writes a total counting less than the spend is refused, whatever
  // part of the spend it leaves out.
  const outOnly = L.capAct - 10n;
  tRefused(
    "T-FEE",
    "out0 under capAct, the amount paid out and the fees over it, a total of out0 alone",
    agentSpend(C, { ...fees, amount: outOnly, total: 0n, next: { total: outOnly } }),
  );
  const noWd = L.capAct - 400n;
  tRefused(
    "T-FEE",
    "the amount paid out puts the spend over capAct, a total without it",
    agentSpend(C, { ...fees, amount: noWd, total: 0n, next: { total: noWd + laneFee + fees.relayerFee } }),
  );
  accepted("B3 agent: spend 1 made only of the relayer fee", agentSpend(C, { relayerFee: 1n, amount: 0n }));

  const offPath = (leaves) => [leaves[0], leaves[1] + 1n];
  const zeroRevoke = (over) => ownerCase(C, { ...zeroOwner(C), flags: { stIn: 1n }, ...over });
  accepted("T-ROOT owner: revoke on zero-amount notes", zeroRevoke());
  tRefused("T-ROOT", "owner state not in the tree, zero-amount notes", zeroRevoke({ tree: offPath }));
  tRefused("T-ROOT", "agent state not in the tree, a real capped note", agentSpend(C, { tree: offPath }));

  const b3 = b3Cases(C);
  accepted("B3 agent: spend 1", b3.one);
  tRefused("B3", "agent zero spend", b3.zero);
  tRefused("B3", "agent zero spend on a zero capped note", b3.zeroNote);
  tRefused("B3", "paused agent (capWin 0) zero spend", b3.paused);
  tRefused("B3", "zero-cap agent (capAct 0) zero spend", b3.zeroCap);
  accepted("B3 owner: pause, capWin 0, on the raced state", b3.pause);
  accepted("B3 owner: set capAct 0", b3.setZeroCap);
  accepted("B3 owner: raise on the raced state", b3.raise);
  accepted("B3 owner: revoke on the raced state", b3.revoke);
  accepted("B3 owner: sweep the raced capped note", b3.sweep);

  accepted("T-REPLAY agent: the same state at tree index 0", agentSpend(C, { swap: true, amount: 10_000n }));
  accepted("T-REPLAY agent: the next state", agentSpend(C, { seq: 4n, total: 90_000n }));
  tRefused("T-REPLAY", "n1 is not the state's nullifier", agentSpend(C, { n1: base.input.n1 + 1n }));
  const idle = C.H([0n, C.H([0n]), 0n]);
  tRefused(
    "T-REPLAY",
    "n1 is the slot's note nullifier, not the state's",
    agentSpend(C, { n1: C.H([idle, 1n, C.H([0n, idle, 1n])]) }),
  );
  accepted(
    "agent: a capped note's nullifier ignores the sk input",
    agentSpend(C, { ins: [{ ...CAPPED_IN, sk: 5n }, STATE_IN] }),
  );

  const ownNote = { amount: 600_000n, sk: ASK, blind: 3n };
  refused(
    "agent input 0 is a plain note",
    agentSpend(C, { ins: [ownNote, STATE_IN], flags: { ...AGENT_FLAGS, capped: [0n, 0n] } }),
  );
  refused(
    "agent names a state without consuming one",
    agentSpend(C, {
      ins: [CAPPED_IN, { amount: 0n, sk: ASK, blind: 5n }],
      flags: { ...AGENT_FLAGS, stIn: 0n },
      total: 0n,
    }),
  );
  refused("agent writes a plain pad", agentSpend(C, { flags: { ...AGENT_FLAGS, stOut: 0n } }));
  refused("agent with another key", agentSpend(C, { keys: { ...w.agent, capSk: ASK + 1n } }));
  refused("agent mode holding the owner's key", agentSpend(C, { keys: { ...w.agent, capSk: OSK } }));
  refused("agent change to its own plain key", agentSpend(C, { out1: { pk: C.H([ASK]) } }));
  refused(
    "agent change blinding from seq, not seq + 1",
    agentSpend(C, { out1: { blind: changeBlind(C, 303n, 3n, base.rows.eph_x) } }),
  );
  refused("agent change blinding free", agentSpend(C, { out1: { blind: 24n } }));
  refused(
    "R2 agent change blinding without the proof's ephX",
    agentSpend(C, { out1: { blind: C.H([T.CAPCB, 303n, 4n]) } }),
  );
  refused(
    "R2 agent change blinding on ephX 0",
    agentSpend(C, { out1: { blind: changeBlind(C, 303n, 4n, 0n) } }),
  );
  refused(
    "R2 agent change blinding on the state writer's ephX",
    agentSpend(C, { out1: { blind: changeBlind(C, 303n, 4n, w.written) } }),
  );
  refused(
    "agent raises capWin",
    agentSpend(C, { limits: { ...L, capWin: L.capWin + 1n }, amount: 50_001n, total: 200_000n }),
  );
  refused("agent drops the carried total", agentSpend(C, { next: { total: 40_000n } }));
  refused("agent restarts the window early", agentSpend(C, { next: { winStart: NOW } }));
  refused(
    "agent keeps a rolled window's start",
    agentSpend(C, { winStart: NOW - L.winLen, next: { winStart: NOW - L.winLen } }),
  );
  refused(
    "agent keeps a rolled window's total",
    agentSpend(C, { winStart: NOW - L.winLen, next: { total: 90_000n } }),
  );

  const split = (limits, over) =>
    agentSpend(C, {
      old: { params: packParams(L), limits, winStart: NOW - 100n, total: 0n, seq: 3n, ephX: w.written },
      ...over,
    });
  refused(
    "agent re-splits params: capAct + 2^64, capWin - 1",
    split({ ...L, capAct: L.capAct + U64, capWin: L.capWin - 1n }, { amount: 150_000n }),
  );
  refused(
    "agent re-splits params: capWin + 2^64, winLen - 1",
    split({ ...L, capWin: L.capWin + U64, winLen: L.winLen - 1n }, { amount: 60_000n, total: 200_000n }),
  );
  refused(
    "agent re-splits params: winLen + 2^32, expiry - 1",
    split(
      { ...L, winLen: L.winLen + (1n << 32n), expiry: L.expiry - 1n },
      { total: 100_000n, winStart: NOW - L.winLen },
    ),
  );

  const other = capOf(C, { ...w.agent, ownerPk: C.H([OSK + 1n]) });
  const otherState = stateOf(C, other.capId, 303n, {
    params: packParams(L),
    winStart: NOW - 100n,
    total: 0n,
    seq: 3n,
    ephX: w.written,
  });
  refused(
    "agent state of another cap in the tree",
    agentSpend(C, { total: 0n, tree: (leaves) => [leaves[0], otherState.leaf] }),
  );
  const otherNote = C.H([CAPPED_IN.amount, other.cpk, CAPPED_IN.blind]);
  refused(
    "agent capped note of another cap in the tree",
    agentSpend(C, { tree: (leaves) => [otherNote, leaves[1]] }),
  );

  refused("agent cap_ct0 off by one", agentSpend(C, { capCt: [base.ct[0] + 1n, base.ct[1]] }));
  refused("agent cap_ct1 off by one", agentSpend(C, { capCt: [base.ct[0], base.ct[1] + 1n] }));
  refused("agent cap_ct rows swapped", agentSpend(C, { capCt: [base.ct[1], base.ct[0]] }));
  refused("agent cap_ct is the plain-mode pair", agentSpend(C, { capCt: ct }));

  const liveState = { limits: L, winStart: NOW - 100n, total: 90_000n, seq: 4n, ephX: w.written };
  const withState = { ins: [{ amount: 600_000n, sk: OSK, blind: 3n }, STATE_IN], old: liveState };
  const setSpec = { flags: { stOut: 1n }, limits: L, next: { winStart: 0n, total: 0n } };
  const set = ownerCase(C, {
    ...setSpec,
    out0: { ...OUT0, pk: w.cap.cpk, amount: 250_000n },
  });
  accepted("owner: set, state seq 0, funds cpk", set);
  const raised = { ...L, capWin: 400_000n };
  accepted(
    "owner: raise, total carried",
    ownerCase(C, {
      ...withState,
      flags: { stIn: 1n, stOut: 1n },
      limits: raised,
      next: { winStart: NOW - 100n, total: 90_000n },
    }),
  );
  accepted(
    "owner: pause, capWin 0",
    ownerCase(C, {
      ...withState,
      flags: { stIn: 1n, stOut: 1n },
      limits: { ...L, capWin: 0n },
      next: { winStart: 0n, total: 0n },
    }),
  );
  accepted("owner: revoke, plain pad", ownerCase(C, { ...withState, flags: { stIn: 1n } }));
  const twoCapped = [CAPPED_IN, { amount: 400_000n, sk: 0n, blind: 5n }];
  accepted("owner: sweep two capped notes", ownerCase(C, { ins: twoCapped, flags: { capped: [1n, 1n] } }));
  accepted(
    "owner: capped note and plain note",
    ownerCase(C, { ins: [CAPPED_IN, { amount: 400_000n, sk: OSK, blind: 5n }], flags: { capped: [1n, 0n] } }),
  );
  accepted(
    "owner: capped note in, state in, state out",
    ownerCase(C, {
      ins: [CAPPED_IN, STATE_IN],
      old: liveState,
      flags: { capped: [1n, 0n], stIn: 1n, stOut: 1n },
      limits: L,
      next: { winStart: 0n, total: 0n },
    }),
  );
  accepted("owner: no cap object, a plain spend", ownerCase(C));

  const race = raceCases(C);
  accepted("MEDIUM-1 agent: the same state, another spend, another eph", race.otherSpend);
  accepted("MEDIUM-1 agent: the same spend re-proved on another eph", race.reproved);
  accepted("MEDIUM-1 owner: a raise on the state the agent spends, another eph", race.raise);
  refused("agent cap_ct padded on another proof's ephX", agentSpend(C, { capCt: race.reproved.ct }));

  const twin = twinCase(C);
  const firstNul = stateOf(C, w.cap.capId, w.owner.capKey, {
    params: packParams(L),
    winStart: 0n,
    total: 0n,
    seq: 0n,
    ephX: w.written,
  });
  const baseRows = { ...base.next, change: base.change, params: packParams(L) };
  accepted("LOW-1 owner: a second cap on the same capKey revokes its own seq-0 state", twin);
  refused(
    "LOW-1 a second cap on the same capKey publishes the first cap's seq-0 state nullifier",
    twinCase(C, { n1: firstNul.nul }),
  );
  refused(
    "LOW-1 agent cap_ct padded under a second cap on the same capKey",
    agentSpend(C, { capCt: capCt(C, { ...base.ctAt, capId: twin.cap.capId }, baseRows) }),
  );

  const retry = retryCases(C);
  accepted("R2 agent: a spend proved on eph 1234567", retry.agentA);
  accepted("R2 agent: the same spend on the same state proved again on eph 7654321", retry.agentB);
  accepted("R2 plain: a spend proved on eph 99", retry.plainA);
  accepted("R2 plain: the same spend proved again on eph 98", retry.plainB);

  const same = sameSeqCases(C);
  accepted("R2 owner: the cap set on eph 4, a seq-0 state", same.setA);
  accepted("R2 owner: the cap set again on eph 9, a second seq-0 state", same.setB);
  accepted("R2 agent: consumes the seq-0 state written on eph 4", same.onA);
  accepted("R2 agent: consumes the seq-0 state written on eph 9", same.onB);
  refused("R2 agent names another proof's ephX as the writer of its state", same.wrongWriter);
  refused(
    "R2 agent names another writer for a state written on the ephX it proves on",
    agentSpend(C, {
      old: { limits: L, winStart: NOW - 100n, total: 50_000n, seq: 3n, ephX: base.rows.eph_x },
      stInEphX: w.written,
    }),
  );
  accepted("R2 agent: the next step spends the change and the state the first wrote", chainCases(C).second);

  const notOwner = { ...w.owner, capSk: OSK + 1n };
  refused(
    "owner sweep with another key",
    ownerCase(C, { keys: notOwner, ins: twoCapped, flags: { capped: [1n, 1n] } }),
  );
  refused(
    "owner sweep with the agent's key",
    ownerCase(C, { keys: { ...w.owner, capSk: ASK }, ins: twoCapped, flags: { capped: [1n, 1n] } }),
  );
  refused(
    "owner set with another key",
    ownerCase(C, {
      keys: notOwner,
      ins: twoCapped.map((n) => ({ ...n, sk: OSK })),
      flags: { stOut: 1n },
      limits: L,
    }),
  );
  refused(
    "owner consumes a state not in the tree",
    ownerCase(C, { ...withState, flags: { stIn: 1n }, tree: offPath }),
  );
  refused(
    "state input with an amount",
    ownerCase(C, {
      ins: [withState.ins[0], { ...STATE_IN, amount: 5n }],
      old: liveState,
      flags: { stIn: 1n },
    }),
  );
  refused("owner cap_ct0 off by one", ownerCase(C, { ...setSpec, capCt: [set.ct[0] + 1n, set.ct[1]] }));
  refused("owner cap_ct1 off by one", ownerCase(C, { ...setSpec, capCt: [set.ct[0], set.ct[1] + 1n] }));

  const setWith = (limits, next = {}) =>
    ownerCase(C, { flags: { stOut: 1n }, limits, next: { winStart: 0n, total: 0n, ...next } });
  accepted(
    "owner: every limb at its maximum",
    setWith(
      { capAct: U64 - 1n, capWin: U64 - 1n, winLen: (1n << 32n) - 1n, expiry: U64 - 1n },
      { winStart: U64 - 1n, total: U64 - 1n },
    ),
  );
  refused("owner sets capAct 2^64", setWith({ ...L, capAct: U64 }));
  refused("owner sets capWin 2^64", setWith({ ...L, capWin: U64 }));
  refused("owner sets winLen 2^32", setWith({ ...L, winLen: 1n << 32n }));
  refused("owner sets expiry 2^64", setWith({ ...L, expiry: U64 }));
  for (const limb of ["capAct", "capWin", "winLen", "expiry"])
    refused(`owner sets ${limb} p - 1`, setWith({ ...L, [limb]: R - 1n }));
  refused("owner sets total p - 1", setWith(L, { total: R - 1n }));
  refused("owner sets winStart p - 1", setWith(L, { winStart: R - 1n }));
  refused("owner sets total 2^64", setWith(L, { total: U64 }));
  refused("owner sets winStart 2^64", setWith(L, { winStart: U64 }));

  const zeroIns = [
    { amount: 0n, sk: OSK, blind: 3n },
    { amount: 0n, sk: OSK, blind: 5n },
  ];
  const zeroOut = { out0: { ...OUT0, amount: 0n } };
  refused(
    "capped flag 2 on input 0",
    ownerCase(C, { ins: zeroIns, ...zeroOut, flags: { capped: [2n, 0n] } }),
  );
  refused(
    "capped flag 2 on input 1",
    ownerCase(C, { ins: zeroIns, ...zeroOut, flags: { capped: [0n, 2n] } }),
  );
  refused("stIn flag 2", ownerCase(C, { ins: zeroIns, ...zeroOut, old: liveState, flags: { stIn: 2n } }));
  refused(
    "stOut flag 2",
    ownerCase(C, { flags: { stOut: 2n }, limits: L, next: { winStart: 0n, total: 0n } }),
  );
  return checks;
}
