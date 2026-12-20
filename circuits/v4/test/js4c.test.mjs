// HEAVY: one circom compile of js4c (about 1.4 GB). Run it alone, never beside another compile.

import assert from "node:assert/strict";
import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { after, before, describe, test } from "node:test";
import { fileURLToPath } from "node:url";
import { DOM, R, loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { loadFixtures, poseidonArities } from "../../v3/joinsplit/harness.mjs";
import { applyEdits, failure } from "../../v3/joinsplit/mutants.run.mjs";
import { compile, witness } from "../../v3/test/kit.mjs";
import {
  NOW,
  PLAIN_R,
  b3Cases,
  chainCases,
  js4cChecks,
  raceCases,
  retryCases,
  sameSeqCases,
  twinCase,
  world,
} from "../joinsplit/checks.mjs";
import { KAT_CHECKS, kat } from "../joinsplit/gen-move-kat.mjs";
import { JS4C_MUTANTS } from "../joinsplit/mutants.mjs";
import {
  CTX_ROWS,
  T,
  TAG_TEXT,
  changeBlind,
  openCapCt,
  packParams,
  plainCapCt,
  plainInput,
  stateOf,
} from "../joinsplit/ref.mjs";
import { KEY_FILES, KIND_JS4C, LABEL, sha256, sourcesOf, vkOf } from "../joinsplit/testonly-key.mjs";

const V4 = join(dirname(fileURLToPath(import.meta.url)), "..");
const CIRCUITS = join(V4, "..");
const JS4C = join(V4, "joinsplit/js4c.circom");
const REVIEW_TESTS = ["T-WIN", "T-ACT", "T-EQ", "T-REPLAY", "T-EXPIRY", "T-FEE", "T-ROLL", "T-ROOT"];
const REVIEW_MUTANTS = ["M-ROOT", "M-NOWGE", "M-FEE", "M-ACT", "M-OWN", "M-CHG"];

describe("JS4C", { timeout: 900_000 }, () => {
  let C;
  let built;
  let checks;
  let dir;
  const named = (name) => checks.find((c) => c.name === name) ?? assert.fail(`no check "${name}"`);
  const publicsOf = async (input) => (await witness(built, input)).slice(1, 6).map(BigInt);

  before(async () => {
    C = await loadCrypto();
    checks = js4cChecks(C);
    dir = mkdtempSync(join(tmpdir(), "v4-js4c-"));
    built = compile(JS4C, dir);
  });
  after(() => rmSync(dir, { recursive: true, force: true }));

  test("5 public outputs in pool order, no public input, fits 2^17, Poseidon arity <= 16", () => {
    console.log("JS4C constraints", built.counts);
    assert.equal(built.counts.publicInputs, 0);
    assert.equal(built.counts.publicOutputs, 5);
    assert.ok(built.counts.total + built.counts.nPublic < 2 ** 17, `constraints ${built.counts.total}`);
    const arities = poseidonArities(JS4C);
    assert.ok(arities.includes(12) && arities.includes(7) && arities.every((n) => n <= 16));
    const sym = readFileSync(built.sym, "utf8").split("\n");
    const order = ["rootOut", "n0Out", "n1Out", "hOut", "hCtx"];
    assert.deepEqual(
      order.map((name) => sym.find((line) => line.endsWith(`,main.${name}`)).split(",")[1]),
      ["1", "2", "3", "4", "5"],
    );
  });

  test("the nine tags are their ASCII text in domains_v4.circom", () => {
    const src = readFileSync(join(V4, "lib/domains_v4.circom"), "utf8");
    for (const [name, text] of Object.entries(TAG_TEXT)) {
      const m = src.match(
        new RegExp(`// ${text}\\b[^\\n]*\\nfunction DOM_${name}\\(\\) \\{\\n {4}return (\\d+);`),
      );
      assert.ok(m, `DOM_${name}`);
      assert.equal(BigInt(m[1]), T[name], text);
    }
    assert.equal(Object.keys(TAG_TEXT).length, 9);
  });

  // The fixtures are JS4's own: circuits/v3/test/a07-js4.test.mjs holds the JS4 circuit to these publics.
  test("differential: plain mode gives JS4's root, n0, n1 and hOut on every committed JS4 fixture", async () => {
    const doc = loadFixtures(join(CIRCUITS, "v3/joinsplit/fixtures.json"));
    const ct = plainCapCt(C, PLAIN_R);
    assert.equal(Object.keys(doc.cases).length, 11);
    for (const [name, c] of Object.entries(doc.cases)) {
      const got = await publicsOf(plainInput(c.input, { now: NOW, capCt: ct }));
      assert.deepEqual(got.slice(0, 4).map(String), c.publics.slice(0, 4), name);
      const m = c.move;
      const js4Rows = [m.public_amount, m.ext_hash, m.fee_commit, m.eph_x, m.eph_y, m.fee_ct, m.cfg_version];
      const rows = [...js4Rows, c.input.relayer_fee];
      assert.equal(
        String(C.H([DOM.JS, ...rows])),
        c.publics[4],
        `${name}: the eight rows are JS4's hCtx rows`,
      );
      assert.equal(got[4], C.H([T.JS2, ...rows, NOW, ...ct]), `${name}: hCtx is the twelve-row fold`);
      assert.notEqual(String(got[4]), c.publics[4], `${name}: a JS4C proof carries no JS4 digest`);
    }
  });

  test("every check: accepted with the reference publics, or refused by a constraint", async () => {
    for (const id of REVIEW_TESTS)
      assert.ok(
        checks.some((c) => c.name.startsWith(`${id} `)),
        `no check for ${id}`,
      );
    const red = [];
    for (const check of checks) {
      const why = await failure(built, 5, check);
      if (why) red.push(`${check.name}: ${why}`);
    }
    assert.deepEqual(red, []);
  });

  test("every check input names exactly the circuit's inputs", () => {
    const src = readFileSync(JS4C, "utf8");
    const want = [...src.matchAll(/signal input (\w+)/g)].map((m) => m[1]).sort();
    for (const check of checks) assert.deepEqual(Object.keys(check.input).sort(), want, check.name);
  });

  test("T-REPLAY: a state has one nullifier wherever its leaf sits, and the next state another", () => {
    const first = named("agent: spend under the cap").expect;
    const again = named("T-REPLAY agent: the same state at tree index 0").expect;
    const next = named("T-REPLAY agent: the next state").expect;
    assert.equal(again[2], first[2]);
    assert.notEqual(again[0], first[0]);
    assert.notEqual(again[1], first[1]);
    assert.notEqual(next[2], first[2]);
    const w = world(C);
    assert.equal(first[2], C.H([T.CAPNUL, w.cap.capId, w.agent.capKey, 3n]));
  });

  test("T-FEE: the counted spend is out0 + the amount paid out + the lane fee + the relayer fee", () => {
    const name =
      "T-FEE agent: out0, the amount paid out, the lane fee and the relayer fee are exactly capAct";
    const x = named(name).input;
    const spend = x.inAmount[0] - x.outAmount1;
    assert.equal(spend, x.outAmount0 + x.wd + 300n + x.relayer_fee);
    assert.deepEqual([x.wd, x.relayer_fee, spend], [30_000n, 7n, world(C).limits.capAct]);
    assert.equal(x.newTotal, spend);
  });

  test("T-OREAD: the owner rebuilds the new state leaf and the change note from the call's arguments", () => {
    const w = world(C);
    const spend = raceCases(C).spend;
    assert.deepEqual(named("agent: spend under the cap").expect, spend.publics);
    const x = spend.input;
    const at = { capId: w.cap.capId, capKey: w.owner.capKey, seq: x.stSeq + 1n, ephX: spend.rows.eph_x };
    const opened = openCapCt(C, at, [spend.rows.cap_ct0, spend.rows.cap_ct1]);
    assert.deepEqual(opened, {
      total: 90_000n,
      change: 560_000n,
      winStart: NOW - 100n,
      params: x.stParams,
      limits: w.limits,
    });
    const blind = changeBlind(C, w.agent.capKey, at.seq, at.ephX);
    assert.deepEqual([x.outPk1, x.outBlind1, x.outAmount1], [w.cap.cpk, blind, opened.change]);

    const leavesOn = (ephX) => [
      C.H([opened.change, w.cap.cpk, changeBlind(C, w.owner.capKey, at.seq, ephX)]),
      stateOf(C, w.cap.capId, w.owner.capKey, { ...opened, seq: at.seq, ephX }).leaf,
    ];
    assert.equal(spend.publics[3], C.H([DOM.JSO, ...spend.outs]));
    assert.deepEqual(leavesOn(at.ephX), [spend.outs[1], spend.outs[3]]);
    const other = leavesOn(raceCases(C).reproved.rows.eph_x);
    assert.ok(!spend.outs.includes(other[0]) && !spend.outs.includes(other[1]));

    const { second } = chainCases(C);
    const name = "R2 agent: the next step spends the change and the state the first wrote";
    assert.deepEqual(named(name).expect, second.publics);
    assert.deepEqual(second.leaves, leavesOn(at.ephX));
    assert.equal(second.input.stInEphX, spend.rows.eph_x);
    assert.notEqual(second.rows.eph_x, spend.rows.eph_x);
  });

  // Review round 2, MEDIUM-1 inverted: round 2's retry-A and retry-B witnesses, and transfer.ts's plain re-proof.
  test("R2: a re-proved capped spend shares no leaf with its first proof, as a re-proved plain spend", () => {
    const w = world(C);
    const r = retryCases(C);
    const names = {
      agentA: "R2 agent: a spend proved on eph 1234567",
      agentB: "R2 agent: the same spend on the same state proved again on eph 7654321",
      plainA: "R2 plain: a spend proved on eph 99",
      plainB: "R2 plain: the same spend proved again on eph 98",
    };
    for (const [k, name] of Object.entries(names)) {
      assert.deepEqual(named(name).expect, r[k].publics, name);
      assert.equal(r[k].publics[3], C.H([DOM.JSO, ...r[k].outs]), `${name}: hOut folds the four leaves`);
    }
    const repeats = (a, b) => ({
      nullifiers: [a.publics[1] === b.publics[1], a.publics[2] === b.publics[2]],
      leaves: a.outs.map((leaf, i) => leaf === b.outs[i]),
    });
    const capped = repeats(r.agentA, r.agentB);
    assert.deepEqual(capped, { nullifiers: [true, true], leaves: [false, false, false, false] });
    assert.deepEqual(capped, repeats(r.plainA, r.plainB));
    assert.deepEqual(
      [r.agentA.spend, r.agentA.change, r.agentA.next.total, r.agentA.next.winStart],
      [r.agentB.spend, r.agentB.change, r.agentB.next.total, r.agentB.next.winStart],
    );
    assert.equal(new Set(Object.values(r).flatMap((c) => c.outs)).size, 16);

    const round2Change = C.H([560_000n, w.cap.cpk, C.H([T.CAPCB, w.agent.capKey, 4n])]);
    const round2Blind = C.H([T.CAPBL, w.cap.capId, w.agent.capKey, 4n]);
    const p = packParams(w.limits);
    const round2State = C.H([T.CAPST, w.cap.capId, p, NOW - 100n, 90_000n, 4n, round2Blind]);
    for (const c of [r.agentA, r.agentB]) {
      assert.equal(c.change, 560_000n);
      assert.ok(!c.outs.includes(round2Change) && !c.outs.includes(round2State));
    }
  });

  // The pool refuses a call when either nullifier is spent (move/v4/pool/sources/pool.move:840, E_SPENT).
  test("R2: two states of one seq written on different ephX share one nullifier, and one is consumed", () => {
    const w = world(C);
    const s = sameSeqCases(C);
    const names = {
      setA: "R2 owner: the cap set on eph 4, a seq-0 state",
      setB: "R2 owner: the cap set again on eph 9, a second seq-0 state",
      onA: "R2 agent: consumes the seq-0 state written on eph 4",
      onB: "R2 agent: consumes the seq-0 state written on eph 9",
    };
    for (const [k, name] of Object.entries(names)) assert.deepEqual(named(name).expect, s[k].publics, name);
    for (const c of [s.setA, s.setB]) assert.equal(c.publics[3], C.H([DOM.JSO, ...c.outs]));
    assert.notEqual(s.setA.outs[3], s.setB.outs[3]);
    assert.deepEqual([s.onA.leaves[1], s.onB.leaves[1]], [s.setA.outs[3], s.setB.outs[3]]);
    assert.deepEqual([s.onA.input.stInEphX, s.onB.input.stInEphX], [s.setA.rows.eph_x, s.setB.rows.eph_x]);
    assert.notEqual(s.onA.input.stInEphX, s.onB.input.stInEphX);
    assert.notEqual(s.onA.publics[1], s.onB.publics[1], "two capped notes");
    assert.equal(s.onA.publics[2], s.onB.publics[2]);
    assert.equal(s.onA.publics[2], C.H([T.CAPNUL, w.cap.capId, w.agent.capKey, 0n]));

    const spent = new Set();
    const lands = (c) => {
      const [n0, n1] = c.publics.slice(1, 3);
      if (spent.has(n0) || spent.has(n1)) return false;
      spent.add(n0).add(n1);
      return true;
    };
    assert.deepEqual([lands(s.onA), lands(s.onB)], [true, false]);
    assert.equal(
      named("refused: R2 agent names another proof's ephX as the writer of its state").input.n1,
      s.onA.publics[2],
    );
  });

  // Review round 1, MEDIUM-1 inverted. The publics tie each case to the witness the circuit accepted above: hCtx
  // commits to eph_x, cap_ct0 and cap_ct1.
  test("MEDIUM-1: proofs on one state share no pad, and the owner opens each on its own eph_x", () => {
    const w = world(C);
    const race = raceCases(C);
    const names = {
      spend: "agent: spend under the cap",
      otherSpend: "MEDIUM-1 agent: the same state, another spend, another eph",
      reproved: "MEDIUM-1 agent: the same spend re-proved on another eph",
      raise: "MEDIUM-1 owner: a raise on the state the agent spends, another eph",
    };
    for (const [k, name] of Object.entries(names))
      assert.deepEqual(named(name).expect, race[k].publics, name);
    const mod = (v) => ((v % R) + R) % R;
    const plain = (c) => [
      c.next.total + (c.change << 64n) + (c.next.winStart << 128n),
      packParams(c.next.limits),
    ];
    const pads = (c) => c.ct.map((row, i) => mod(row - plain(c)[i]));
    const { spend, otherSpend, reproved, raise } = race;
    for (const other of [otherSpend, reproved, raise]) {
      assert.equal(other.publics[2], spend.publics[2], "the same state nullifier");
      assert.notEqual(other.rows.eph_x, spend.rows.eph_x);
      for (const i of [0, 1]) {
        assert.notEqual(other.ct[i], spend.ct[i], `row ${i}`);
        assert.notEqual(pads(other)[i], pads(spend)[i], `pad ${i}`);
      }
    }
    assert.deepEqual(plain(reproved), plain(spend));
    assert.equal(plain(otherSpend)[1], plain(spend)[1]);
    const spendGap = spend.spend - otherSpend.spend;
    assert.equal(spendGap, 27_655n);
    assert.equal(mod(plain(spend)[0] - plain(otherSpend)[0]), mod(spendGap * (1n - (1n << 64n))));
    assert.notEqual(mod(spend.ct[0] - otherSpend.ct[0]), mod(spendGap * (1n - (1n << 64n))));
    assert.equal(mod(plain(raise)[1] - plain(spend)[1]), 150_000n << 64n);
    assert.notEqual(mod(raise.ct[1] - spend.ct[1]), 150_000n << 64n);

    const read = (c, ephX) =>
      openCapCt(C, { ...c.ctAt, capId: w.cap.capId, capKey: w.owner.capKey, ephX }, c.ct);
    for (const c of [spend, otherSpend, reproved, raise]) {
      const opened = read(c, c.rows.eph_x);
      assert.deepEqual(
        [opened.total, opened.change, opened.winStart, opened.limits],
        [c.next.total, c.change, c.next.winStart, c.next.limits],
      );
    }
    assert.notEqual(read(otherSpend, spend.rows.eph_x).params, packParams(w.limits));
  });

  // The pool refuses a call when either nullifier is spent (move/v4/pool/sources/pool.move:840, E_SPENT).
  test("B3: a zero-spend agent step is refused, so it cannot take what the owner's raise, pause, revoke and sweep take", () => {
    const b3 = b3Cases(C);
    const accepted = {
      one: "B3 agent: spend 1",
      pause: "B3 owner: pause, capWin 0, on the raced state",
      setZeroCap: "B3 owner: set capAct 0",
      raise: "B3 owner: raise on the raced state",
      revoke: "B3 owner: revoke on the raced state",
      sweep: "B3 owner: sweep the raced capped note",
    };
    for (const [k, name] of Object.entries(accepted))
      assert.deepEqual(named(name).expect, b3[k].publics, name);
    const refused = {
      zero: "B3 refused: agent zero spend",
      zeroNote: "B3 refused: agent zero spend on a zero capped note",
      paused: "B3 refused: paused agent (capWin 0) zero spend",
      zeroCap: "B3 refused: zero-cap agent (capAct 0) zero spend",
    };
    for (const [k, name] of Object.entries(refused)) {
      assert.deepEqual(named(name).input, b3[k].input, name);
      assert.deepEqual([b3[k].spend, b3[k].step.ok], [0n, false], name);
    }
    assert.deepEqual([b3.one.spend, b3.one.step.ok], [1n, true]);
    assert.deepEqual([b3.paused.input.capWin, b3.zeroCap.input.capAct], [0n, 0n]);
    assert.deepEqual([b3.paused.input.stSeq, b3.zeroCap.input.stSeq], [5n, 0n]);

    for (const k of ["raise", "pause", "revoke"]) assert.equal(b3.zero.publics[2], b3[k].publics[2], k);
    assert.equal(b3.zero.publics[1], b3.sweep.publics[1]);
    assert.equal(b3.zero.publics[2], b3.one.publics[2]);
  });

  test("LOW-1: a second cap on the same capKey has its own state nullifier and nullifier key", () => {
    const w = world(C);
    const twin = twinCase(C);
    assert.deepEqual(
      named("LOW-1 owner: a second cap on the same capKey revokes its own seq-0 state").expect,
      twin.publics,
    );
    assert.equal(twin.input.capKey, w.owner.capKey);
    assert.notEqual(twin.cap.capId, w.cap.capId);
    assert.equal(twin.publics[2], C.H([T.CAPNUL, twin.cap.capId, w.owner.capKey, 0n]));
    assert.notEqual(twin.publics[2], C.H([T.CAPNUL, w.cap.capId, w.owner.capKey, 0n]));
    assert.notEqual(twin.cap.nk, w.cap.nk);
    assert.equal(
      named("refused: LOW-1 a second cap on the same capKey publishes the first cap's seq-0 state nullifier")
        .input.n1,
      C.H([T.CAPNUL, w.cap.capId, w.owner.capKey, 0n]),
    );
  });

  test("the committed h_ctx_js2 vectors are the generator's and the circuit's", () => {
    const file = join(V4, "joinsplit/h-ctx-js2.kat.json");
    const doc = kat(C);
    assert.deepEqual(JSON.parse(readFileSync(file, "utf8")), doc);
    assert.deepEqual(doc.rows, CTX_ROWS);
    for (const [name, check] of Object.entries(KAT_CHECKS))
      assert.equal(doc.cases[name].h_ctx, String(named(check).expect[4]), name);
  });

  // A changed circuit gets a new key: the record names one r1cs and one set of sources.
  test("the TEST-ONLY key record is for this r1cs, these sources and the committed verifying key", () => {
    const doc = JSON.parse(readFileSync(join(V4, "joinsplit/js4c.testonly.json"), "utf8"));
    const vkeyBytes = readFileSync(join(V4, "joinsplit/js4c.testonly.vkey.json"));
    const vkey = JSON.parse(vkeyBytes);
    assert.deepEqual([doc.label, doc.ceremony, doc.network, doc.kind], [LABEL, false, "testnet", KIND_JS4C]);
    assert.deepEqual(doc.sources, sourcesOf());
    assert.equal(doc.r1cs.sha256, sha256(readFileSync(built.r1cs)));
    assert.equal(doc.wasm.sha256, sha256(readFileSync(built.wasm)));
    assert.equal(doc.constraints.total, built.counts.total);
    assert.equal(doc.vkey.sha256, sha256(vkeyBytes));
    assert.deepEqual(
      { file: KEY_FILES.vkey, bytes: vkeyBytes.length, sha256: doc.vkey.sha256, ...vkOf(vkey) },
      doc.vkey,
    );
    assert.deepEqual([vkey.nPublic, vkey.IC.length, vkey.protocol, vkey.curve], [5, 6, "groth16", "bn128"]);
    assert.ok(!doc.keyDir.startsWith(join(CIRCUITS, "..")), "the key directory is outside the repo");
  });

  test("the mutant list applies to the sources, names real checks and holds the review's six", () => {
    const names = checks.map((c) => c.name);
    assert.equal(new Set(names).size, names.length, "check names");
    const ids = JS4C_MUTANTS.map((m) => m.id);
    assert.equal(new Set(ids).size, ids.length, "mutant ids");
    for (const id of REVIEW_MUTANTS) assert.ok(ids.includes(id), id);
    for (const m of JS4C_MUTANTS) {
      const source = readFileSync(join(CIRCUITS, m.file), "utf8");
      assert.notEqual(applyEdits(source, m.edits, m.id), source, m.id);
      for (const by of m.by ?? []) assert.ok(names.includes(by), `${m.id}: no check "${by}"`);
    }
    assert.equal(JS4C_MUTANTS.filter((m) => m.id.startsWith("js4-")).length, 48);
  });
});
