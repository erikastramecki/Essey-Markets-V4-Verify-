import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, readdirSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { after, before, test } from "node:test";
import { fileURLToPath } from "node:url";
import {
  BLOB_LENS,
  KEEPER_TEST_SK,
  LENDER_ENC_SK,
  PAIR_ACTIONS,
  ZERO_PRICES,
  ZP_ACTIONS,
  buildAll,
  outerFixture,
  seizureOf,
} from "../loan_action/gen-inputs.mjs";
import { moveKat } from "../loan_action/gen-move-kat.mjs";
import {
  ACTIONS,
  PUBLICS,
  TAG_TEXT,
  innerBytes,
  innerDigest,
  keeperLeaf,
  keeperOpen,
  lenderOpen,
  loadKit,
  lockV4,
  merkleRoot,
  publicsOf,
  stateTreeRoot,
  stateTreeZeros,
  tagToField,
  v4LockField,
} from "../loan_action/ref.mjs";
import { V3_REFUSAL_LINES, v3Negatives } from "../loan_action/gen-v3-negs.mjs";
import { reclaimModel } from "../../v3/reclaim/reclaim-ref.mjs";
import { js4Out0, lock5, lockField as v3LockField } from "../../v3/ref/lock5.mjs";
import { saleModel } from "../../v3/sale_settle/ref.mjs";
import { oldFormatLocks } from "../server/old-v4-locks.mjs";
import { census, failuresOf } from "./opener-census.mjs";

const V4 = join(dirname(fileURLToPath(import.meta.url)), "..");
const REPO = join(V4, "../..");
let dir;
const read = (...p) => readFileSync(join(...p), "utf8");
const input = (name) => JSON.parse(read(dir, `${name}.json`));
const negative = (name) => JSON.parse(read(dir, "neg", `${name}.json`));
const LIVE_AFTER = ["settle", "heartbeat", "topup", "refi_open", "refi_settle", "refi_cancel"];

before(() => {
  dir = mkdtempSync(join(tmpdir(), "v4-la-inputs-"));
  const run = spawnSync(process.execPath, [join(V4, "loan_action/gen-inputs.mjs"), dir], {
    encoding: "utf8",
  });
  assert.equal(run.status, 0, run.stderr);
});
after(() => rmSync(dir, { recursive: true, force: true }));

test("every input names exactly the circuit's inputs", () => {
  const src = read(V4, "loan_action/loan_action.circom");
  const body = src.slice(src.indexOf("template LoanAction"), src.indexOf("component main"));
  const want = [...body.matchAll(/signal input (\w+)/g)].map((m) => m[1]).sort();
  const files = [
    ...ACTIONS.map((a) => `${a}.json`),
    ...readdirSync(join(dir, "neg")).map((f) => join("neg", f)),
    ...readdirSync(join(dir, "zp")).map((f) => join("zp", f)),
    ...readdirSync(join(dir, "pair")).map((f) => join("pair", f)),
  ];
  for (const f of files) assert.deepEqual(Object.keys(JSON.parse(read(dir, f))).sort(), want, f);
});

for (const action of ACTIONS) {
  test(`${action}: the old leaf's path gives the public state root`, async () => {
    const { publics, stRootFromPath } = await publicsOf(input(action));
    if (stRootFromPath !== null) assert.equal(stRootFromPath, publics.stRoot);
  });
}

test("the keeper rebuilds the new leaf of every action that leaves a loan ACTIVE or REFI_BIDDING", async () => {
  const rebuilt = [];
  for (const action of ACTIONS) {
    const x = input(action);
    const { publics, call } = await publicsOf(x);
    const leaf = await keeperLeaf(await keeperOpen(call.c1, KEEPER_TEST_SK), BigInt(x.venue));
    if (leaf === publics.stLeaf) rebuilt.push(action);
    const other = await keeperLeaf(await keeperOpen(call.c1, KEEPER_TEST_SK + 1n), BigInt(x.venue));
    assert.notEqual(other, publics.stLeaf, action);
  }
  assert.deepEqual(rebuilt, LIVE_AFTER);
});

const CFG_KEYS = ["feeCommitL", "cfgVerL", "feeCommitC", "cfgVerC", "liq_bps", "bonus_bps", "keeper_liq_bps"];
CFG_KEYS.push("keeper_default_bps", "c_dec", "l_dec", "hb_gap_s");
const blindTag = tagToField("ess3/blind");

/** The 32-word opening of the input's old leaf, as keeperLeaf reads it: what the current lender already holds. */
function heldOpening(x) {
  const n = (k) => BigInt(x[k]);
  return [
    ...["loanKey", "borrowerPk", "stKey", "st", "round", "nonce", "ltv_bps", "reqCommit", "close_s"].map(n),
    ...["settle_by_s", "floor_price", "floor_expo", "hb_expiry_s", "hb_at_s", "locked"].map(n),
    ...CFG_KEYS.map(n),
    ...["collAmt", "collBlind", "owed", "maturity_s", "lenderPk", "hRest"].map(n),
  ];
}
const at = (open, edits) => open.map((v, i) => (i in edits ? edits[i] : v));

/** A settle's new lender: ct1..ct8, its own offer, the public settle second and the market snapshot. */
function settledOpening(H, x, act, fromNew) {
  const big = (k) => BigInt(x[k]);
  const [collAmt, collBlind, stKey, loanKey, borrowerPk, nonce, ltv, req] = fromNew;
  const termS = big("term_ms") / 1000n;
  const p = big("principal");
  const owed = p + (p * big("max_rate_bps") * termS + 315_360_000_000n - 1n) / 315_360_000_000n;
  const lf = H([tagToField("ess4/round"), loanKey, big("round")]);
  const salt = H([tagToField("ess4/tsalt"), BigInt(act), lf, big("ns")]);
  const hRest = H([tagToField("ess3/trest"), p, big("max_rate_bps"), H([big("encX"), big("encY")]), salt]);
  const head = [loanKey, borrowerPk, stKey, 2n, big("round"), nonce, ltv, req];
  const cover = [0n, 0n, 0n, 0n, big("now_s") + 600n, 0n, 1n];
  const terms = [owed, big("now_s") + termS, big("lenderPkNew"), hRest];
  return [...head, ...cover, ...CFG_KEYS.map(big), collAmt, collBlind, ...terms];
}

/** Every opening the current lender can form for the new leaf; the public stLeaf picks the one that holds. */
async function lenderCandidates(action, x, delivery) {
  const { H } = await loadKit();
  const act = ACTIONS.indexOf(action);
  const { fromNew, fromStored } = await lenderOpen(delivery, act, LENDER_ENC_SK);
  const held = heldOpening(x);
  const big = (k) => BigInt(x[k]);
  const relocked = H([blindTag, big("collBlind"), 0n, big("nonce")]);
  const next = { 5: big("nonce") + 1n };
  if (action === "settle" || action === "refi_settle") return [settledOpening(H, x, act, fromNew)];
  if (action === "topup") return [at(held, { ...next, 26: fromStored, 27: relocked })];
  if (action === "refi_cancel") return [at(held, { ...next, 3: 2n, 8: 0n, 9: 0n })];
  if (action === "refi_open") {
    return [1n, 6n, 24n, 72n].map((k) => {
      const close = big("gridStart_s") + 300n * k;
      return at(held, { ...next, 3: 8n, 4: big("round") + 1n, 7: fromStored, 8: close, 9: close + 86_400n });
    });
  }
  if (action !== "heartbeat") return [];
  const [lo, hi] = [(big("now_s") + big("hb_gap_s") + 299n) / 300n, (big("now_s") + 86_400n) / 300n];
  const out = [];
  const hb = { ...next, 11: big("expo"), 13: big("now_s"), 27: relocked };
  for (const floor of x.floorPub)
    for (let q = lo; q <= hi; q++) out.push(at(held, { ...hb, 10: BigInt(floor), 12: 300n * q }));
  return out;
}

test("item 11: the current lender rebuilds every leaf that leaves a loan ACTIVE or REFI_BIDDING", async () => {
  const rebuilt = [];
  for (const action of ACTIONS) {
    const x = input(action);
    const { publics, call } = await publicsOf(x);
    for (const open of await lenderCandidates(action, x, call.delivery))
      if ((await keeperLeaf(open, BigInt(x.venue))) === publics.stLeaf) {
        rebuilt.push(action);
        break;
      }
  }
  assert.deepEqual(rebuilt, LIVE_AFTER);
});

test("item 11: FAULT spends the settled leaf with its spend nullifier and pays the lock less the keeper fee", async () => {
  const { H } = await loadKit();
  const x = input("fault");
  const { publics, oldLeaf, call } = await publicsOf(x);
  assert.equal(oldLeaf, (await publicsOf(input("settle"))).publics.stLeaf);
  assert.equal(publics.stNull, H([tagToField("ess4/stnull"), BigInt(x.stKey), oldLeaf]));
  const [collAmt, collBlind, nonce] = [BigInt(x.collAmt), BigInt(x.collBlind), BigInt(x.nonce)];
  const fee = (collAmt * BigInt(x.keeper_liq_bps)) / 10_000n;
  const blind = (i) => H([blindTag, collBlind, i, nonce]);
  assert.equal(call.leavesC[0], H([collAmt - fee, BigInt(x.lenderPk), blind(0n)]));
  assert.equal(call.leavesC[2], H([0n, BigInt(x.borrowerPk), blind(1n)]));
  assert.equal(call.leavesC[3], H([fee, BigInt(x.outPk[7]), BigInt(x.outBlind[7])]));
});

test("item 12: KEEPER_READ shows the old leaf and a nullifier no spend of it publishes", async () => {
  const { H } = await loadKit();
  const x = input("keeper_read");
  const { publics, oldLeaf } = await publicsOf(x);
  assert.equal(publics.stLeaf, oldLeaf);
  assert.notEqual(publics.stNull, H([tagToField("ess4/stnull"), BigInt(x.stKey), oldLeaf]));
  assert.equal(publics.stNull, H([tagToField("ess4/krnull"), BigInt(x.stKey), oldLeaf]));
});

test("P2.1: FAULT publishes a fresh pad leaf; KEEPER_READ is the one action that shows its old leaf", async () => {
  const { publics, oldLeaf } = await publicsOf(input("fault"));
  assert.notEqual(publics.stLeaf, oldLeaf);
  const src = read(V4, "loan_action/loan_action.circom");
  assert.match(src, /\n {4}var showOld = sKREAD;\n/);
  assert.match(
    src,
    /\n {4}newLeaf\.tag <== \(noLoan \+ sFAULT\) \* \(DOM_STPAD\(\) - DOM_ST\(\)\) \+ DOM_ST\(\);\n/,
  );
  assert.doesNotMatch(src, /DOM_V4FAULT/);
});

const baseOf = (all, from) => (from.startsWith("pair/") ? all.pair[from.slice(5)] : all.cases[from]).input;

test("P2.1, P2.2: each input mutant is refused, or moves exactly the publics it names off Move's", async () => {
  const all = await buildAll();
  for (const [name, m] of Object.entries(all.mutants)) {
    const base = await publicsOf(baseOf(all, m.from));
    if (m.want.refused) {
      const got = await publicsOf(m.input).catch((e) => ({ refused: e.message }));
      assert.ok(got.refused || got.stRootFromPath !== got.publics.stRoot, name);
      continue;
    }
    const got = await publicsOf(m.input);
    const moved = PUBLICS.filter((k) => got.publics[k] !== base.publics[k]);
    assert.deepEqual(moved, m.want.moved, name);
    if (m.want.showsOld) assert.equal(got.publics.stLeaf, base.oldLeaf, name);
  }
});

test("P2.2: a pair proof (dir 0) of a case differs from its one-market proof in the pool slots and hCtx alone", async () => {
  const all = await buildAll();
  for (const action of PAIR_ACTIONS) {
    const [one, pair] = [all.cases[action].input, all.pair[action].input];
    const [a, b] = [await publicsOf(one), await publicsOf(pair)];
    assert.deepEqual(
      PUBLICS.filter((k) => a.publics[k] !== b.publics[k]),
      ["hA", "hB", "hCtx"],
      action,
    );
    assert.equal(a.call.hDir, b.call.hDir, action);
  }
});

test("hCtx follows the keeper point, which Move pins, and hDel does not", async () => {
  const { base8 } = await loadKit();
  const x = input("settle");
  const moved = { ...x, kX: base8[0].toString(), kY: base8[1].toString() };
  const [a, b] = [await publicsOf(x), await publicsOf(moved)];
  assert.notEqual(a.publics.hCtx, b.publics.hCtx);
  assert.equal(a.publics.hDel, b.publics.hDel);
});

test("(W) c1 and §3.4 (2): every action, dummies included, makes a 1,088-byte c1 and its h1, none shown", async () => {
  assert.equal(ACTIONS.length, 17);
  for (const action of ACTIONS) {
    const x = input(action);
    const { publics, call } = await publicsOf(x);
    assert.equal(call.c1.length, 34, action);
    assert.equal(call.h1, await innerDigest(call.c1), action);
    const shown = new Set([...Object.values(publics), ...call.delivery, call.h1].map(String));
    assert.deepEqual(
      call.c1.filter((v) => shown.has(String(v))),
      [],
      action,
    );
    assert.equal(innerBytes(call.c1).length, 1088, action);
    assert.equal(outerFixture(publics.stLeaf).length, BLOB_LENS[2], action);
  }
  const x = input("settle");
  const { publics, call } = await publicsOf(x);
  const moved = { ...x, e3: String(BigInt(x.e3) + 1n) };
  const b = await publicsOf(moved);
  assert.notEqual(b.call.h1, call.h1);
  const diff = Object.keys(publics).filter((k) => publics[k] !== b.publics[k]);
  assert.deepEqual(diff, ["hCtx"]);
});

test("seed S3 (act dropped from mask m1) moves hDel of settle and refi_settle and nothing else", async () => {
  const moved = [];
  for (const action of ACTIONS) {
    const real = (await publicsOf(input(action))).publics;
    const seeded = (await publicsOf(input(action), { mutant: "S3" })).publics;
    const diff = Object.keys(real).filter((k) => real[k] !== seeded[k]);
    if (diff.length) moved.push(`${action}:${diff.join(",")}`);
  }
  assert.deepEqual(moved, ["settle:hDel", "refi_settle:hDel"]);
});

const SKIP_DIRS = new Set(["node_modules", "build", "dist", ".git"]);
function* sourceFiles(dir) {
  for (const e of readdirSync(dir, { withFileTypes: true })) {
    if (SKIP_DIRS.has(e.name)) continue;
    const p = join(dir, e.name);
    if (e.isDirectory()) yield* sourceFiles(p);
    else if (/\.(circom|move|ts|mts|mjs)$/.test(e.name)) yield p;
  }
}
const TAG_DEFS = [
  [
    /\/\/ (?<text>ess\d\/[a-z0-9]+)\b[^\n]*\nfunction (?<name>\w+)\(\) \{\n {4}return (?<value>\d+);/g,
    "circom",
  ],
  [/const (?<name>\w+): u256 = (?<value>\d+);\s*\/\/ (?<text>ess\d\/[a-z0-9]+)/g, "move"],
  [/(?<name>\w+): (?:tag\()?"(?<text>ess\d\/[a-z0-9]+)"/g, "ts"],
];
// A Poseidon test vector of ess3/lock, not a second use of the tag.
const TAG_SAMPLES = new Set(["scripts/v3/spikes/gen-poseidon-vectors.mjs tagCheck"]);

const PICUS_COPIES = "circuits/v4/picus/";

/** Every `ess*\/` tag text in circom, Move and TS, and every constant or name defined against one.
 *  Picus analysis cuts repeat the canonical DOM_* functions. A byte-identical copy is not a second
 *  definition. A copy that differs fails the scan. */
function tagInventory() {
  const files = ["circuits", "move", "packages", "services", "scripts"].flatMap((d) => [
    ...sourceFiles(join(REPO, d)),
  ]);
  const canonical = new Map();
  for (const f of files) {
    const file = f.slice(REPO.length + 1);
    if (file.startsWith(PICUS_COPIES)) continue;
    const src = readFileSync(f, "utf8");
    for (const m of src.matchAll(new RegExp(TAG_DEFS[0][0].source, "g"))) {
      const prev = canonical.get(m.groups.name);
      if (prev && prev.block !== m[0])
        throw new Error(`${m.groups.name} differs between ${prev.file} and ${file}`);
      if (!prev) canonical.set(m.groups.name, { block: m[0], file });
    }
  }
  const defs = [];
  const texts = new Map();
  for (const f of files) {
    const src = readFileSync(f, "utf8");
    const file = f.slice(REPO.length + 1);
    for (const [, text] of src.matchAll(/(ess\d\/[a-z0-9-]+)/g))
      texts.set(text, [...new Set([...(texts.get(text) ?? []), file])]);
    for (const [re, layer] of TAG_DEFS) {
      if (layer === "circom" && file.startsWith(PICUS_COPIES)) {
        for (const m of src.matchAll(re)) {
          const canon = canonical.get(m.groups.name);
          assert.ok(canon, `${file} ${m.groups.name} has no canonical definition`);
          assert.equal(m[0], canon.block, `${file} ${m.groups.name} differs from ${canon.file}`);
        }
        continue;
      }
      for (const m of src.matchAll(re)) defs.push({ file, layer, ...m.groups });
    }
  }
  return { defs: defs.filter((d) => !TAG_SAMPLES.has(`${d.file} ${d.name}`)), texts };
}

test("every ess*/ tag in circom, Move and TS is its ASCII text and names one tag; the lock tags are V4's alone", () => {
  const { defs, texts } = tagInventory();
  for (const d of defs.filter((x) => x.value))
    assert.equal(BigInt(d.value), tagToField(d.text), `${d.file} ${d.text}`);
  const names = new Map();
  const norm = (n) =>
    n
      .toUpperCase()
      .replace(/^DOM_?/, "")
      .replace(/_/g, "");
  for (const d of defs) names.set(d.text, new Set([...(names.get(d.text) ?? []), norm(d.name)]));
  assert.deepEqual(
    [...names].filter(([, n]) => n.size > 1).map(([t, n]) => `${t}: ${[...n]}`),
    [],
    "one tag text under two names",
  );
  const circom = defs.filter((d) => d.layer === "circom");
  assert.equal(new Set(circom.map((d) => d.text)).size, circom.length, "two circuit tags share a text");
  for (const text of ["ess4/lock", "ess4/lnull"]) {
    const outsideTests = texts.get(text).filter((f) => !/(^|\/)tests?\//.test(f));
    assert.deepEqual(
      outsideTests,
      [
        "circuits/v4/lib/domains_v4.circom",
        "circuits/v4/loan_action/ref.mjs",
        "packages/sdk-v4/src/witness/model.ts",
      ],
      text,
    );
    const value = String(tagToField(text));
    const users = [...sourceFiles(join(REPO, "circuits"))].filter((f) =>
      readFileSync(f, "utf8").includes(value),
    );
    assert.deepEqual(users, [join(REPO, "circuits/v4/lib/domains_v4.circom")], text);
  }
  const known = new Set(circom.map((d) => d.text));
  const missing = Object.values(TAG_TEXT).filter((t) => !known.has(t) && t !== "ess4/venue");
  assert.deepEqual(missing, []);
  assert.equal(defs.filter((d) => d.file === "move/v4/loan/sources/domains.move").length, 14);
});

test("N11, N13, N14 open a leaf that is in the state tree and break only the rule they name", async () => {
  for (const n of ["N11", "N13", "N14"]) {
    const { stRootFromPath, publics } = await publicsOf(negative(n));
    assert.equal(stRootFromPath, publics.stRoot, n);
  }
  const n11 = negative("N11");
  assert.deepEqual([n11.act, n11.st], [String(ACTIONS.indexOf("release")), "2"]);
  const n13 = negative("N13");
  const owedTimes = BigInt(n13.owed) * 10_000n;
  assert.ok(owedTimes <= BigInt(n13.q_spot) * BigInt(n13.liq_bps), "spot line not crossed");
  assert.ok(owedTimes > BigInt(n13.q_ema) * BigInt(n13.liq_bps), "ema line crossed");
  const n14 = negative("N14");
  assert.equal(BigInt(n14.now_s) - BigInt(n14.maturity_s), 299n);
});

test("B1: HEARTBEAT, TOPUP and a late REFI_CANCEL signed by anyone but the borrower are refused", async () => {
  const notBorrower = { authSk: "2" };
  for (const a of ["heartbeat", "topup"])
    await assert.rejects(publicsOf({ ...input(a), ...notBorrower }), /needs the borrower's key/, a);
  const n25 = negative("N25");
  assert.ok(BigInt(n25.settle_by_s) < BigInt(n25.now_s), "N25 is past its settle window");
  await assert.rejects(publicsOf(n25), /needs the borrower's key/);
  const signed = await publicsOf({ ...n25, authSk: input("refi_cancel").authSk });
  assert.equal(signed.stRootFromPath, signed.publics.stRoot, "N25 breaks only the borrower-key rule");
});

test("B1: the circuit's borrower-key constraint names exactly the actions the model refuses without it", async () => {
  const src = read(V4, "loan_action/loan_action.circom");
  const selector = Object.fromEntries(
    [...src.matchAll(/var (s\w+) = s\[(\d+)\];/g)].map((m) => [m[1], ACTIONS[m[2]]]),
  );
  const line = src.match(/\(([^()]*)\) \* \(1 - authOk\.out\) === 0;/);
  const inCircuit = line[1]
    .split(" + ")
    .map((v) => selector[v])
    .sort();
  const refused = [];
  for (const a of ACTIONS)
    await publicsOf({ ...input(a), authSk: "2" }).catch(
      (e) => /borrower's key/.test(e.message) && refused.push(a),
    );
  assert.deepEqual(inCircuit, refused.sort());
  assert.deepEqual(refused, ["heartbeat", "refi_cancel", "refi_open", "refi_settle", "settle", "topup"]);
});

const NEEDS_PRICE = [
  "default",
  "heartbeat",
  "keeper_read",
  "liquidate",
  "open",
  "refi_cancel",
  "refi_open",
  "refi_settle",
  "settle",
];

test("M1: at the zero price every action that reads one is refused, the lane's actions are not", async () => {
  const refused = [];
  for (const a of ACTIONS)
    await publicsOf({ ...input(a), ...ZERO_PRICES }).catch(
      (e) => /needs a price/.test(e.message) && refused.push(a),
    );
  assert.deepEqual(refused.sort(), NEEDS_PRICE);
  assert.deepEqual(
    ACTIONS.filter((a) => !NEEDS_PRICE.includes(a)),
    [...ZP_ACTIONS, "fault"].sort((a, b) => ACTIONS.indexOf(a) - ACTIONS.indexOf(b)),
  );
});

test("M1: a zero-price witness moves hCtx alone, so the lane writes what the priced call writes", async () => {
  const zp = readdirSync(join(dir, "zp")).map((f) => f.replace(/\.json$/, ""));
  assert.deepEqual(zp.sort(), [...ZP_ACTIONS].sort());
  for (const a of ZP_ACTIONS) {
    const z = JSON.parse(read(dir, "zp", `${a}.json`));
    assert.deepEqual(
      [z.pDown, z.pUpSpot, z.pUpEma, z.floorPub, z.expo],
      ["0", "0", "0", ["0", "0", "0"], "0"],
      a,
    );
    const priced = await publicsOf(input(a));
    const zero = await publicsOf(z);
    for (const k of ["stNull", "stLeaf", "hL", "hC", "hDel", "stRoot"])
      assert.equal(zero.publics[k], priced.publics[k], `${a} ${k}`);
    assert.notEqual(zero.publics.hCtx, priced.publics.hCtx, a);
  }
});

test("M1: the circuit's zero-price constraint names exactly the model's actions, and batch.sh checks each at its line", () => {
  const src = read(V4, "loan_action/loan_action.circom");
  const selector = Object.fromEntries(
    [...src.matchAll(/var (s\w+) = s\[(\d+)\];/g)].map((m) => [m[1], ACTIONS[m[2]]]),
  );
  const inCircuit = src
    .match(/var needsPrice = ([^;]*);/)[1]
    .split(" + ")
    .map((v) => selector[v]);
  assert.deepEqual(inCircuit.sort(), NEEDS_PRICE);
  const line = src.split("\n").indexOf("    needsPrice * noPrice.out === 0;") + 1;
  const batch = read(V4, "server/batch.sh");
  const zeroNegs = [...batch.matchAll(/neg (\w+) "\$ZERO_PX" N\d+ (\d+)/g)];
  assert.deepEqual(zeroNegs.map((m) => m[1]).sort(), NEEDS_PRICE);
  for (const m of zeroNegs) assert.equal(Number(m[2]), line, m[0]);
  assert.equal(batch.match(/ZP_ACTS="([^"]*)"/)[1], ZP_ACTIONS.join(" "));
});

test("the Move tree's root after three appends is the circuit's path root of the third leaf", async () => {
  const { H } = await loadKit();
  const zeros = await stateTreeZeros();
  const leaves = ["settle", "repay", "release"].map(
    (a) => BigInt(input(a).loanKey) + BigInt(ACTIONS.indexOf(a)),
  );
  const path = [zeros[0], H([leaves[0], leaves[1]]), ...zeros.slice(2)];
  assert.equal(merkleRoot(H, leaves[2], 2n, path), await stateTreeRoot(leaves));
});

test("a seizure with l_dec > c_dec + expo scales CollFor's denominator: 1.05 loan units at 2.00 is 0.525 collateral", () => {
  const { seize, witness } = seizureOf({
    c_dec: 6n,
    l_dec: 18n,
    bonus_bps: 500n,
    expo: 8n,
    owed: 1_000_000_000_000_000_007n,
    collAmt: 1_000_000n,
    price: 200_000_000n,
    keeperBps: 100n,
  });
  assert.equal(seize, 525_000n);
  assert.deepEqual(witness, {
    q_target: 1_050_000_000_000_000_007n,
    r_target: 3_500n,
    q_seize: 525_000n,
    r_seize: 7n,
    q_kf: 5_250n,
    r_kf: 0n,
  });
});

test("move/v4/loan/tests/digest_kat_tests.move is what gen-move-kat.mjs writes", async () => {
  assert.equal(read(REPO, "move/v4/loan/tests/digest_kat_tests.move"), await moveKat());
});

test("HIGH-1: SETTLE, REFI_SETTLE and RECLAIM open their lock under the V4 field and refuse it under V3's", async () => {
  const { H } = await loadKit();
  assert.notEqual(tagToField(TAG_TEXT.V4ROUND), tagToField("ess3/round"));
  for (const action of ["settle", "refi_settle", "reclaim"]) {
    const x = input(action);
    const big = (k) => BigInt(x[k]);
    const own = action === "reclaim";
    const [key, round] = own ? [big("reclaimKey"), big("reclaimRound")] : [big("loanKey"), big("round")];
    const rootUnder = async (field, make = lockV4) => {
      const { lock } = await make({
        field,
        ownerPk: own ? H([big("authSk")]) : big("lenderPkNew"),
        ns: big("ns"),
        amount: big("lockAmt"),
        b: big("lockB"),
        unlockS: big("unlock_s"),
      });
      return merkleRoot(H, lock, big("lockIndex"), x.lockPath.map(BigInt)).toString();
    };
    assert.equal(await rootUnder(await v4LockField(key, round)), x.rootL, action);
    await publicsOf(x);
    const v3 = { ...x, rootL: await rootUnder(await v3LockField(key, round), lock5) };
    await assert.rejects(publicsOf(v3), /the lock is not in pool L/, action);
  }
});

test("HIGH-1 N37: a SETTLE shown its offer under V3's field breaks only the lock rule, at batch.sh's line", async () => {
  const n37 = negative("N37");
  await assert.rejects(publicsOf(n37), /settle: the lock is not in pool L/);
  assert.deepEqual({ ...n37, rootL: input("settle").rootL }, input("settle"));
  const line = read(V4, "loan_action/loan_action.circom")
    .split("\n")
    .indexOf("    lockRootOk.in[1] <== lockTree.root;");
  const want = read(V4, "server/batch.sh").match(/check "\$B\/inputs\/neg\/N37\.json" N37 (\d+) /);
  assert.equal(Number(want[1]), line + 1);
});

const circuitLines = () => read(V4, "loan_action/loan_action.circom").split("\n");
const lockRootLine = () => circuitLines().indexOf("    lockRootOk.in[1] <== lockTree.root;") + 1;

test("I4: N38, N39, N40 show settle, refi_settle and reclaim their lock as a V3 Lock5 leaf; each breaks only the lock rule", async () => {
  const batch = read(V4, "server/batch.sh");
  for (const [n, action] of [
    ["N38", "settle"],
    ["N39", "refi_settle"],
    ["N40", "reclaim"],
  ]) {
    const neg = negative(n);
    await assert.rejects(publicsOf(neg), new RegExp(`${action}: the lock is not in pool L`), n);
    assert.deepEqual({ ...neg, rootL: input(action).rootL }, input(action), n);
    const want = batch.match(new RegExp(`check "\\$B/inputs/neg/${n}\\.json" ${n} (\\d+) `));
    assert.equal(Number(want[1]), lockRootLine(), n);
  }
});

test("change 7: reverting DOM_V4ROUND alone (R3) or DOM_V4LOCK alone (K3) still refuses X1 (N37); both reverted opens it", async () => {
  const n37 = negative("N37");
  for (const mutant of ["R3", "K3"])
    await assert.rejects(publicsOf(n37, { mutant }), /settle: the lock is not in pool L/, mutant);
  await publicsOf(n37, { mutant: "R3K3" });
  const batch = read(V4, "server/batch.sh");
  assert.match(batch, /for m in KR KL KRL; do check "\$B\/inputs\/neg\/N37\.json" "N37@\$m" 555 /);
  assert.equal(lockRootLine(), 555);
});

test("I1: loan_action includes no V3 lock template and opens one LockV4, which hashes DOM_V4LOCK and DOM_V4LNULL", () => {
  const src = read(V4, "loan_action/loan_action.circom");
  assert.doesNotMatch(src, /include "[^"]*v3\/lib\/lock\.circom"/);
  assert.doesNotMatch(src, /=\s*Lock[45]\(/);
  assert.equal(src.match(/=\s*LockV4\(\)/g).length, 1);
  const lib = read(V4, "lib/lock_v4.circom");
  const body = lib.slice(lib.indexOf("template LockV4()"), lib.indexOf("template CollLockNote()"));
  assert.match(body, /pk\.inputs\[0\] <== DOM_V4LOCK\(\);/);
  assert.match(body, /n\.inputs\[0\] <== DOM_V4LNULL\(\);/);
  assert.doesNotMatch(body, /DOM_LOCK\(\)|DOM_LNULL\(\)/);
});

test("lock_v4.circom's CollLockNote is V3's, line for line", () => {
  const bodyOf = (src) => src.slice(src.indexOf("template CollLockNote()")).split("\n}\n")[0];
  assert.equal(bodyOf(read(V4, "lib/lock_v4.circom")), bodyOf(read(V4, "../v3/lib/lock.circom")));
});

test("I2, I7: one opening as LockV4 and as V3 Lock5 differ in leaf and nullifier; the LockV4 leaf is js4's out0", async () => {
  const x = input("settle");
  const big = (k) => BigInt(x[k]);
  const opening = {
    field: await v4LockField(big("loanKey"), big("round")),
    ownerPk: big("lenderPkNew"),
    ns: big("ns"),
    amount: big("lockAmt"),
    b: big("lockB"),
    unlockS: big("unlock_s"),
  };
  const [v4, v3] = [await lockV4(opening), await lock5(opening)];
  assert.notEqual(v4.lock, v3.lock);
  assert.notEqual(v4.N, v3.N);
  assert.equal(v4.lock, await js4Out0(opening.amount, v4.lockPk, opening.b));
  assert.equal((await publicsOf(x)).call.nullsL[0], v4.N);
});

test("I3: a lock's owner reclaiming it publishes the nullifier SETTLE and REFI_SETTLE publish for it", async () => {
  for (const action of ["settle", "refi_settle"]) {
    const x = input(action);
    const keys = ["rootL", "lockAmt", "ns", "lockB", "unlock_s", "lockIndex", "lockPath"];
    const reclaim = {
      ...input("reclaim"),
      ...Object.fromEntries(keys.map((k) => [k, x[k]])),
      authSk: "6666",
      reclaimKey: x.loanKey,
      reclaimRound: x.round,
    };
    const [settled, reclaimed] = [await publicsOf(x), await publicsOf(reclaim)];
    assert.equal(reclaimed.call.nullsL[0], settled.call.nullsL[0], action);
  }
});

test("I15: every opening in every current V3 circuit and the V4 circuits takes an allowed pk form", () => {
  const rows = census(REPO);
  assert.deepEqual(failuresOf(rows), []);
  const manifest = JSON.parse(read(REPO, "circuits/v3/manifest.testnet-dev.json"));
  const current = Object.values(manifest.circuits).filter((c) => c.status === "current");
  assert.equal(rows.length, current.length + 2);
  const forms = (name) => [...new Set(rows.find((r) => r.name === name).openings.map((o) => o.of))].sort();
  assert.deepEqual(forms("loan_action"), ["CollLockNote", "ImtLeaf", "LockV4", "Note", "StateLeaf"]);
  const v3 = rows.filter((r) => r.entry.startsWith("circuits/v3/"));
  assert.deepEqual(
    v3.flatMap((r) => r.openings.filter((o) => o.of === "LockV4")),
    [],
  );
  assert.deepEqual(
    v3
      .filter((r) => r.openings.some((o) => o.of === "Lock5"))
      .map((r) => r.name)
      .sort(),
    ["loan_refi", "loan_settle", "reclaim", "sale_settle"],
  );
});

test("I5: the V3 sale_settle and reclaim models refuse a V4 lock at the root, accept the V3 control; batch.sh names the root lines", async () => {
  const negs = await v3Negatives();
  const model = { sale_settle: saleModel, reclaim: reclaimModel };
  const batch = read(V4, "server/batch.sh");
  for (const [circuit, [tpl, line]] of Object.entries(V3_REFUSAL_LINES)) {
    assert.equal(model[circuit](negs.C, negs[circuit].control).ok, true, circuit);
    assert.match(model[circuit](negs.C, negs[circuit].v4lock).error, /not under root/, circuit);
    const { root, lockIndex, lockPath, ...rest } = negs[circuit].v4lock;
    const { root: r0, lockIndex: i0, lockPath: p0, ...control } = negs[circuit].control;
    assert.deepEqual(rest, control, circuit);
    assert.notEqual(root, r0, circuit);
    const src = read(V4, `../v3/${circuit}/${circuit}.circom`).split("\n");
    assert.equal(src[line - 1], "    path.root === root;", circuit);
    assert.match(
      batch,
      new RegExp(`v3neg ${circuit}/${circuit}\\.circom ${circuit} ${tpl} ${line}\\n`),
      circuit,
    );
  }
});

test("change 6: only lock.lock and lock.N are read from the lock, and ns reaches the terms only through saltT", () => {
  const lines = circuitLines().map((l) => l.trim());
  const reads = lines
    .filter((l) => !l.startsWith("lock."))
    .flatMap((l) => [...l.matchAll(/\block\.(\w+)/g)].map((m) => m[1]));
  assert.deepEqual([...new Set(reads)].sort(), ["N", "lock"]);
  const uses = (name) =>
    lines.filter((l) => new RegExp(`\\b${name}\\b`).test(l) && l !== `signal input ${name};`);
  assert.deepEqual(uses("ns"), ["saltT.inputs[3] <== ns;", "lock.ns <== ns;", "blindH.inputs[1] <== ns;"]);
  assert.deepEqual(uses("lockB"), ["lock.b <== lockB;", "lockLoan * (lockB - blindH.out) === 0;"]);
  assert.deepEqual(uses("unlock_s"), ["lock.unlock_s <== unlock_s;", "early.in[1] <== unlock_s;"]);
  assert.equal(
    lines[lines.indexOf("component saltT = Poseidon(4);") + 1],
    "saltT.inputs[0] <== DOM_V4TSALT();",
  );
});

test("change 6: the keeper delivery and its opening carry no lock-opening value", async () => {
  const { H } = await loadKit();
  for (const action of ["settle", "refi_settle", "reclaim"]) {
    const x = input(action);
    const big = (k) => BigInt(x[k]);
    const { call } = await publicsOf(x);
    const field =
      action === "reclaim"
        ? await v4LockField(big("reclaimKey"), big("reclaimRound"))
        : await v4LockField(big("loanKey"), big("round"));
    const owner = action === "reclaim" ? H([big("authSk")]) : big("lenderPkNew");
    const lock = await lockV4({
      field,
      ownerPk: owner,
      ns: big("ns"),
      amount: big("lockAmt"),
      b: big("lockB"),
      unlockS: big("unlock_s"),
    });
    const secret = [big("ns"), H([big("ns")]), big("lockB"), lock.lockPk, lock.lock, field].map(String);
    const carried = [...call.delivery, ...call.c1, ...(await keeperOpen(call.c1, KEEPER_TEST_SK))].map(
      String,
    );
    assert.deepEqual(
      carried.filter((v) => secret.includes(v)),
      [],
      action,
    );
  }
});

test("change 6: OPEN's state nullifier is Poseidon3(DOM_STOPEN, loanKey, 0), so a loan key opens once", async () => {
  const { H } = await loadKit();
  const x = input("open");
  const { publics } = await publicsOf(x);
  assert.equal(publics.stNull, H([tagToField("ess4/stopen"), BigInt(x.loanKey), 0n]));
  const src = read(V4, "loan_action/loan_action.circom");
  assert.match(src, /signal nullKeyB <== sOPEN \* loanKey;/);
  assert.match(src, /\+ sOPEN \* DOM_STOPEN\(\)/);
  assert.match(src, /signal nullLeaf <== hasOld \* oldLeaf\.out;/);
});

test("change 6: the round only rises: OPEN writes 0, REFI_OPEN adds 1, every other action, REFI_CANCEL too, keeps it", async () => {
  const want = { open: 0n, refi_open: 1n };
  for (const action of LIVE_AFTER.concat("open")) {
    const x = input(action);
    const { call } = await publicsOf(x);
    const round = (await keeperOpen(call.c1, KEEPER_TEST_SK))[4];
    assert.equal(round, action === "open" ? 0n : BigInt(x.round) + (want[action] ?? 0n), action);
  }
  const src = read(V4, "loan_action/loan_action.circom");
  assert.match(
    src,
    /signal roundKeep <== \(1 - sOPEN\) \* round;\n {4}signal roundNew <== roundKeep \+ sREFI_OPEN;/,
  );
  assert.match(src, /newLeaf\.round <== roundNew;/);
});

test("the pre-deploy gate finds an old-format V4 lock, unspent until its V3-formula nullifier is spent", async () => {
  const x = input("settle");
  const opening = {
    loanKey: x.loanKey,
    round: x.round,
    ownerPk: x.lenderPkNew,
    ns: x.ns,
    amount: x.lockAmt,
    b: x.lockB,
    unlockS: x.unlock_s,
  };
  const field = await v4LockField(BigInt(x.loanKey), BigInt(x.round));
  const big = { field, ownerPk: BigInt(x.lenderPkNew), ns: BigInt(x.ns), amount: BigInt(x.lockAmt) };
  const v3Format = await lock5({ ...big, b: BigInt(x.lockB), unlockS: BigInt(x.unlock_s) });
  const v4Format = await lockV4({ ...big, b: BigInt(x.lockB), unlockS: BigInt(x.unlock_s) });
  const pool = (nullifiers) => ({ commitments: [5n, v3Format.lock, v4Format.lock], nullifiers });
  const open = await oldFormatLocks({ p: pool([]) }, [opening]);
  assert.deepEqual([open.old.length, open.unspent.length, open.current], [1, 1, 1]);
  const spent = await oldFormatLocks({ p: pool([v3Format.N]) }, [opening]);
  assert.deepEqual([spent.old.length, spent.unspent.length], [1, 0]);
  const none = await oldFormatLocks({ p: { commitments: [v4Format.lock], nullifiers: [] } }, [opening]);
  assert.deepEqual([none.old.length, none.current], [0, 1]);
});
