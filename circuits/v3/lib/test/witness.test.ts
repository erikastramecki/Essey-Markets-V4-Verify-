import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { spawnSync } from "node:child_process";
import { existsSync, mkdirSync, readFileSync, statSync } from "node:fs";
import { createRequire } from "node:module";
import { dirname, join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { poseidonHash } from "@mysten/sui/zklogin";

import {
  DOM_DEP,
  DOM_FEE,
  DOM_LNULL,
  DOM_LOCK,
  DOM_LOCK_COLL,
  R,
} from "../../../../packages/sdk-v3/src/v3/domains.ts";
import { feeLane, treasuryPoint } from "../../../../packages/sdk-v3/src/v3/fees.ts";

const require = createRequire(import.meta.url);
const HERE = dirname(fileURLToPath(import.meta.url));
const CIR = join(HERE, "../..");
const REPO = join(CIR, "../..");
const BUILD = join(CIR, "build/c2d2");
const snarkjs = require(join(CIR, "node_modules/snarkjs"));
const circomProbe = spawnSync("circom", ["--version"], { encoding: "utf8" });
const live = circomProbe.status === 0;
const skip = live ? false : "circom is not on PATH";

type Run = { ok: true; w: bigint[] } | { ok: false; error: string };

let seq = 0;
const wasmOf = new Map<string, { wasm: string; sym: string }>();

function sourcesOf(source: string, seen = new Set<string>()): Set<string> {
  if (seen.has(source)) return seen;
  seen.add(source);
  for (const [, inc] of readFileSync(source, "utf8").matchAll(/^\s*include\s+"([^"]+)"/gm)) {
    const hit = [join(dirname(source), inc), join(CIR, "node_modules", inc)].find((p) => existsSync(p));
    if (hit) sourcesOf(hit, seen);
  }
  return seen;
}

function isStale(wasm: string, source: string): boolean {
  if (!existsSync(wasm)) return true;
  const built = statSync(wasm).mtimeMs;
  return [...sourcesOf(source)].some((file) => statSync(file).mtimeMs >= built);
}

function compileSource(key: string, source: string): { wasm: string; sym: string } {
  const cached = wasmOf.get(key);
  if (cached) return cached;
  const base = source.slice(source.lastIndexOf("/") + 1).replace(/\.circom$/, "");
  const dir = join(BUILD, key.replace(/\.circom$/, "").replace(/[^\w.-]/g, "_"));
  mkdirSync(dir, { recursive: true });
  const wasm = join(dir, `${base}_js`, `${base}.wasm`);
  const sym = join(dir, `${base}.sym`);
  if (isStale(wasm, source)) {
    const result = spawnSync(
      "circom",
      [source, "--wasm", "--sym", "-l", join(CIR, "node_modules"), "-o", dir],
      { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 },
    );
    if (result.status !== 0) {
      throw new Error(`${source} failed to compile\n${result.stdout}\n${result.stderr}`);
    }
  }
  const out = { wasm, sym };
  wasmOf.set(key, out);
  return out;
}

function compile(file: string): { wasm: string; sym: string } {
  return compileSource(file, join(HERE, file));
}

function asBig(v: unknown): bigint {
  if (typeof v === "bigint") return v;
  if (typeof v === "number" || typeof v === "string") return BigInt(v);
  const text = String(v);
  if (/^\d+$/.test(text)) return BigInt(text);
  throw new Error(`witness value is not an integer: ${text}`);
}

async function runKey(key: string, input: Record<string, unknown>): Promise<Run> {
  const { wasm } = wasmOf.get(key)!;
  const wtns = join(BUILD, `w${seq++}.wtns`);
  try {
    await snarkjs.wtns.calculate(input, wasm, wtns);
    const raw = await snarkjs.wtns.exportJson(wtns);
    const list = Array.isArray(raw) ? raw : raw.witness;
    return { ok: true, w: list.map(asBig) };
  } catch (err) {
    return { ok: false, error: String((err as Error).message ?? err).split("\n")[0] };
  }
}

async function run(file: string, input: Record<string, unknown>): Promise<Run> {
  compile(file);
  return runKey(file, input);
}

function signal(file: string, name: string): number {
  const { sym } = wasmOf.get(file) ?? compile(file);
  for (const line of readFileSync(sym, "utf8").split("\n")) {
    const parts = line.split(",");
    if (parts[3] === name) return Number(parts[1]);
  }
  throw new Error(`${file} has no signal ${name}`);
}

function str(input: Record<string, bigint | bigint[]>): Record<string, string | string[]> {
  const out: Record<string, string | string[]> = {};
  for (const [key, value] of Object.entries(input)) {
    out[key] = Array.isArray(value) ? value.map((n) => n.toString()) : value.toString();
  }
  return out;
}

test("range overflow is refused and in-range values pass", { skip }, async () => {
  const max = (1n << 64n) - 1n;
  assert.equal((await run("u64_check.circom", { in: max.toString() })).ok, true);
  assert.equal((await run("u64_check.circom", { in: "0" })).ok, true);
  assert.equal((await run("u64_check.circom", { in: (1n << 64n).toString() })).ok, false);
  assert.equal((await run("bps_check.circom", { in: "0" })).ok, true);
  assert.equal((await run("bps_check.circom", { in: "1000" })).ok, true);
  assert.equal((await run("bps_check.circom", { in: "1001" })).ok, false);
  assert.equal((await run("bps_check.circom", { in: "10000" })).ok, false);
  assert.equal((await run("diff_check.circom", { lo: "3", hi: "5" })).ok, true);
  assert.equal((await run("diff_check.circom", { lo: "5", hi: "3" })).ok, false);
});

test("note, lock and collateral use the domain table and reject a wrong domain", { skip }, async () => {
  const amount = 1000n;
  const sk = 7n;
  const blinding = 8n;
  const pk = poseidonHash([sk]);
  const note = poseidonHash([amount, pk, blinding]);
  const honest = await run("note_check.circom", str({ amount, sk, blinding, expected: note }));
  assert.equal(honest.ok, true, honest.ok ? "" : honest.error);
  assert.equal(
    (await run("note_check.circom", str({ amount: 1n << 64n, sk, blinding, expected: 0n }))).ok,
    false,
  );

  const field = 9n;
  const ns = 10n;
  const b = 11n;
  const nsH = poseidonHash([ns]);
  const lockPk = poseidonHash([DOM_LOCK, field, pk, nsH]);
  const lock = poseidonHash([amount, lockPk, b]);
  const N = poseidonHash([DOM_LNULL, ns, lock]);
  const lockIn = { field, ownerPk: pk, ns, amount, b };
  assert.equal(
    (await run("lock_check.circom", str({ ...lockIn, expectedLock: lock, expectedN: N }))).ok,
    true,
  );
  const wrongLock = poseidonHash([amount, poseidonHash([DOM_FEE, field, pk, nsH]), b]);
  assert.equal(
    (await run("lock_check.circom", str({ ...lockIn, expectedLock: wrongLock, expectedN: N }))).ok,
    false,
  );
  const wrongN = poseidonHash([DOM_LOCK, ns, lock]);
  assert.equal(
    (await run("lock_check.circom", str({ ...lockIn, expectedLock: lock, expectedN: wrongN }))).ok,
    false,
  );
  const unboundN = poseidonHash([DOM_LNULL, ns]);
  assert.equal(
    (await run("lock_check.circom", str({ ...lockIn, expectedLock: lock, expectedN: unboundN }))).ok,
    false,
  );
  assert.notEqual(lock, wrongLock);
  assert.notEqual(N, wrongN);

  const loanKey = 12n;
  const blind = 13n;
  const collPk = poseidonHash([DOM_LOCK_COLL, loanKey, pk, 0n]);
  const coll = poseidonHash([amount, collPk, blind]);
  const collIn = { collAmt: amount, loanKey, borrowerPk: pk, collBlind: blind };
  assert.equal((await run("coll_check.circom", str({ ...collIn, expectedNote: coll }))).ok, true);
  const wrongColl = poseidonHash([amount, poseidonHash([DOM_LOCK, loanKey, pk, 0n]), blind]);
  assert.equal((await run("coll_check.circom", str({ ...collIn, expectedNote: wrongColl }))).ok, false);
});

test("select accepts one hot selector and refuses a non-boolean or a double bit", { skip }, async () => {
  const v = [9n, 8n, 7n, 6n];
  assert.equal((await run("select_check.circom", str({ sel: [0n, 1n, 0n, 0n], v, expected: 8n }))).ok, true);
  assert.equal(
    (await run("select_check.circom", str({ sel: [1n, 1n, 0n, 0n], v, expected: 17n }))).ok,
    false,
  );
  assert.equal((await run("select_check.circom", str({ sel: [0n, 0n, 0n, 0n], v, expected: 0n }))).ok, false);
  assert.equal(
    (await run("select_check.circom", str({ sel: [2n, 0n, 0n, 0n], v, expected: 18n }))).ok,
    false,
  );
});

type FeeRow = { id: string; input: Record<string, string>; expect: Record<string, string> };

function feeRows(kind: "positive" | "negative", required: string[]): FeeRow[] {
  const rows: FeeRow[] = JSON.parse(readFileSync(join(HERE, "fee_lane.vectors.json"), "utf8"))[kind];
  const ids = new Set(rows.map((row) => row.id));
  for (const id of required) assert.equal(ids.has(id), true, id);
  return rows;
}

function runFeeRow(row: FeeRow): Promise<Run> {
  return run("fee_check.circom", {
    ...row.input,
    expectedFee: row.expect.fee,
    expectedNote: row.expect.fee_note,
    expectedEx: row.expect.ephX,
    expectedEy: row.expect.ephY,
    expectedCt: row.expect.fee_ct,
  });
}

test("fee lane accepts every positive vector", { skip, timeout: 180_000 }, async () => {
  for (const row of feeRows("positive", ["zero_bps", "fee_v1", "d1_golden"])) {
    const result = await runFeeRow(row);
    assert.equal(result.ok, true, `${row.id} was refused: ${result.ok ? "" : result.error}`);
  }
});

test("fee lane rejects every negative vector", { skip, timeout: 180_000 }, async () => {
  const required = [
    "range_overflow",
    "range_overflow_fee_max",
    "wrong_domain",
    "fee_commit_mismatch",
    "ecdh_blind_mismatch",
    "bps_1001",
    "zero_eph",
  ];
  for (const row of feeRows("negative", required)) {
    assert.equal((await runFeeRow(row)).ok, false, `${row.id} was accepted`);
  }
});

test("deposit hashes base into hCtx, and faucet pins base 0", { skip, timeout: 180_000 }, async () => {
  const moveDeposit = poseidonHash([DOM_DEP, 10n, 10n, 4n, 1n, 2n, 3n, 1n]);
  const moveFaucet = poseidonHash([DOM_DEP, 10n, 0n, 4n, 1n, 2n, 3n, 1n]);
  assert.notEqual(moveDeposit, moveFaucet);
  compile("dep_ctx.circom");
  const ctxAt = signal("dep_ctx.circom", "main.hCtx");
  const depositVec = await run(
    "dep_ctx.circom",
    str({
      value: 10n,
      base: 10n,
      fee_commit: 4n,
      ephX: 1n,
      ephY: 2n,
      fee_ct: 3n,
      cfg_version: 1n,
    }),
  );
  const faucetVec = await run(
    "dep_ctx.circom",
    str({
      value: 10n,
      base: 0n,
      fee_commit: 4n,
      ephX: 1n,
      ephY: 2n,
      fee_ct: 3n,
      cfg_version: 1n,
    }),
  );
  assert.equal(depositVec.ok, true, depositVec.ok ? "" : depositVec.error);
  assert.equal(faucetVec.ok, true, faucetVec.ok ? "" : faucetVec.error);
  if (!depositVec.ok || !faucetVec.ok) return;
  assert.equal(depositVec.w[ctxAt], moveDeposit);
  assert.equal(faucetVec.w[ctxAt], moveFaucet);

  compileSource("deposit-main", join(CIR, "deposit/deposit.circom"));
  const noteAt = signal("deposit-main", "main.note");
  const feeAt = signal("deposit-main", "main.fee_note");
  const hAt = signal("deposit-main", "main.hCtx");
  const value = 10_000n;
  const notePk = 5n;
  const blind = 6n;
  const point = await treasuryPoint(2n);
  const rates = {
    bps: 100n,
    min: 1n,
    max: 50n,
    pk: 7n,
    salt: 11n,
    version: 1n,
    eph: 4n,
    tx: point.tx,
    ty: point.ty,
  };

  async function prove(base: bigint) {
    const lane = await feeLane({ base, ...rates });
    const input = str({
      value,
      pk: notePk,
      blind,
      base,
      fee_bps: rates.bps,
      fee_min: rates.min,
      fee_max: rates.max,
      fee_pk: rates.pk,
      tX: rates.tx,
      tY: rates.ty,
      fee_salt: rates.salt,
      cfg_version: rates.version,
      eph: rates.eph,
      q: lane.q,
      r: lane.r,
      fee_commit: lane.fee_commit,
    });
    const result = await runKey("deposit-main", input);
    assert.equal(result.ok, true, result.ok ? "" : result.error);
    if (!result.ok) return { hCtx: 0n, fee: lane.fee };
    const hCtx = poseidonHash([
      DOM_DEP,
      value,
      base,
      lane.fee_commit,
      lane.ephX,
      lane.ephY,
      lane.fee_ct,
      rates.version,
    ]);
    assert.equal(result.w[hAt], hCtx);
    assert.equal(result.w[feeAt], lane.fee_note);
    assert.equal(result.w[noteAt], poseidonHash([value - lane.fee, notePk, blind]));
    return { hCtx, fee: lane.fee };
  }

  const charged = await prove(value);
  const pinned = await prove(0n);
  assert.equal(charged.fee, 50n);
  assert.equal(pinned.fee, 0n);
  assert.notEqual(charged.hCtx, pinned.hCtx);
});

function sha256(label: string): string {
  return createHash("sha256").update(label).digest("hex");
}

function seeded(label: string): bigint {
  return BigInt(`0x${sha256(label)}`) % R;
}

const N = 16;
const ROOM = BigInt(`0x${sha256("essey.settle_fixtures.room")}`) % R;
const OTHER = BigInt(`0x${sha256("essey.settle_fixtures.other-room")}`) % R;
const SALE = { rule: 1n, lo: 100n, hi: 1_000n };
const LOAN = { rule: 2n, lo: 0n, hi: 1_000n };

function scenario(name: string, bounds: { rule: bigint; lo: bigint; hi: bigint }, values: bigint[]) {
  const salts = values.map((_, i) => seeded(`${name}-salt-${i}`));
  const commits = values.map((v, i) => poseidonHash([v, salts[i]]));
  const better = (v: bigint, w: bigint) => (bounds.rule === 1n ? v > w : v < w);
  let winner = -1;
  values.forEach((v, i) => {
    if (v < bounds.lo || v > bounds.hi) return;
    if (winner < 0 || better(v, values[winner])) winner = i;
  });
  const has = winner >= 0;
  return {
    name,
    values,
    salts,
    commits,
    statement: {
      commits,
      n: BigInt(values.length),
      ...bounds,
      hasWinner: has ? 1n : 0n,
      winner: has ? BigInt(winner) : 0n,
      winValue: has ? values[winner] : 0n,
      room: ROOM,
    },
  };
}

type Statement = ReturnType<typeof scenario>["statement"];

function pad(xs: bigint[], fill = 0n): bigint[] {
  return [...xs, ...Array(N - xs.length).fill(fill)];
}

function digests(s: Statement): { hSet: bigint; hClaim: bigint } {
  const commits = pad(s.commits);
  return {
    hSet: poseidonHash(commits),
    hClaim: poseidonHash([s.n, s.lo, s.hi, s.rule, s.hasWinner, s.winner, s.winValue, s.room]),
  };
}

function circuitInput(s: Statement, values: bigint[], salts: bigint[]) {
  return {
    commits: pad(s.commits).map(String),
    n: s.n.toString(),
    lo: s.lo.toString(),
    hi: s.hi.toString(),
    rule: s.rule.toString(),
    hasWinner: s.hasWinner.toString(),
    winner: s.winner.toString(),
    winValue: s.winValue.toString(),
    room: s.room.toString(),
    values: pad(values).map(String),
    salts: pad(salts).map(String),
  };
}

test("T-AC-COMPAT: 29 V2 settle fixtures through SettleCompat(16)", { skip, timeout: 300_000 }, async () => {
  const scenarios = {
    sale: scenario("sale", SALE, [500n, 300n, 800n]),
    sale_tie: scenario("sale_tie", SALE, [800n, 300n, 800n]),
    sale_no_winner: scenario("sale_no_winner", SALE, [50n, 2_000n, 1_500n]),
    sale_ineligible_best: scenario("sale_ineligible_best", SALE, [500n, 2_000n, 300n]),
    loan: scenario("loan", LOAN, [800n, 1_200n, 650n]),
  };
  const staleCommit = poseidonHash([600n, seeded("stale-salt")]);
  type Case = {
    name: string;
    scenario: keyof typeof scenarios;
    kind: "valid" | "refused" | "swap" | "proves" | "mutated";
    rows?: Partial<Statement>;
    prove?: Partial<Statement>;
  };
  const cases: Case[] = [
    { name: "sale", scenario: "sale", kind: "valid" },
    { name: "sale_tie", scenario: "sale_tie", kind: "valid" },
    { name: "sale_no_winner", scenario: "sale_no_winner", kind: "valid" },
    { name: "sale_ineligible_best", scenario: "sale_ineligible_best", kind: "valid" },
    { name: "loan", scenario: "loan", kind: "valid" },
    { name: "sale_wrong_room", scenario: "sale", kind: "swap", rows: { room: OTHER } },
    { name: "sale_wrong_winner", scenario: "sale", kind: "refused", rows: { winner: 1n } },
    { name: "sale_wrong_value", scenario: "sale", kind: "refused", rows: { winValue: 801n } },
    { name: "sale_non_best_winner", scenario: "sale", kind: "refused", rows: { winner: 0n, winValue: 500n } },
    {
      name: "sale_omitted_entry",
      scenario: "sale",
      kind: "proves",
      prove: { n: 2n, winner: 0n, winValue: 500n },
      rows: { winner: 0n, winValue: 500n },
    },
    {
      name: "sale_stale_set",
      scenario: "sale",
      kind: "swap",
      rows: { n: 4n, commits: [...scenarios.sale.commits, staleCommit] },
    },
    { name: "sale_mutated_proof", scenario: "sale", kind: "mutated" },
    { name: "sale_wrong_rule", scenario: "sale", kind: "refused", rows: { rule: 2n } },
    { name: "sale_wrong_bounds", scenario: "sale", kind: "refused", rows: { hi: 700n } },
    { name: "sale_wrong_bounds_lo", scenario: "sale", kind: "swap", rows: { lo: 0n } },
    {
      name: "sale_claims_no_winner",
      scenario: "sale",
      kind: "refused",
      rows: { hasWinner: 0n, winner: 0n, winValue: 0n },
    },
    { name: "sale_tie_later_winner", scenario: "sale_tie", kind: "refused", rows: { winner: 2n } },
    {
      name: "sale_no_winner_claims_winner",
      scenario: "sale_no_winner",
      kind: "refused",
      rows: { hasWinner: 1n, winner: 1n, winValue: 2_000n },
    },
    {
      name: "sale_ineligible_best_claimed",
      scenario: "sale_ineligible_best",
      kind: "refused",
      rows: { winner: 1n, winValue: 2_000n },
    },
    { name: "loan_wrong_room", scenario: "loan", kind: "swap", rows: { room: OTHER } },
    { name: "loan_wrong_winner", scenario: "loan", kind: "refused", rows: { winner: 0n, winValue: 800n } },
    { name: "loan_wrong_value", scenario: "loan", kind: "refused", rows: { winValue: 649n } },
    {
      name: "loan_ineligible_winner",
      scenario: "loan",
      kind: "refused",
      rows: { winner: 1n, winValue: 1_200n },
    },
    {
      name: "loan_omitted_entry",
      scenario: "loan",
      kind: "proves",
      prove: { n: 2n, winner: 0n, winValue: 800n },
      rows: { winner: 0n, winValue: 800n },
    },
    {
      name: "loan_stale_set",
      scenario: "loan",
      kind: "swap",
      rows: { n: 4n, commits: [...scenarios.loan.commits, staleCommit] },
    },
    { name: "loan_mutated_proof", scenario: "loan", kind: "mutated" },
    { name: "loan_wrong_rule", scenario: "loan", kind: "refused", rows: { rule: 1n } },
    { name: "loan_wrong_bounds", scenario: "loan", kind: "refused", rows: { hi: 600n } },
    {
      name: "loan_claims_no_winner",
      scenario: "loan",
      kind: "refused",
      rows: { hasWinner: 0n, winner: 0n, winValue: 0n },
    },
  ];
  assert.equal(cases.length, 29);

  const move = readFileSync(join(REPO, "proto/sale_room_v2/tests/settle_fixtures.move"), "utf8");
  const grab = (suffix: string) => {
    const out = new Map<string, string>();
    for (const match of move.matchAll(
      new RegExp(`public fun (\\w+)_${suffix}\\(\\): \\w+ \\{ ([^}]+) \\}`, "g"),
    )) {
      out.set(match[1], match[2].trim());
    }
    return out;
  };
  const hSet = grab("h_set");
  const hClaim = grab("h_claim");
  const refused = grab("witness_refused");

  const built = compile("settle_compat.circom");
  const iSet = signal("settle_compat.circom", "main.hSet");
  const iClaim = signal("settle_compat.circom", "main.hClaim");
  assert.ok(existsSync(built.wasm));

  for (const c of cases) {
    const sc = scenarios[c.scenario];
    const published = { ...sc.statement, ...c.rows };
    const digest = digests(published);
    assert.equal(digest.hSet, BigInt(hSet.get(c.name) ?? "missing"), `${c.name} hSet`);
    assert.equal(digest.hClaim, BigInt(hClaim.get(c.name) ?? "missing"), `${c.name} hClaim`);
    assert.equal(refused.get(c.name), c.kind === "refused" ? "true" : "false", `${c.name} flag`);

    const proved =
      c.kind === "proves"
        ? { ...sc.statement, ...c.prove }
        : c.kind === "refused" || c.kind === "swap"
          ? published
          : sc.statement;
    const result = await run("settle_compat.circom", circuitInput(proved, sc.values, sc.salts));
    const stale = c.name.endsWith("stale_set");
    if (c.kind === "refused" || stale) {
      assert.equal(result.ok, false, `${c.name} should be refused`);
      continue;
    }
    assert.equal(result.ok, true, `${c.name} ${result.ok ? "" : result.error}`);
    if (!result.ok) continue;
    const got = { hSet: result.w[iSet], hClaim: result.w[iClaim] };
    const provedDigest = digests(proved);
    assert.equal(got.hSet, provedDigest.hSet, `${c.name} witness hSet`);
    assert.equal(got.hClaim, provedDigest.hClaim, `${c.name} witness hClaim`);
    if (c.kind === "proves")
      assert.notEqual(got.hClaim, digest.hClaim, `${c.name} must not match Move's rows`);
    else assert.equal(got.hClaim, digest.hClaim, `${c.name} public hClaim`);
  }
});
