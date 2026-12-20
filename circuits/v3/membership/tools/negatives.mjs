import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";
import { readFileSync } from "node:fs";
import { EXPIRY, P_MINUS_254, R, U64_BOUND, membershipInput, rawLessThan } from "./common.mjs";

const here = path.dirname(fileURLToPath(import.meta.url));
const wasm = path.resolve(here, "../build/membership_js/membership.wasm");
const dir = mkdtempSync(path.join(tmpdir(), "b08-wtns-"));

function witness(input) {
  const file = path.join(dir, `in-${Math.random().toString(16).slice(2)}.json`);
  writeFileSync(file, JSON.stringify(input));
  const out = path.join(dir, `out-${Math.random().toString(16).slice(2)}.wtns`);
  const run = spawnSync(
    "node",
    [path.resolve(here, "../../node_modules/snarkjs/cli.js"), "wtns", "calculate", wasm, file, out],
    { encoding: "utf8" },
  );
  return run.status === 0;
}

test("raw LessThan accepts the p-k alias that the range check must reject", () => {
  // circomspect's documented alias, and the expiry bound this circuit uses.
  assert.equal(rawLessThan(8n, P_MINUS_254, 2n), 1n);
  assert.equal(rawLessThan(128n, P_MINUS_254, U64_BOUND), 1n);
  assert.ok(P_MINUS_254 > U64_BOUND);
});

test("domains 1, 2 and 3 with the matching role calculate a witness", async () => {
  for (const domain of [1n, 2n, 3n]) {
    const { input } = await membershipInput({
      domain,
      bind: domain === 2n ? "0x" + 42n.toString(16).padStart(64, "0") : undefined,
      room: domain === 3n ? "0x" + "11".repeat(32) : undefined,
    });
    assert.equal(witness(input), true, `domain ${domain}`);
  }
});

test("a p-k expiry with a real signature is rejected", async () => {
  const { input } = await membershipInput({ domain: 1n, expiry: P_MINUS_254 });
  assert.equal(input.expiry, P_MINUS_254.toString());
  assert.equal(witness(input), false);
});

test("a p-k epoch with a real signature is rejected", async () => {
  const { input } = await membershipInput({ domain: 1n, epoch: P_MINUS_254 });
  assert.equal(witness(input), false);
});

test("a p-k domain is rejected", async () => {
  const { input } = await membershipInput({ domain: P_MINUS_254, role: 0n });
  assert.equal(witness(input), false);
});

test("a p-k role is rejected", async () => {
  const { input } = await membershipInput({ domain: 1n, role: P_MINUS_254 });
  assert.equal(witness(input), false);
});

test("domain 0, domain 4, and a keeper role on a sender proof are rejected", async () => {
  for (const spec of [
    { domain: 0n, role: 0n },
    { domain: 4n, role: 0n },
    { domain: 1n, role: 1n },
    { domain: 3n, role: 0n },
  ]) {
    const { input } = await membershipInput(spec);
    assert.equal(witness(input), false, `domain ${spec.domain} role ${spec.role}`);
  }
});

test("one issuer key: a signature for one role proves no pass of the other role", async () => {
  for (const spec of [
    { domain: 3n, room: "0x" + "11".repeat(32), signedRole: 0n },
    { domain: 1n, signedRole: 1n },
  ]) {
    const { input } = await membershipInput(spec);
    assert.equal(witness(input), false, `domain ${spec.domain} signed for role ${spec.signedRole}`);
  }
});

test("an expiry of 2^64 is outside the u64 bound", async () => {
  const { input } = await membershipInput({ domain: 1n, expiry: U64_BOUND });
  assert.equal(witness(input), false);
  const ok = await membershipInput({ domain: 1n, expiry: U64_BOUND - 1n });
  assert.equal(witness(ok.input), true);
});

test("expiry and epoch used by the honest fixtures sit inside the field and under 2^64", () => {
  assert.ok(EXPIRY > 0n && EXPIRY < U64_BOUND && EXPIRY < R);
});

test("gate 2 hard-wires EdDSA enabled to the constant 1", () => {
  const src = readFileSync(path.resolve(here, "../membership.circom"), "utf8");
  assert.match(src, /sig\.enabled\s*<==\s*1\s*;/);
  assert.doesNotMatch(src, /signal input enabled/);
});
