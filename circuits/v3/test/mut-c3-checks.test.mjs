// HEAVY: compiles LockBid. The check list the mutant runner uses holds on the merged circuit.
// Red evidence for each check is the mutant run: lock_bid/mutants.mjs.

import assert from "node:assert/strict";
import { join } from "node:path";
import { before, describe, test } from "node:test";
import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { failure } from "../joinsplit/mutants.run.mjs";
import { publicWireUse } from "../lock_bid/mutants.checks.mjs";
import { LOCK_BID } from "../lock_bid/mutants.mjs";
import { PUBLIC_ORDER } from "../lock_bid/ref.mjs";
import { BUILD, CIR, compile, signal, witness } from "./kit.mjs";

describe("MUT-C3 LockBid checks", { timeout: 900_000 }, () => {
  let built;
  let checks;

  before(async () => {
    checks = LOCK_BID.checks(await loadCrypto());
    built = compile(join(CIR, LOCK_BID.main), join(BUILD, "mut-c3-lock-bid"));
  });

  // Pins: the runner reads public signals as witness[1..7]; that is where circom puts them.
  test("witness[1..7] are the public signals in PUBLIC_ORDER", async () => {
    const w = await witness(built, checks[0].input);
    const named = PUBLIC_ORDER.map((s) => signal(built, w, s));
    assert.equal(LOCK_BID.nPublic, PUBLIC_ORDER.length);
    assert.deepEqual(w.slice(1, 1 + LOCK_BID.nPublic).map(BigInt), named);
    assert.deepEqual(named, checks[0].expect);
  });

  // Pins: the .r1cs reader agrees with circom's own counts, so the probe cannot pass by misreading.
  test("the constraint-file reader sees circom's 7 public signals, all constrained", () => {
    assert.deepEqual(publicWireUse(built.r1cs), { nPublic: built.counts.nPublic, unused: [] });
    assert.equal(built.counts.nPublic, 7);
  });

  test("every check holds on the merged circuit", async () => {
    const kinds = { fixture: 0, accepted: 0, refused: 0, probe: 0 };
    for (const check of checks) {
      assert.equal(await failure(built, LOCK_BID.nPublic, check), null, check.name);
      kinds[check.name.split(":")[0]]++;
    }
    console.log("MUT-C3 lock_bid checks", kinds);
    assert.deepEqual(kinds, { fixture: 8, accepted: 2, refused: 20, probe: 1 });
  });
});
