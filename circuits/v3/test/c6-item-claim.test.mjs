import { readFileSync, rmSync } from "node:fs";
import { join } from "node:path";
import { before, describe, test } from "node:test";
import assert from "node:assert/strict";
import {
  DOM_INULL, DOM_ISALT, DOM_ITEM, R, fieldOfAddress, itemClaim, sellerFallbackSalt,
  sellerNoWinnerSalt, winnerSalt,
} from "../ref/item-claim.mjs";
import {
  BUILD, CIR, compile, expectWitnessFail, prove, signal, verifyProof, witness, writeText,
} from "./kit.mjs";

const saleKey = 0x511e4e01abcden;

function roomIdField() {
  return fieldOfAddress(
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffn,
  );
}

const CLAIM = join(CIR, "item_claim/item_claim.circom");

function domainReturn(name) {
  const src = readFileSync(join(CIR, "lib/domains.circom"), "utf8");
  const m = src.match(new RegExp(`function ${name}\\(\\) \\{[\\s\\S]*?return (\\d+);`));
  if (!m) throw new Error(`missing ${name} in domains.circom`);
  return BigInt(m[1]);
}

function poseidonArities(src) {
  return [...src.matchAll(/Poseidon\((\d+)\)/g)].map((m) => Number(m[1]));
}

describe("C6 ItemClaim", { timeout: 900_000 }, () => {
  let built;
  let checker;
  const winner = {
    claimSk: 77n,
    ns: 88n,
    roomField: saleKey,
    recipientField: fieldOfAddress(0x1111n),
    relayerField: fieldOfAddress(0x2222n),
  };
  let winnerSaltV;
  let winnerRow;

  before(async () => {
    built = compile(CLAIM, join(BUILD, "item_claim"));
    winnerSaltV = await winnerSalt(winner.ns);
    winnerRow = await itemClaim({ ...winner, claimSalt: winnerSaltV });
    const src = readFileSync(CLAIM, "utf8").replace(/\ncomponent main = ItemClaim\(\);\s*$/, "\n");
    const file = join(CIR, "item_claim/_mutant_check.circom");
    writeText(file, `${src}
template ItemClaimCheck() {
    signal input itemClaimC;
    signal input Ni;
    signal input hCtx;
    signal input claimSk;
    signal input claimSalt;
    signal input roomField;
    signal input recipientField;
    signal input relayerField;

    component c = ItemClaim();
    c.claimSk <== claimSk;
    c.claimSalt <== claimSalt;
    c.roomField <== roomField;
    c.recipientField <== recipientField;
    c.relayerField <== relayerField;
    c.itemClaimC === itemClaimC;
    c.Ni === Ni;
    c.hCtx === hCtx;
}

component main {public [itemClaimC, Ni, hCtx]} = ItemClaimCheck();
`);
    try {
      checker = compile(file, join(BUILD, "item_claim_check"));
    } finally {
      rmSync(file, { force: true });
    }
  });

  test("domains and Poseidon arities match the shared table, and publics are 3", () => {
    assert.equal(DOM_ITEM, domainReturn("DOM_ITEM"));
    assert.equal(DOM_ISALT, domainReturn("DOM_ISALT"));
    assert.equal(DOM_INULL, domainReturn("DOM_INULL"));
    assert.ok(DOM_ITEM < R && DOM_ISALT < R && DOM_INULL < R);
    const src = readFileSync(CLAIM, "utf8") + readFileSync(join(CIR, "lib/note.circom"), "utf8");
    const arities = poseidonArities(src);
    assert.deepEqual(arities.sort((a, b) => a - b), [1, 3, 3, 3, 3]);
    assert.ok(arities.every((n) => n <= 16));
    assert.equal(built.counts.publicInputs, 0);
    assert.equal(built.counts.publicOutputs, 3);
    assert.equal(built.counts.nPublic, 3);
    assert.ok(checker.counts.nPublic <= 8);
    console.log("C6 constraints", { itemClaim: built.counts, checker: checker.counts });
  });

  test("a winner opens the claim, and the witness matches the reference", async () => {
    const input = {
      claimSk: winner.claimSk,
      claimSalt: winnerSaltV,
      roomField: winner.roomField,
      recipientField: winner.recipientField,
      relayerField: winner.relayerField,
    };
    const w = await witness(built, input);
    assert.equal(signal(built, w, "itemClaimC"), winnerRow.itemClaimC);
    assert.equal(signal(built, w, "Ni"), winnerRow.Ni);
    assert.equal(signal(built, w, "hCtx"), winnerRow.hCtx);
    const checked = await witness(checker, {
      ...input,
      itemClaimC: winnerRow.itemClaimC,
      Ni: winnerRow.Ni,
      hCtx: winnerRow.hCtx,
    });
    assert.equal(signal(checker, checked, "itemClaimC"), winnerRow.itemClaimC);
  });

  test("the no-winner seller salt opens, and the expire fallback salt does not", async () => {
    const sellerSecret = 99n;
    const claimSk = 55n;
    const salt = await sellerNoWinnerSalt(sellerSecret, saleKey);
    const fallback = await sellerFallbackSalt(sellerSecret);
    assert.notEqual(salt, fallback);
    const row = await itemClaim({
      claimSk,
      claimSalt: salt,
      roomField: saleKey,
      recipientField: winner.recipientField,
      relayerField: winner.relayerField,
    });
    const input = {
      claimSk,
      claimSalt: salt,
      roomField: saleKey,
      recipientField: winner.recipientField,
      relayerField: winner.relayerField,
    };
    const w = await witness(built, input);
    assert.equal(signal(built, w, "itemClaimC"), row.itemClaimC);
    await expectWitnessFail(checker, {
      ...input,
      claimSalt: fallback,
      itemClaimC: row.itemClaimC,
      Ni: row.Ni,
      hCtx: row.hCtx,
    });
  });

  test("wrong sk, a loser's salt, a swapped recipient, and a swapped relayer fail", async () => {
    const honest = {
      claimSk: winner.claimSk,
      claimSalt: winnerSaltV,
      roomField: winner.roomField,
      recipientField: winner.recipientField,
      relayerField: winner.relayerField,
      itemClaimC: winnerRow.itemClaimC,
      Ni: winnerRow.Ni,
      hCtx: winnerRow.hCtx,
    };
    await expectWitnessFail(checker, { ...honest, claimSk: winner.claimSk + 1n });
    const loserSalt = await winnerSalt(winner.ns + 1n);
    assert.notEqual(loserSalt, winnerSaltV);
    await expectWitnessFail(checker, { ...honest, claimSalt: loserSalt });
    const otherRecipient = fieldOfAddress(0x3333n);
    assert.notEqual(otherRecipient, winner.recipientField);
    await expectWitnessFail(checker, { ...honest, recipientField: otherRecipient });
    await expectWitnessFail(checker, { ...honest, relayerField: fieldOfAddress(0x4444n) });
  });

  test("sale_key and field(room id) are different bindings", async () => {
    const roomField = roomIdField();
    assert.notEqual(roomField, saleKey);
    const asRoom = await itemClaim({ ...winner, claimSalt: winnerSaltV, roomField });
    assert.notEqual(asRoom.Ni, winnerRow.Ni);
    assert.notEqual(asRoom.hCtx, winnerRow.hCtx);
    await expectWitnessFail(checker, {
      claimSk: winner.claimSk,
      claimSalt: winnerSaltV,
      roomField,
      recipientField: winner.recipientField,
      relayerField: winner.relayerField,
      itemClaimC: winnerRow.itemClaimC,
      Ni: winnerRow.Ni,
      hCtx: winnerRow.hCtx,
    });
  });

  test("an address above R is reduced, and two recipients get two contexts", async () => {
    const huge = (1n << 256n) - 1n;
    const reduced = fieldOfAddress(huge);
    assert.equal(reduced, huge % R);
    assert.ok(reduced < R);
    const a = await itemClaim({ ...winner, claimSalt: winnerSaltV, recipientField: reduced });
    const b = await itemClaim({
      ...winner,
      claimSalt: winnerSaltV,
      recipientField: fieldOfAddress(0x5555n),
    });
    assert.equal(a.itemClaimC, b.itemClaimC);
    assert.notEqual(a.hCtx, b.hCtx);
  });

  test("ignoring the recipient makes a swap produce the same public hCtx", async () => {
    const src = readFileSync(CLAIM, "utf8").replace(
      "    hc.inputs[1] <== recipientField;",
      "    hc.inputs[1] <== roomField;",
    );
    const file = join(CIR, "item_claim/_mutant_recipient.circom");
    writeText(file, src);
    try {
      const mutant = compile(file, join(BUILD, "item-claim-recipient-mutant"));
      const other = fieldOfAddress(0x3333n);
      const inputA = {
        claimSk: winner.claimSk,
        claimSalt: winnerSaltV,
        roomField: saleKey,
        recipientField: winner.recipientField,
        relayerField: winner.relayerField,
      };
      const wa = await witness(built, inputA);
      const wb = await witness(built, { ...inputA, recipientField: other });
      assert.notEqual(signal(built, wa, "hCtx"), signal(built, wb, "hCtx"));
      const ma = await witness(mutant, inputA);
      const mb = await witness(mutant, { ...inputA, recipientField: other });
      assert.equal(signal(mutant, ma, "hCtx"), signal(mutant, mb, "hCtx"));
      assert.equal(signal(mutant, ma, "itemClaimC"), signal(mutant, mb, "itemClaimC"));
      assert.equal(signal(mutant, ma, "Ni"), signal(mutant, mb, "Ni"));
    } finally {
      rmSync(file, { force: true });
    }
  });

  test("ignoring the salt makes a loser's salt open the same commitment", async () => {
    const src = readFileSync(CLAIM, "utf8").replace(
      "    c.inputs[2] <== claimSalt;",
      "    c.inputs[2] <== 0;",
    );
    const file = join(CIR, "item_claim/_mutant_salt.circom");
    writeText(file, src);
    try {
      const mutant = compile(file, join(BUILD, "item-claim-salt-mutant"));
      const loserSalt = await winnerSalt(winner.ns + 1n);
      const input = {
        claimSk: winner.claimSk,
        claimSalt: winnerSaltV,
        roomField: saleKey,
        recipientField: winner.recipientField,
        relayerField: winner.relayerField,
      };
      const honestA = await witness(built, input);
      const honestB = await witness(built, { ...input, claimSalt: loserSalt });
      assert.notEqual(signal(built, honestA, "itemClaimC"), signal(built, honestB, "itemClaimC"));
      const ma = await witness(mutant, input);
      const mb = await witness(mutant, { ...input, claimSalt: loserSalt });
      assert.equal(signal(mutant, ma, "itemClaimC"), signal(mutant, mb, "itemClaimC"));
    } finally {
      rmSync(file, { force: true });
    }
  });

  test("ignoring claimSk in both hashes lets a wrong key open the claim", async () => {
    let src = readFileSync(CLAIM, "utf8");
    src = src.replace("    pk.sk <== claimSk;", "    pk.sk <== 0;");
    src = src.replace("    n.inputs[1] <== claimSk;", "    n.inputs[1] <== 0;");
    const file = join(CIR, "item_claim/_mutant_sk.circom");
    writeText(file, src);
    try {
      const mutant = compile(file, join(BUILD, "item-claim-sk-mutant"));
      const input = {
        claimSk: winner.claimSk,
        claimSalt: winnerSaltV,
        roomField: saleKey,
        recipientField: winner.recipientField,
        relayerField: winner.relayerField,
      };
      const honestA = await witness(built, input);
      const honestB = await witness(built, { ...input, claimSk: winner.claimSk + 1n });
      assert.notEqual(signal(built, honestA, "itemClaimC"), signal(built, honestB, "itemClaimC"));
      assert.notEqual(signal(built, honestA, "Ni"), signal(built, honestB, "Ni"));
      const ma = await witness(mutant, input);
      const mb = await witness(mutant, { ...input, claimSk: winner.claimSk + 1n });
      assert.equal(signal(mutant, ma, "itemClaimC"), signal(mutant, mb, "itemClaimC"));
      assert.equal(signal(mutant, ma, "Ni"), signal(mutant, mb, "Ni"));
    } finally {
      rmSync(file, { force: true });
    }
  });

  test("a local dev Groth16 proof verifies, and a swapped recipient does not", async () => {
    const input = {
      claimSk: winner.claimSk,
      claimSalt: winnerSaltV,
      roomField: saleKey,
      recipientField: winner.recipientField,
      relayerField: winner.relayerField,
    };
    const proved = await prove(built, input);
    assert.equal(proved.ok, true);
    assert.equal(proved.nPublic, 3);
    assert.equal(BigInt(proved.publicSignals[0]), winnerRow.itemClaimC);
    assert.equal(BigInt(proved.publicSignals[1]), winnerRow.Ni);
    assert.equal(BigInt(proved.publicSignals[2]), winnerRow.hCtx);
    const other = await itemClaim({
      ...winner,
      claimSalt: winnerSaltV,
      recipientField: fieldOfAddress(0x3333n),
    });
    const tamperedPath = join(built.dir, "public-tampered.json");
    const tampered = [...proved.publicSignals];
    tampered[2] = other.hCtx.toString();
    writeText(tamperedPath, JSON.stringify(tampered));
    assert.equal(verifyProof(
      join(built.dir, "verification_key.json"),
      tamperedPath,
      join(built.dir, "proof.json"),
    ), false);
  });
});
