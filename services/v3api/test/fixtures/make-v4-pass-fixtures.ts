// Proves. From the repo root, with the record-pinned membership_v4 files (X-v4setup batch 4):
//   V4_WASM=<membership_v4.wasm> V4_ZKEY=<membership_v4_final.zkey> node --import tsx \
//     services/v3api/test/fixtures/make-v4-pass-fixtures.ts
// Each credential is issued by the V4 desk itself under a throwaway issuer key, so a proof here is also proof the
// desk's signature is the one membership_v4.circom accepts.
import { createHash } from "node:crypto";
import { createRequire } from "node:module";
import { readFileSync, writeFileSync } from "node:fs";

import { poseidonHash } from "@mysten/sui/zklogin";
// @ts-expect-error snarkjs has no declaration file
import * as snarkjs from "snarkjs";

import { CredentialDesk } from "../../src/credential.ts";
import { FEE_PARAMS_DOMAIN } from "../../src/config.ts";
import { faucetRoom, DAY_MS } from "../../src/faucet.ts";
import type { CoinName } from "../../src/fee-params.ts";
import { halves } from "../../src/pass.ts";
import { DOM_MCTX, V4_MEMBERSHIP_VK_PATH, horizonsOf, v4CredentialHash } from "../../src/v4-pass.ts";

const { V4_WASM: wasm, V4_ZKEY: zkey } = process.env;
if (!wasm || !zkey) throw new Error("V4_WASM and V4_ZKEY must be set");

const require = createRequire(import.meta.url);
const DOM_MCOMMIT = 31397556496005253160862837108n;
const DOM_MTAG = 1871440201759652602215n;
const NOW_MS = 1_800_000_000_000;
const RELAYER = `0x${"5a".repeat(32)}`;
const FEE_ROOM = `0x${((1n << 255n) + FEE_PARAMS_DOMAIN).toString(16)}`;
const A = { secret: 11111111111111111111n, nullSecret: 22222222222222222222n };
const B = { secret: 33333333333333333333n, nullSecret: 44444444444444444444n };

type Eddsa = {
  F: { e(v: bigint): unknown; toObject(v: unknown): bigint };
  prv2pub(prv: Buffer): [unknown, unknown];
  signPoseidon(prv: Buffer, msg: unknown): { R8: [unknown, unknown]; S: bigint };
};
const eddsa = (await require("circomlibjs").buildEddsa()) as Eddsa;
const keyOf = (label: string) =>
  createHash("sha256").update(`v3api v4 pass fixture issuer ${label}`).digest();

function signerOf(prv: Buffer) {
  const [x, y] = eddsa.prv2pub(prv);
  return {
    publicKey: () => ({ ax: eddsa.F.toObject(x), ay: eddsa.F.toObject(y) }),
    sign: async (m: bigint) => {
      const s = eddsa.signPoseidon(prv, eddsa.F.e(m));
      return { R8x: eddsa.F.toObject(s.R8[0]), R8y: eddsa.F.toObject(s.R8[1]), S: s.S };
    },
  };
}

async function credential(label: string, member: typeof A, epoch: bigint) {
  const desk = CredentialDesk.memory({
    hash: v4CredentialHash,
    signer: signerOf(keyOf(label)),
    epoch: async () => epoch,
    now: () => NOW_MS,
  });
  const [invite] = desk.mintInvites(1, "member");
  const commitment = poseidonHash([DOM_MCOMMIT, member.secret, member.nullSecret]).toString();
  return (await desk.issue({ invite, commitment, role: "member" }, "fixture")).credential;
}

type Spec = {
  issuer?: string;
  member?: typeof A;
  epoch?: bigint;
  domain?: bigint;
  room?: string;
  bind?: string;
  horizon?: "near" | "far";
};

const nonceOf = (name: string) =>
  `0x${createHash("sha256").update(`v3api v4 pass fixture ${name}`).digest("hex")}`;
const faucet = (coin: CoinName): Spec => ({
  room: faucetRoom(coin, Math.floor(NOW_MS / DAY_MS)),
  bind: RELAYER,
});
const cases: Record<string, Spec> = {
  fee_far: {},
  fee_near: { horizon: "near" },
  fee_b: { member: B },
  fee_other_issuer: { issuer: "b" },
  fee_epoch_one: { epoch: 1n },
  fee_spend: { domain: 2n },
  faucet_tusdsui: faucet("tusdsui"),
  faucet_sui: faucet("sui"),
  faucet_b_sui: { ...faucet("sui"), member: B },
};

const vkBytes = readFileSync(V4_MEMBERSHIP_VK_PATH);
const vk = JSON.parse(vkBytes.toString("utf8"));
const [near, far] = horizonsOf(NOW_MS);
const out: Record<string, unknown> = {};
for (const [name, spec] of Object.entries(cases)) {
  const member = spec.member ?? A;
  const epoch = spec.epoch ?? 0n;
  const cred = await credential(spec.issuer ?? "a", member, epoch);
  const nonce = nonceOf(name);
  const [roomLo, roomHi] = halves(spec.room ?? FEE_ROOM);
  const [bindLo, bindHi] = halves(spec.bind ?? nonce);
  const domain = spec.domain ?? 1n;
  const input = {
    tag: poseidonHash([DOM_MTAG, member.nullSecret, roomLo, roomHi, 0n]),
    ctx: poseidonHash([DOM_MCTX, domain, roomLo, roomHi, bindLo, bindHi]),
    horizon_ms: spec.horizon === "near" ? near : far,
    epoch,
    issuerAx: cred.issuerPk.ax,
    issuerAy: cred.issuerPk.ay,
    nonce: 0n,
    secret: member.secret,
    nullSecret: member.nullSecret,
    roomLo,
    roomHi,
    domain,
    bindLo,
    bindHi,
    sigR8x: cred.sig.R8x,
    sigR8y: cred.sig.R8y,
    sigS: cred.sig.S,
    role: 0n,
    expiry: cred.expiryMs,
  };
  const stringed = Object.fromEntries(Object.entries(input).map(([k, v]) => [k, String(v)]));
  const { proof, publicSignals } = await snarkjs.groth16.fullProve(stringed, wasm, zkey);
  if (!(await snarkjs.groth16.verify(vk, publicSignals, proof))) throw new Error(`${name}: does not verify`);
  out[name] = {
    nonce,
    publicInputs: publicSignals,
    proof: { pi_a: proof.pi_a.slice(0, 2), pi_b: proof.pi_b.slice(0, 2), pi_c: proof.pi_c.slice(0, 2) },
    credential: cred,
  };
  console.log(`${name} proved`);
}

const file = {
  note: "GENERATED by make-v4-pass-fixtures.ts: TEST-ONLY membership_v4 key, throwaway issuer keys. Not for value.",
  vkSha256: createHash("sha256").update(vkBytes).digest("hex"),
  nowMs: String(NOW_MS),
  relayer: RELAYER,
  cases: out,
};
writeFileSync(new URL("./v4-pass-proofs.json", import.meta.url), `${JSON.stringify(file, null, 2)}\n`);
await (globalThis as { curve_bn128?: { terminate(): Promise<void> } }).curve_bn128?.terminate();
console.log(`wrote v4-pass-proofs.json for vk ${file.vkSha256}`);
