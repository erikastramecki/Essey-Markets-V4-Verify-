import { EXPIRY, KEEPER_ROOM, N0, P_MINUS_254, U64_BOUND, membershipInput, n0Hex } from "./tools/common.mjs";

export const ROOM_B = n0Hex(167n);
export const STRANGER = "0x" + "be".repeat(32);
export const KEEPER_ISSUER_KEY = "02".repeat(32);
export const KEEPER_SECRET = 44444444444444444444444444444444n;
export const KEEPER_NULL_SECRET = 55555555555555555555555555555555n;
const OTHER_NULL_SECRET = 33333333333333333333333333333333n;

const SENDER_PASS = { domain: 1n };
const KEEPER_PASS = { domain: 3n, room: KEEPER_ROOM };

const lane = async (opts, name) => (await membershipInput(opts)).input[name];

export const ACCEPTED = {
  "a member sender pass": SENDER_PASS,
  "a member spend pass bound to n0": { domain: 2n, bind: n0Hex(N0) },
  "a keeper pass for its registry": KEEPER_PASS,
  "a deposit pass with nonce 1": { domain: 1n, nonce: 1n },
  "a pass signed for epoch 1": { domain: 1n, epoch: 1n },
};

// Each forge starts from an honest pass and changes only what its name says.
export const REFUSED = {
  "a room A pass that claims the ctx of room B": {
    base: SENDER_PASS,
    forge: async () => ({ ctx: await lane({ domain: 1n, room: ROOM_B }, "ctx") }),
  },
  "a room B pass that claims the tag it has in room A": {
    base: { domain: 1n, room: ROOM_B },
    forge: async () => ({ tag: await lane(SENDER_PASS, "tag") }),
  },
  "a pass that claims the ctx of another sender": {
    base: SENDER_PASS,
    forge: async () => ({ ctx: await lane({ domain: 1n, bind: STRANGER }, "ctx") }),
  },
  "a sender pass that claims the spend domain ctx": {
    base: SENDER_PASS,
    forge: async () => ({ ctx: await lane({ domain: 2n }, "ctx") }),
  },
  "a sender pass that claims the keeper domain ctx": {
    base: SENDER_PASS,
    forge: async () => ({ ctx: await lane({ domain: 3n }, "ctx") }),
  },
  "a sender pass with the keeper role": { base: { ...SENDER_PASS, role: 1n } },
  "a keeper pass with the member role": { base: { ...KEEPER_PASS, role: 0n } },
  "a credential signed for role 0 presented as a keeper pass": { base: { ...KEEPER_PASS, signedRole: 0n } },
  "a credential signed for role 1 presented as a member pass": { base: { ...SENDER_PASS, signedRole: 1n } },
  "a sender pass signed over the message without the role": {
    base: { ...SENDER_PASS, threeFieldMessage: true },
  },
  "a keeper pass signed over the message without the role": {
    base: { ...KEEPER_PASS, threeFieldMessage: true },
  },
  "a pass signed for epoch 0 presented at epoch 1": { base: SENDER_PASS, forge: () => ({ epoch: "1" }) },
  "a pass presented with a later expiry than the issuer signed": {
    base: SENDER_PASS,
    forge: () => ({ expiry: (EXPIRY + 86_400_000n).toString() }),
  },
  "a pass signed by another issuer": {
    base: { domain: 1n, issuerKey: KEEPER_ISSUER_KEY },
    forge: async () => ({
      issuerAx: await lane(SENDER_PASS, "issuerAx"),
      issuerAy: await lane(SENDER_PASS, "issuerAy"),
    }),
  },
  "a replayed pass under nonce 1 that keeps its nonce 0 tag": {
    base: SENDER_PASS,
    forge: () => ({ nonce: "1" }),
  },
  "a pass whose tag comes from another nullifier secret": {
    base: SENDER_PASS,
    forge: async () => ({
      nullSecret: OTHER_NULL_SECRET.toString(),
      tag: await lane({ domain: 1n, nullSecret: OTHER_NULL_SECRET }, "tag"),
    }),
  },
  "domain 0 with its own ctx": { base: { domain: 0n, role: 0n } },
  "domain 4 with its own ctx": { base: { domain: 4n, role: 0n } },
  "an issuer-signed expiry of p-254": { base: { domain: 1n, expiry: P_MINUS_254 } },
  "an issuer-signed expiry of 2^64": { base: { domain: 1n, expiry: U64_BOUND } },
  "an issuer-signed epoch of p-254": { base: { domain: 1n, epoch: P_MINUS_254 } },
  "an issuer-signed epoch of 2^64": { base: { domain: 1n, epoch: U64_BOUND } },
};

export async function forged({ base, forge }) {
  const { input } = await membershipInput(base);
  return { ...input, ...(forge ? await forge() : {}) };
}
