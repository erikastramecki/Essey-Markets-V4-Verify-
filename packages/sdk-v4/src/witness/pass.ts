import { refuse } from "../errors.ts";
import { RELEASE_PINS } from "../pins.ts";

import * as v3 from "../v3/index.ts";
import { loadKit } from "./kit.ts";

/** `membership.move:44` HORIZON_STEP_MS and `membership_v4.circom` DOM_MTAG, DOM_MCTX, DOM_MCOMMIT, DOM_MCRED. */
export const HORIZON_STEP_MS = 3_600_000n;
const DOM = {
  MTAG: v3.tagToField("ess4/mtag"),
  MCTX: v3.tagToField("ess4/mctx"),
  MCOMMIT: v3.tagToField("ess4/mcommit"),
  MCRED: v3.tagToField("ess4/mcred"),
};
const DOMAIN_SPEND = 2n;
const ROLE_MEMBER = 0n;
const LOW_128 = (1n << 128n) - 1n;

/** A V4 member credential: the issuer's EdDSA-Poseidon signature over (commit, expiry, epoch, role 0). */
export type V4Credential = {
  secret: bigint;
  nullSecret: bigint;
  expiryMs: bigint;
  sig: { R8x: bigint; R8y: bigint; S: bigint };
};

/** The `PassKey` as the chain holds it: the issuer point and the revocation epoch Move supplies. */
export type PassKeyView = { ax: bigint; ay: bigint; epoch: bigint };

/** The chain's `PassKey` must hold the issuer this release pins: a rotated key needs a new release. */
export function assertIssuerPinned(key: PassKeyView): void {
  if (key.ax !== BigInt(RELEASE_PINS.passIssuer.ax)) refuse("CONFIG_UNPINNED", { reason: "passIssuer.ax" });
  if (key.ay !== BigInt(RELEASE_PINS.passIssuer.ay)) refuse("CONFIG_UNPINNED", { reason: "passIssuer.ay" });
}

export const credentialMessage = async (c: V4Credential, epoch: bigint) => {
  const { H } = await loadKit();
  return H([DOM.MCRED, H([DOM.MCOMMIT, c.secret, c.nullSecret]), c.expiryMs, epoch, ROLE_MEMBER]);
};

/** The pass each V4 route checks: a domain, a 32-byte room and bind split low half first, a nonce lane, a horizon. */
export type PassFor = { domain: bigint; room: bigint; bind: bigint; nonce: bigint; clockMs: bigint };

/** The later of the two horizons Move and v3api accept (`membership.move:285-288`, `v4-pass.ts` horizonsOf). */
export const horizonOf = (clockMs: bigint) => (clockMs / HORIZON_STEP_MS + 2n) * HORIZON_STEP_MS;

export async function passInput(c: V4Credential, key: PassKeyView, p: PassFor) {
  const { H } = await loadKit();
  const horizon = horizonOf(p.clockMs);
  if (c.expiryMs <= horizon) refuse("PASS_EXPIRES");
  const [roomLo, roomHi, bindLo, bindHi] = [
    p.room & LOW_128,
    p.room >> 128n,
    p.bind & LOW_128,
    p.bind >> 128n,
  ];
  const tag = H([DOM.MTAG, c.nullSecret, roomLo, roomHi, p.nonce]);
  const input = {
    tag,
    ctx: H([DOM.MCTX, p.domain, roomLo, roomHi, bindLo, bindHi]),
    horizon_ms: horizon,
    epoch: key.epoch,
    issuerAx: key.ax,
    issuerAy: key.ay,
    nonce: p.nonce,
    secret: c.secret,
    nullSecret: c.nullSecret,
    roomLo,
    roomHi,
    domain: p.domain,
    bindLo,
    bindHi,
    sigR8x: c.sig.R8x,
    sigR8y: c.sig.R8y,
    sigS: c.sig.S,
    role: ROLE_MEMBER,
    expiry: c.expiryMs,
  };
  return { tag, input };
}

/**
 * The SPEND pass `action::act` consumes (`action.move:198-203`): room and bind are both `stNull` as 32 big-endian
 * bytes (`membership.move:148-175`), at nonce 0.
 */
export const spendPassInput = (c: V4Credential, key: PassKeyView, stNull: bigint, clockMs: bigint) =>
  passInput(c, key, { domain: DOMAIN_SPEND, room: stNull, bind: stNull, nonce: 0n, clockMs });
