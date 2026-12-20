import { fileURLToPath } from "node:url";

export const ADMIN_PORT = 8790;

/** keccak256("essey/v3/fee-params/v1") mod R, digest read big-endian. The SDK exports the same value. */
export const FEE_PARAMS_DOMAIN =
  19380924832110146460012410651437679277945213189123416477031835074489817075182n;

/**
 * keccak256("essey/v3/faucet/v1") mod R, digest read big-endian (design decision 0202 §2). The SDK exports the
 * same value. A faucet pass room is 2^255 + Poseidon(FAUCET_DOMAIN, coinId, dayIndex), never this value alone.
 */
export const FAUCET_DOMAIN = 21538274494898800326212708171769491349346517068411511462579316980228095862992n;

/**
 * Circuit domain for a fee-params pass: 1 (SENDER). 2026-11-10: not the keeper domain, and 1 when
 * 1 and 2 are both flow-specific (`circuits/v3/membership/membership.circom:15-17`).
 */
export const PASS_CIRCUIT_DOMAIN = 1n;
/** The circuit's KEEPER domain: a keeper credential proves only this one (`membership.circom` role === keeper). */
export const KEEPER_CIRCUIT_DOMAIN = 3n;

/** TEST-ONLY dev key. sha256 of the bytes of `circuits/v3/membership/verification_key.json`. */
export const MEMBERSHIP_VK_SHA256 = "9de306df04a1ed717593158e11ac4b194708b484e50d3df3989945c4ba1f455b";
export const MEMBERSHIP_VK_PATH = fileURLToPath(
  new URL("../../../circuits/v3/membership/verification_key.json", import.meta.url),
);

export const NONCE_TTL_MS = 120_000;
export const NONCE_CAP = 10_000;
export const VERIFY_BURST = 20;
export const VERIFY_PER_SECOND = 5;
/** PRV-33, the owner's PRV33 row: a pass lane is `window * 2^16 + slot`, `window = floor(now / RATE_WINDOW_MS)`, `slot < RATE_K`. */
export const RATE_K = 60n;
export const RATE_WINDOW_MS = 3_600_000;
/** Fee-params requests (challenge, params, opening) per rate key per minute: a fifth of the verify refill. */
export const FEE_PER_KEY_MIN = 60;
/** The same for the one key all Tor clients share: one fee lane's 60 slots an hour per member, 60 a minute for all. */
export const TOR_FEE_PER_MIN = 60;

/** Base units per faucet grant, one grant per day-tag: 10 tUSDsui, 2 USDC, 0.25 SUI. */
export const GRANT_UNITS = { tusdsui: 10_000_000n, usdc: 2_000_000n, sui: 250_000_000n } as const;
