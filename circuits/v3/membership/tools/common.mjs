import { buildEddsa, buildPoseidon } from "circomlibjs";

export const R = 21888242871839275222246405745257275088548364400416034343698204186575808495617n;
// circomspect's example alias: raw LessThan treats this as a small negative.
export const P_MINUS_254 = R - 254n;
export const LOAN_KEY = 166n;
export const SENDER = "0x443cddd1470f1ea4a9464eeadea5a1b2c3d4e5f60718293a4b5c6d7e8f901234";
export const KEEPER_ROOM = "0x1111111111111111111111111111111111111111111111111111111111111111";
export const N0 = 7196312099451337213467349786914651826296036069016547624113969539417588544562n;
export const EXPIRY = 1793606400000n;
export const SECRET = 11111111111111111111111111111111n;
export const NULL_SECRET = 22222222222222222222222222222222n;
export const ISSUER_KEY = "01".repeat(32);
export const U64_BOUND = 1n << 64n;

export const halves = (hex) => {
  const b = Buffer.from(hex.replace(/^0x/, "").padStart(64, "0"), "hex");
  if (b.length !== 32) throw new Error(`expected 32 bytes, got ${b.length}`);
  return [BigInt("0x" + b.subarray(16).toString("hex")), BigInt("0x" + b.subarray(0, 16).toString("hex"))];
};

export const n0Hex = (n0) => "0x" + BigInt(n0).toString(16).padStart(64, "0");

export const loanRoom = () => n0Hex(LOAN_KEY);

// What LessThan(n) returns, with no Num2Bits on the inputs. Field subtraction wraps.
export function rawLessThan(n, a, b) {
  const sum = (((a + (1n << n) - b) % R) + R) % R;
  return 1n - ((sum >> n) & 1n);
}

let poseidon;
let eddsa;

async function crypto() {
  if (!poseidon) {
    poseidon = await buildPoseidon();
    eddsa = await buildEddsa();
  }
  return { poseidon, eddsa, F: poseidon.F };
}

export async function membershipInput(opts) {
  const { poseidon, eddsa, F } = await crypto();
  const H = (xs) => F.toObject(poseidon(xs));
  const domain = BigInt(opts.domain);
  const role = opts.role === undefined ? (domain === 3n ? 1n : 0n) : BigInt(opts.role);
  const expiry = BigInt(opts.expiry ?? EXPIRY);
  const epoch = BigInt(opts.epoch ?? 0);
  const nonce = BigInt(opts.nonce ?? 0);
  const secret = BigInt(opts.secret ?? SECRET);
  const nullSecret = BigInt(opts.nullSecret ?? NULL_SECRET);
  const room = opts.room ?? loanRoom();
  const bind = opts.bind ?? SENDER;
  const [roomLo, roomHi] = halves(room);
  const [bindLo, bindHi] = halves(bind);
  const commit = H([secret, nullSecret]);
  const signedRole = opts.signedRole === undefined ? role : BigInt(opts.signedRole);
  const msg = H(opts.threeFieldMessage ? [commit, expiry, epoch] : [commit, expiry, epoch, signedRole]);
  const tag = H([nullSecret, roomLo, roomHi, nonce]);
  const ctx = H([domain, roomLo, roomHi, bindLo, bindHi]);
  const prv = Buffer.from((opts.issuerKey ?? ISSUER_KEY).replace(/^0x/, ""), "hex");
  const pub = eddsa.prv2pub(prv);
  const sig = eddsa.signPoseidon(prv, F.e(msg));
  if (!eddsa.verifyPoseidon(F.e(msg), sig, pub)) throw new Error("issuer signature does not verify");
  const input = {
    tag: tag.toString(),
    ctx: ctx.toString(),
    expiry: expiry.toString(),
    epoch: epoch.toString(),
    issuerAx: F.toObject(pub[0]).toString(),
    issuerAy: F.toObject(pub[1]).toString(),
    nonce: nonce.toString(),
    secret: secret.toString(),
    nullSecret: nullSecret.toString(),
    roomLo: roomLo.toString(),
    roomHi: roomHi.toString(),
    domain: domain.toString(),
    bindLo: bindLo.toString(),
    bindHi: bindHi.toString(),
    sigR8x: F.toObject(sig.R8[0]).toString(),
    sigR8y: F.toObject(sig.R8[1]).toString(),
    sigS: sig.S.toString(),
    role: role.toString(),
  };
  return { input, tag, ctx, expiry, epoch, nonce, domain, role, room, bind, commit, msg };
}
