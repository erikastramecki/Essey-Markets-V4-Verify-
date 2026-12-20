// essey_v3::rows::loan_ext, the ext of loan kinds 12-15 (design decision 0033 Q1):
// keccak256("ess3/lext/" ‖ u8 kind ‖ loan id ‖ pool_l id ‖ bcs(u64 round) ‖ relayer ‖ bcs(encs) ‖ extra) mod R.

import { keccak_256 } from "@noble/hashes/sha3.js";
import { R } from "../../../scripts/v3/spikes/crypto.mjs";

const TAG = "ess3/lext/";

const bytesOf = (hex) => Buffer.from(hex.replace(/^0x/i, "").padStart(64, "0"), "hex");

function uleb(n) {
  const out = [];
  for (; n >= 0x80; n >>>= 7) out.push((n & 0x7f) | 0x80);
  return [...out, n];
}

function u64le(n) {
  const b = Buffer.alloc(8);
  b.writeBigUInt64LE(BigInt(n));
  return [...b];
}

export function loanExt({ kind, loan, poolL, round, relayer, encs, extra = new Uint8Array() }) {
  const bytes = Uint8Array.from([
    ...Buffer.from(TAG, "ascii"),
    Number(kind),
    ...bytesOf(loan),
    ...bytesOf(poolL),
    ...u64le(round),
    ...bytesOf(relayer),
    ...uleb(encs.length),
    ...encs.flatMap((e) => [...uleb(e.length), ...e]),
    ...extra,
  ]);
  return BigInt(`0x${Buffer.from(keccak_256(bytes)).toString("hex")}`) % R;
}
