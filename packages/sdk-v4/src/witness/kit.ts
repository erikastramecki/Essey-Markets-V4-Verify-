import { createRequire } from "node:module";

import * as v3 from "../v3/index.ts";

const require = createRequire(import.meta.url);
const { buildBabyjub, buildPoseidon } = require("circomlibjs");

export const R = v3.R;

export type Point = readonly [bigint, bigint];

/** circomlibjs Poseidon (equal to `sui::poseidon::poseidon_bn254` on arities 1 to 16) and Baby Jubjub. */
export type Kit = {
  H(xs: readonly bigint[]): bigint;
  /** PoseidonEx: `n` outputs of one sponge, as circomlib's `PoseidonEx(t, n)`. */
  Hx(xs: readonly bigint[], n: number): bigint[];
  mul(e: bigint, p: Point): Point;
  add(p: Point, q: Point): Point;
  base8: Point;
  subOrder: bigint;
  /** circomlibjs `packPoint`: y little-endian, bit 255 set when x is over half the field. */
  pack(p: Point): Uint8Array;
  /** On the curve, in the prime-order subgroup, not the identity and canonically packed, or null. */
  unpack(bytes: Uint8Array): Point | null;
};

type Field = { toObject(v: unknown): bigint; e(v: bigint): unknown };
type Poseidon = ((xs: bigint[], init?: number, n?: number) => unknown) & { F: Field };
type Baby = {
  F: Field;
  Base8: unknown[];
  subOrder: { toString(): string };
  mulPointEscalar(p: unknown[], e: bigint): unknown[];
  addPoint(p: unknown[], q: unknown[]): unknown[];
  packPoint(p: unknown[]): Uint8Array;
  unpackPoint(bytes: Uint8Array): unknown[] | null;
  inSubgroup(p: unknown[]): boolean;
};

let kit: Promise<Kit> | undefined;

async function build(): Promise<Kit> {
  const [h, bj] = (await Promise.all([buildPoseidon(), buildBabyjub()])) as [Poseidon, Baby];
  const pt = (p: unknown[]): Point => [bj.F.toObject(p[0]), bj.F.toObject(p[1])];
  const pack = ([x, y]: Point) => Uint8Array.from(bj.packPoint([bj.F.e(x), bj.F.e(y)]));
  // The bytes are a counterparty's (a lender's offer box): whatever they are, a scan reads null, never a throw.
  const unpack = (bytes: Uint8Array): Point | null => {
    try {
      const raw = bytes.length === 32 ? bj.unpackPoint(Uint8Array.from(bytes)) : null;
      if (!raw || !bj.inSubgroup(raw)) return null;
      const p = pt(raw);
      const canonical = pack(p).every((b, i) => b === bytes[i]);
      return canonical && !(p[0] === 0n && p[1] === 1n) ? p : null;
    } catch {
      return null;
    }
  };
  return {
    pack,
    unpack,
    H: (xs) => h.F.toObject(h([...xs])),
    Hx: (xs, n) => (h([...xs], 0, n) as unknown[]).map((v) => h.F.toObject(v)),
    mul: (e, [x, y]) => pt(bj.mulPointEscalar([bj.F.e(x), bj.F.e(y)], e)),
    add: ([px, py], [qx, qy]) => pt(bj.addPoint([bj.F.e(px), bj.F.e(py)], [bj.F.e(qx), bj.F.e(qy)])),
    base8: pt(bj.Base8),
    subOrder: BigInt(bj.subOrder.toString()),
  };
}

export function loadKit(): Promise<Kit> {
  kit ??= build();
  return kit;
}
