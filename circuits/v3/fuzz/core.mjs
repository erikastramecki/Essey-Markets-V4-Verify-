import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
import { join } from "node:path";
import { R } from "../../../scripts/v3/spikes/crypto.mjs";
import { CIR, witness } from "../test/kit.mjs";

const require = createRequire(import.meta.url);
const U64 = 1n << 64n;
const GOLDEN = 0x9e3779b97f4a7c15n;

export function rng(seed) {
  let s = BigInt.asUintN(64, BigInt(seed) * GOLDEN + 0x632be59bd9b4e019n);
  const next = () => {
    s = BigInt.asUintN(64, s + GOLDEN);
    let z = BigInt.asUintN(64, (s ^ (s >> 30n)) * 0xbf58476d1ce4e5b9n);
    z = BigInt.asUintN(64, (z ^ (z >> 27n)) * 0x94d049bb133111ebn);
    return z ^ (z >> 31n);
  };
  const bits = (n) => {
    let v = 0n;
    for (let k = 0; k < n; k += 64) v = (v << 64n) | next();
    return BigInt.asUintN(n, v);
  };
  const below = (n) => bits(BigInt(n).toString(2).length + 64) % BigInt(n);
  const pick = (xs) => xs[Number(below(xs.length))];
  const u64 = () => pick([below(16n), below(1n << 20n), bits(64), U64 - 1n - below(4n)]);
  return { bits, below, pick, u64, field: () => below(R) };
}

const mod = (v) => ((v % R) + R) % R;

// Single-field values: boundaries (0, 1, p-1, 2^k), neighbours, aliases (+2^k, +l) and a random element.
export function perturbations(v, r, subOrder) {
  const out = [
    ["zero", 0n],
    ["one", 1n],
    ["p-1", R - 1n],
    ["+1", mod(v + 1n)],
    ["-1", mod(v - 1n)],
    ["neg", mod(-v)],
    ["bit0", mod(v ^ 1n)],
    ["2^14", 1n << 14n],
    ["2^20", 1n << 20n],
    ["2^64-1", U64 - 1n],
    ["2^64", U64],
    ["2^128", 1n << 128n],
    ["2^253", 1n << 253n],
    ["+2^20", mod(v + (1n << 20n))],
    ["+2^64", mod(v + U64)],
    ["+l", mod(v + subOrder)],
    ["rand", r.field()],
  ];
  const seen = new Set([v]);
  return out.filter(([, x]) => !seen.has(x) && seen.add(x));
}

export function paths(input) {
  const out = [];
  for (const [k, v] of Object.entries(input)) {
    if (!Array.isArray(v)) out.push([k]);
    else if (!Array.isArray(v[0])) v.forEach((_, i) => out.push([k, i]));
    else v.forEach((row, i) => row.forEach((_, j) => out.push([k, i, j])));
  }
  return out;
}

export const getAt = (input, p) => p.slice(1).reduce((v, i) => v[i], input[p[0]]);

export function setAt(input, p, value) {
  const copy = structuredClone(input);
  if (p.length === 1) copy[p[0]] = value;
  else if (p.length === 2) copy[p[0]][p[1]] = value;
  else copy[p[0]][p[1]][p[2]] = value;
  return copy;
}

export const label = (p) =>
  p[0] +
  p
    .slice(1)
    .map((i) => `[${i}]`)
    .join("");

export function symIndex(built, names) {
  const map = new Map();
  for (const line of readFileSync(built.sym, "utf8").split("\n")) {
    const parts = line.split(",");
    if (parts.length >= 4) map.set(parts.slice(3).join(","), Number(parts[1]));
  }
  return { map, slots: names.map((n) => map.get(`main.${n}`)) };
}

export async function run(built, input, slots) {
  try {
    const w = await witness(built, input);
    return { ok: true, w, publics: slots.map((i) => BigInt(w[i])) };
  } catch (err) {
    const message = String(err?.message ?? err);
    if (/assert failed/i.test(message)) return { ok: false, refused: true };
    return { ok: false, refused: false, error: message.slice(0, 300) };
  }
}

export async function loadR1cs(path) {
  const { readR1cs } = require(join(CIR, "node_modules/r1csfile/build/main.cjs"));
  const r1cs = await readR1cs(path, { loadConstraints: true, loadMap: false });
  const F = r1cs.curve.Fr;
  const lc = (o) => Object.entries(o).map(([w, c]) => [Number(w), F.toObject(c)]);
  const constraints = r1cs.constraints.map(([a, b, c]) => [lc(a), lc(b), lc(c)]);
  await r1cs.curve.terminate();
  const touching = Array.from({ length: r1cs.nVars }, () => new Set());
  constraints.forEach((con, k) => {
    for (const side of con) for (const [w] of side) touching[w].add(k);
  });
  const { nVars, nOutputs, nPubInputs, nPrvInputs } = r1cs;
  return { nVars, nOutputs, nPubInputs, nPrvInputs, constraints, touching: touching.map((ks) => [...ks]) };
}

const dot = (side, w) => side.reduce((acc, [i, c]) => (acc + c * w[i]) % R, 0n);

export const holds = (con, w) => (dot(con[0], w) * dot(con[1], w) - dot(con[2], w)) % R === 0n;

export function failing(r1cs, w) {
  const out = [];
  r1cs.constraints.forEach((con, k) => holds(con, w) || out.push(k));
  return out;
}

export const sameList = (a, b) => a.length === b.length && a.every((x, i) => x === b[i]);

// Every `<==` line of a circuit source, and whether its target reaches a `signal output` through `<==`
// assignments (a component counts as one node: any input of it may feed any output of it).
export function weakenings(src) {
  const outputs = new Set([...src.matchAll(/signal output (\w+)/g)].map((m) => m[1]));
  const edges = new Map();
  const sites = [];
  src.split("\n").forEach((text, i) => {
    const m = text.match(/([A-Za-z_]\w*)[\w.[\]]*\s*<==\s*([^;]+);/);
    if (!m) return;
    if (text.split("<==").length !== 2) throw new Error(`line ${i + 1}: more than one <==`);
    for (const [from] of m[2].matchAll(/(?<![.\w])[A-Za-z_]\w*/g)) {
      if (!edges.has(from)) edges.set(from, new Set());
      edges.get(from).add(m[1]);
    }
    sites.push({ line: i + 1, target: m[1], text: text.trim() });
  });
  const reaches = (start) => {
    const seen = new Set([start]);
    const stack = [start];
    while (stack.length) {
      const n = stack.pop();
      if (outputs.has(n)) return true;
      for (const next of edges.get(n) ?? []) if (!seen.has(next) && seen.add(next)) stack.push(next);
    }
    return false;
  };
  return sites.map((s) => ({ ...s, feedsOutput: reaches(s.target) }));
}
