import { R } from "../../../scripts/v3/spikes/crypto.mjs";
import { holds } from "./core.mjs";

const HALF = R >> 1n;
const mod = (v) => ((v % R) + R) % R;

function inverse(a) {
  let [r0, r1, s0, s1] = [mod(a), R, 1n, 0n];
  while (r1) {
    const q = r0 / r1;
    [r0, r1, s0, s1] = [r1, r0 - q * r1, s1, s0 - q * s1];
  }
  return mod(s0);
}

function affine(side, val, det) {
  let k = 0n;
  const u = [];
  for (const [i, c] of side) {
    if (det[i]) k = (k + c * val[i]) % R;
    else u.push([i, c]);
  }
  return { k, u };
}

// sum(c_i * x_i) = rhs over the undetermined wires, or null when A*B is not linear in them.
function linear(con, val, det) {
  const [A, B, C] = con.map((side) => affine(side, val, det));
  if (A.u.length && B.u.length) return null;
  const [K, U] = A.u.length ? [B.k, A] : [A.k, B];
  const coef = new Map();
  for (const [i, c] of U.u) coef.set(i, (coef.get(i) ?? 0n) + K * c);
  for (const [i, c] of C.u) coef.set(i, (coef.get(i) ?? 0n) - c);
  const terms = [...coef].map(([i, c]) => [i, mod(c)]).filter(([, c]) => c !== 0n);
  return { terms, rhs: mod(C.k - K * U.k) };
}

const single = (side) => {
  const vars = side.filter(([i]) => i !== 0);
  if (vars.length !== 1) return null;
  return { w: vars[0][0], c1: vars[0][1], c0: side.find(([i]) => i === 0)?.[1] ?? 0n };
};

// Wires pinned to {0, 1} by a constraint (a1*b + a0) * (b1*b + b0) = c0 whose roots are 0 and 1.
export function binaryWires(r1cs) {
  const bin = new Uint8Array(r1cs.nVars);
  for (const [A, B, C] of r1cs.constraints) {
    if (C.some(([i]) => i !== 0)) continue;
    const a = single(A);
    const b = single(B);
    if (!a || !b || a.w !== b.w) continue;
    const c0 = C.find(([i]) => i === 0)?.[1] ?? 0n;
    const f = (x) => mod((a.c1 * x + a.c0) * (b.c1 * x + b.c0) - c0);
    if (mod(a.c1 * b.c1) !== 0n && f(0n) === 0n && f(1n) === 0n) bin[a.w] = 1;
  }
  return bin;
}

const byValue = (x, y) => (x[1] < y[1] ? -1 : x[1] > y[1] ? 1 : 0);

// Binary unknowns with same-sign superincreasing weights whose total is below p have at most one solution.
function bitSolve(terms, rhs) {
  const signed = terms.map(([i, c]) => [i, c > HALF ? c - R : c]);
  const neg = signed[0][1] < 0n;
  if (signed.some(([, s]) => s < 0n !== neg)) return null;
  const weights = signed.map(([i, s]) => [i, neg ? -s : s]).sort(byValue);
  let total = 0n;
  for (const [, a] of weights) {
    if (a <= total) return null;
    total += a;
  }
  if (total >= R) return null;
  let t = neg ? mod(-rhs) : rhs;
  const out = [];
  for (let k = weights.length - 1; k >= 0; k--) {
    const [i, a] = weights[k];
    const bit = t >= a ? 1n : 0n;
    t -= bit * a;
    out.push([i, bit]);
  }
  return { out, feasible: t === 0n };
}

export function propagate(r1cs, bin, val, det, cons, steps = null) {
  const queue = [...cons];
  const queued = new Uint8Array(r1cs.constraints.length);
  for (const k of queue) queued[k] = 1;
  const set = (i, v) => {
    val[i] = v;
    det[i] = 1;
    for (const k of r1cs.touching[i])
      if (!queued[k]) {
        queued[k] = 1;
        queue.push(k);
      }
  };
  let feasible = true;
  while (queue.length) {
    const k = queue.pop();
    queued[k] = 0;
    const lin = linear(r1cs.constraints[k], val, det);
    if (!lin?.terms.length) continue;
    if (lin.terms.length === 1) {
      const [i, c] = lin.terms[0];
      steps?.push({ k, wires: [i] });
      set(i, (lin.rhs * inverse(c)) % R);
      continue;
    }
    if (!lin.terms.every(([i]) => bin[i])) continue;
    const bits = bitSolve(lin.terms, lin.rhs);
    if (!bits) continue;
    feasible &&= bits.feasible;
    steps?.push({ k, wires: bits.out.map(([i]) => i) });
    for (const [i, b] of bits.out) set(i, b);
  }
  return feasible;
}

// Marks every wire the input wires fix uniquely at this witness. An unmarked wire can take another value without
// moving any input; an unmarked output is an under-constrained public. The input wires come from the .sym names:
// the r1cs header still counts an input circom folded into a constant (`base === 0`), so a range would be off by one.
export function determinacy(r1cs, w, inputWires) {
  const det = new Uint8Array(r1cs.nVars);
  det[0] = 1;
  for (const i of inputWires) det[i] = 1;
  const val = [...w];
  const bin = binaryWires(r1cs);
  const steps = [];
  propagate(r1cs, bin, val, det, r1cs.constraints.keys(), steps);
  const drift = val.findIndex((v, i) => v !== w[i]);
  return { det, bin, drift, steps };
}

// Sets some input wires and replays the solve steps without the wasm, so a check the wasm asserts but the r1cs
// lacks cannot refuse the input. Undetermined wires keep their honest values. ok means every constraint holds.
// The honest order is not final: a step solved under a zero coefficient (useLo = 0 in useLo * lo) skipped a
// wire it depends on once the coefficient moves, so passes repeat until no step is pending.
export function resolve(r1cs, analysis, w, changes) {
  const { steps } = analysis;
  analysis.stepAt ??= stepIndex(r1cs, steps);
  const val = [...w];
  const changed = new Set();
  const pending = new Uint8Array(steps.length);
  let dirty = false;
  const change = (i, v) => {
    val[i] = v;
    changed.add(i);
    for (const k of r1cs.touching[i])
      if (analysis.stepAt[k] >= 0) {
        pending[analysis.stepAt[k]] = 1;
        dirty = true;
      }
  };
  for (const [i, v] of changes) if (v !== w[i]) change(i, v);
  const det = Uint8Array.from(analysis.det);
  for (let pass = 0; dirty && pass < MAX_PASSES; pass++) {
    dirty = false;
    const res = replayPass(r1cs, steps, pending, val, det, change);
    if (!res) return { ok: false };
  }
  const check = new Set();
  for (const i of changed) for (const k of r1cs.touching[i]) check.add(k);
  return { ok: !dirty && [...check].every((k) => holds(r1cs.constraints[k], val)), val };
}

const MAX_PASSES = 32;

function replayPass(r1cs, steps, pending, val, det, change) {
  for (let s = 0; s < steps.length; s++) {
    if (!pending[s]) continue;
    pending[s] = 0;
    const { k, wires } = steps[s];
    for (const i of wires) det[i] = 0;
    const lin = linear(r1cs.constraints[k], val, det);
    for (const i of wires) det[i] = 1;
    if (!lin || lin.terms.length !== wires.length) continue;
    const solved =
      wires.length === 1
        ? { out: [[wires[0], (lin.rhs * inverse(lin.terms[0][1])) % R]], feasible: true }
        : bitSolve(lin.terms, lin.rhs);
    if (!solved?.feasible) return false;
    for (const [i, v] of solved.out) if (v !== val[i]) change(i, v);
  }
  return true;
}

function stepIndex(r1cs, steps) {
  const at = new Int32Array(r1cs.constraints.length).fill(-1);
  steps.forEach(({ k }, s) => {
    at[k] = s;
  });
  return at;
}

function openConstraints(r1cs, det) {
  const open = new Set();
  for (let i = 1; i < r1cs.nVars; i++) if (!det[i]) for (const k of r1cs.touching[i]) open.add(k);
  return [...open];
}

function linkedTo(r1cs, det, outputs) {
  const seen = new Set(outputs);
  const stack = [...outputs];
  while (stack.length) {
    const i = stack.pop();
    for (const k of r1cs.touching[i])
      for (const side of r1cs.constraints[k])
        for (const [j] of side)
          if (!det[j] && !seen.has(j)) {
            seen.add(j);
            stack.push(j);
          }
  }
  return [...seen].sort((a, b) => a - b);
}

// Moves one undetermined wire linked to a loose output, re-solves what follows from it, and keeps the result
// only if every constraint holds and an output moved: a second witness for the same inputs.
export function alternative(r1cs, w, analysis, maxTries = 200) {
  const { det, bin } = analysis;
  const loose = [];
  for (let i = 1; i <= r1cs.nOutputs; i++) if (!det[i]) loose.push(i);
  if (!loose.length) return { loose, witness: null };
  const open = openConstraints(r1cs, det);
  for (const src of linkedTo(r1cs, det, loose).slice(0, maxTries)) {
    for (const v of bin[src] ? [1n - w[src]] : [mod(w[src] + 1n), mod(w[src] - 1n)]) {
      const val = [...w];
      const d = Uint8Array.from(det);
      val[src] = v;
      d[src] = 1;
      if (!propagate(r1cs, bin, val, d, open)) continue;
      if (!open.every((k) => holds(r1cs.constraints[k], val))) continue;
      const moved = loose.filter((i) => val[i] !== w[i]);
      if (moved.length) return { loose, witness: { source: src, moved } };
    }
  }
  return { loose, witness: null };
}
