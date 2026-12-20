// Shared by test/c4-sale-settle*.test.mjs.

import assert from "node:assert/strict";
import { readFileSync, rmSync } from "node:fs";
import { join } from "node:path";
import { BUILD, CIR, compile, signal, witness, writeText } from "../test/kit.mjs";
import { LEVELS } from "../reclaim/reclaim-ref.mjs";
import { ARRAYS, PUBLICS, SCALARS } from "./ref.mjs";

export const SALE = join(CIR, "sale_settle/sale_settle.circom");
const MAIN_LINE = "\ncomponent main = SaleSettle(20);\n";

// Every edit must hit exactly once, so a refactor cannot turn a mutant into the original.
export function replaceOnce(src, from, to) {
  const hits = src.split(from).length - 1;
  if (hits !== 1) throw new Error(`anchor matched ${hits} times: ${from}`);
  return src.replace(from, () => to);
}

export function compileTemp(name, src) {
  const file = join(CIR, `sale_settle/_mutant_${name}.circom`);
  writeText(file, src);
  try {
    return compile(file, join(BUILD, `sale-settle-${name}`));
  } finally {
    rmSync(file, { force: true });
  }
}

export function mutant(name, edits) {
  let src = readFileSync(SALE, "utf8");
  for (const [from, to] of edits) src = replaceOnce(src, from, to);
  return compileTemp(name, src);
}

export function zeroed(anchor) {
  return [anchor, anchor.replace(/<== .*;/, "<== 0;")];
}

// Each row is [digest, anchor, replacement?]: the edit must move that digest and no other.
export async function assertTermsMove(built, input, want, terms) {
  assert.deepEqual(await accepts(built, input), want);
  for (const [i, [digest, anchor, replacement]] of terms.entries()) {
    const m = mutant(`term-${digest}-${i}`, [replacement ? [anchor, replacement] : zeroed(anchor)]);
    const got = await accepts(m, input);
    for (const p of PUBLICS) {
      if (p === digest) assert.notEqual(got[p], want[p], `${anchor} must move ${p}`);
      else assert.equal(got[p], want[p], `${anchor} must leave ${p}`);
    }
  }
}

export function checkerSource() {
  const body = replaceOnce(readFileSync(SALE, "utf8"), MAIN_LINE, "\n");
  const lines = (xs, f) => xs.map(f).join("\n");
  return `${body}
template SaleSettleCheck() {
    signal input pub[${PUBLICS.length}];
${lines(ARRAYS, (a) => `    signal input ${a}[${LEVELS}];`)}
${lines(SCALARS, (s) => `    signal input ${s};`)}

    component c = SaleSettle(${LEVELS});
    for (var i = 0; i < ${LEVELS}; i++) {
${lines(ARRAYS, (a) => `        c.${a}[i] <== ${a}[i];`)}
    }
${lines(SCALARS, (s) => `    c.${s} <== ${s};`)}
${lines(PUBLICS, (p, i) => `    c.${p} === pub[${i}];`)}
}

component main {public [pub]} = SaleSettleCheck();
`;
}

export function outputs(built, w) {
  return Object.fromEntries(PUBLICS.map((p) => [p, signal(built, w, p)]));
}

export async function accepts(built, input) {
  return outputs(built, await witness(built, input));
}
