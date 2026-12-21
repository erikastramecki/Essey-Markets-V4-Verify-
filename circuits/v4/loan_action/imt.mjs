// The book's spent IMT (move/v4/loan/sources/spent_imt.move), rebuilt from the nullifiers of `Acted` events in
// order: what a keeper-read prover needs for the non-membership opening of loan_action act 15.

import { poseidon, tagToField } from "../../v3/ref/z1-domains.mjs";

export const IMT_LEVELS = 32;
const DOM_V4IMT = tagToField("ess4/imt");

export async function spentImt(nullifiers = []) {
  const H = await poseidon();
  const zeros = [0n];
  for (let i = 1; i < IMT_LEVELS; i++) zeros.push(H([zeros[i - 1], zeros[i - 1]]));
  const nodes = new Map();
  const leaves = [{ value: 0n, nextIndex: 0n, nextValue: 0n }];
  const nodeAt = (level, index) => nodes.get(`${level}:${index}`) ?? zeros[level];
  const leafHash = (l) => H([DOM_V4IMT, l.value, l.nextIndex, l.nextValue]);

  const writePath = (index, leaf) => {
    let [node, position] = [leaf, BigInt(index)];
    for (let level = 0; level < IMT_LEVELS; level++) {
      nodes.set(`${level}:${position}`, node);
      const sibling = nodeAt(level, position ^ 1n);
      node = position % 2n === 0n ? H([node, sibling]) : H([sibling, node]);
      position /= 2n;
    }
    return node;
  };

  const lowOf = (x) => {
    let at = 0;
    for (;;) {
      const l = leaves[at];
      if (l.nextValue === 0n || x < l.nextValue) return at;
      at = Number(l.nextIndex);
    }
  };

  let root = writePath(0, leafHash(leaves[0]));

  const insert = (x) => {
    const low = lowOf(x);
    const old = leaves[low];
    if (!(old.value < x)) throw new Error(`nullifier ${x} is already in the IMT`);
    const n = BigInt(leaves.length);
    leaves[low] = { value: old.value, nextIndex: n, nextValue: x };
    writePath(low, leafHash(leaves[low]));
    leaves.push({ value: x, nextIndex: old.nextIndex, nextValue: old.nextValue });
    root = writePath(leaves.length - 1, leafHash(leaves[leaves.length - 1]));
    return low;
  };

  /** loan_action's act-15 inputs for the leaf at `low`, by default the gap of `x`; refused when `x` is in the set. */
  const opening = (x, low = lowOf(x)) => {
    const l = leaves[low];
    const path = [];
    let position = BigInt(low);
    for (let level = 0; level < IMT_LEVELS; level++) {
      path.push(nodeAt(level, position ^ 1n));
      position /= 2n;
    }
    return {
      imtRoot: root,
      imtLowValue: l.value,
      imtLowNextIndex: l.nextIndex,
      imtLowNextValue: l.nextValue,
      imtLowIndex: BigInt(low),
      imtPath: path,
    };
  };

  for (const x of nullifiers) insert(x);
  return { insert, lowOf, opening, root: () => root, leaves: () => leaves.map((l) => ({ ...l })) };
}
