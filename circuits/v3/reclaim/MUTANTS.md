# Reclaim short mutant list (Z1, the owner's CEREMONY-VPS row: the short list per circuit)

One mutant per row. Each edits a scratch copy: the anchor (exact text, matched once in the file) is replaced by the replacement. The gate is `test/c5-reclaim.test.mjs`; the named test must turn red. An empty replacement deletes the line.

| id | file | anchor | replacement | killed by (c5-reclaim.test.mjs) |
|---|---|---|---|---|
| R1 | reclaim/reclaim.circom | `    lane.on <== early.out;` | `    lane.on <== 0;` | the bond: early pays exactly F, on time pays 0, as the reference says |
| R2 | reclaim/reclaim.circom | `    lane.on <== early.out;` | `    lane.on <== 1;` | the bond: early pays exactly F, on time pays 0, as the reference says |
| R3 | reclaim/reclaim.circom | `    early.in[0] <== now_s;` | `    early.in[0] <== unlock_s;` | the bond: early pays exactly F, on time pays 0, as the reference says |
| R4 | reclaim/reclaim.circom | `    path.root === root;` | `` | a lock not under root, or opened under another field, owner, unlock time or index, has no witness |
| R5 | reclaim/reclaim.circom | `    amount === outAmt + lane.fee + relayer_fee;` | `` | an early reclaim that keeps the bond, or a lock under 10 F leaving early, has no witness |
| R6 | reclaim/reclaim.circom | `    base === amount;` | `` | base must be the lock amount, q and r 0, and the opening must match fee_commit |
| R7 | reclaim/reclaim.circom | `    nowR.in <== now_s;` | `    nowR.in <== 0;` | the relayer fee comes out of the refund; a field-negative fee or an out-of-range now_s has no witness |
| R8 | reclaim/reclaim.circom | `    relayerFeeR.in <== relayer_fee;` | `    relayerFeeR.in <== 0;` | the relayer fee comes out of the refund; a field-negative fee or an out-of-range now_s has no witness |
| R9 | reclaim/reclaim.circom | `    ho.inputs[3] <== pad1.out;` | `    ho.inputs[3] <== 0;` | pads and the dummy move with their seeds as the reference says |
| R10 | reclaim/reclaim.circom | `    nDummy <== dummy.out;` | `    nDummy <== dummySeed;` | public signals are rootOut, N, nDummy, hCtx, hOut in that order and match the reference |
| R11 | reclaim/reclaim.circom | `    hc.inputs[4] <== now_s;` | `    hc.inputs[4] <== 0;` | public signals are rootOut, N, nDummy, hCtx, hOut in that order and match the reference |
| R12 | reclaim/reclaim.circom | `    L.unlock_s <== unlock_s;` | `    L.unlock_s <== now_s;` | a lock not under root, or opened under another field, owner, unlock time or index, has no witness |
| R13 | lib/fee_flat.circom | `    feeCap.out === 1;` | `` | an early reclaim that keeps the bond, or a lock under 10 F leaving early, has no witness |
| R14 | lib/fee_flat.circom | `    live * (fee_max - fee_min) === 0;` | `` | a rate-0 config pays 0 early; a live config that is not flat has no early witness |
| R15 | lib/fee_flat.circom | `    fee <== live * fee_min;` | `    fee <== live * q;` | the bond: early pays exactly F, on time pays 0, as the reference says |

Not a circuit mutant: the clock check on `now_s` (scope §10, "drop the clock check") is Move's, in `reclaim::reclaim` (freeze D21); lane L owns its mutation.
