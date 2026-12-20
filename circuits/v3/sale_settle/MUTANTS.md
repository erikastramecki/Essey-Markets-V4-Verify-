# SaleSettle short mutant list (Z1, the owner's CEREMONY-VPS row: the short list per circuit)

One mutant per row. Each edits a scratch copy: the anchor (exact text, matched once in the file) is replaced by the replacement. The gate is `test/c4-sale-settle.test.mjs`; the named test must turn red. An empty replacement deletes the line.

| id | file | anchor | replacement | killed by (c4-sale-settle.test.mjs) |
|---|---|---|---|---|
| S1 | sale_settle/sale_settle.circom | `    path.root === root;` | `` | a bid lock not under root, of another room, owner, unlock time or index has no witness |
| S2 | sale_settle/sale_settle.circom | `    lane.on <== 1;` | `    lane.on <== 0;` | the flat fee: F at three prices, 0 under a rate-0 config, matching the reference |
| S3 | sale_settle/sale_settle.circom | `    base === price;` | `` | a price under 10 F has no witness, also with base lifted to 10 F |
| S4 | sale_settle/sale_settle.circom | `    sellerOut.amount <== price - lane.fee;` | `    sellerOut.amount <== price;` | the flat fee: F at three prices, 0 under a rate-0 config, matching the reference |
| S5 | sale_settle/sale_settle.circom | `    changeNote.amount <== amount_w - price;` | `    changeNote.amount <== amount_w;` | the committed fixtures are the reference's cases, and the circuit reproduces each |
| S6 | sale_settle/sale_settle.circom | `    changeNote.pk <== ownerPk_w;` | `    changeNote.pk <== sellerPk;` | the committed fixtures are the reference's cases, and the circuit reproduces each |
| S7 | sale_settle/sale_settle.circom | `    relayer_fee === 0;` | `` | relayer_fee is fixed to 0 |
| S8 | sale_settle/sale_settle.circom | `    ho.inputs[4] <== pad.out;` | `    ho.inputs[4] <== 0;` | pads and dummies move with their seeds as the reference says; no leaf is Poseidon3(0, 0, 0) |
| S9 | sale_settle/sale_settle.circom | `    nDummy <== dummy.out;` | `    nDummy <== dummySeed;` | the committed fixtures are the reference's cases, and the circuit reproduces each |
| S10 | sale_settle/sale_settle.circom | `    hc.inputs[1] <== posted.out;` | `    hc.inputs[1] <== 0;` | the committed fixtures are the reference's cases, and the circuit reproduces each |
| S11 | sale_settle/sale_settle.circom | `    claimW.inputs[1] <== ownerPk_w;` | `    claimW.inputs[1] <== sellerPk;` | the committed fixtures are the reference's cases, and the circuit reproduces each |
| S12 | sale_settle/sale_settle.circom | `    nLock <== W.N;` | `    nLock <== W.lock;` | the committed fixtures are the reference's cases, and the circuit reproduces each |
| S13 | sale_settle/sale_settle.circom | `    W.unlock_s <== unlock_w;` | `    W.unlock_s <== 0;` | the committed fixtures are the reference's cases, and the circuit reproduces each |
| S14 | lib/fee_flat.circom | `    fee <== live * fee_min;` | `    fee <== live * q;` | the flat fee: F at three prices, 0 under a rate-0 config, matching the reference |
| S15 | lib/fee_flat.circom | `    feeCap.out === 1;` | `` | a price under 10 F has no witness, also with base lifted to 10 F |
| S16 | lib/note.circom | `    amt.in <== amount;` | `    amt.in <== 0;` | a bid that does not cover the price has no witness; an exact cover settles with a zero change |
