# Z1 LoanSettle short mutant list

Generated from `mutants.mjs` (`mdLine`); `test/z1-c1-mutants.test.mjs` fails if the two differ. Run one per unit:
`node circuits/v3/joinsplit/mutants.run.mjs loan_settle --only <id>`. The checks are in `mutants.checks.mjs`.

- tree-root-off: `tree.root === root;` -> (deleted); killed by refused: the lock is not in the tree
- enc-point-free: `b === blindH.out;` -> (deleted); killed by refused: the borrower's own enc point under the lender's lock
- path-index-zero: `tree.pathIndices <== lockIndex;` -> `tree.pathIndices <== 0;`; killed by any check
- lock-round-1: `lf.inputs[2] <== 0;` -> `lf.inputs[2] <== 1;`; killed by refused: a round-1 lock of the same loan
- lock-field-is-loan-key: `lock.field <== lf.out;` -> `lock.field <== loanKey;`; killed by any check
- lock-amount-is-collateral: `lock.amount <== principal;` -> `lock.amount <== collAmt;`; killed by any check
- lock-unlock-zero: `lock.unlock_s <== unlock_s;` -> `lock.unlock_s <== 0;`; killed by any check
- nlock-is-the-leaf: `nLock <== lock.N;` -> `nLock <== lock.lock;`; killed by any check
- rate-not-posted: `intr.rate_bps <== max_rate_bps;` -> `intr.rate_bps <== 0;`; killed by any check
- terms-owed-maturity-swapped: `terms.owed <== intr.owed; / terms.maturity_s <== maturity;` -> `terms.owed <== maturity; / terms.maturity_s <== intr.owed;`; killed by any check
- terms-rate-zero: `terms.rate_bps <== max_rate_bps;` -> `terms.rate_bps <== 0;`; killed by any check
- base-free: `base === principal;` -> (deleted); killed by refused: base 10 F for a principal under 10 F
- fee-off: `lane.on <== 1;` -> `lane.on <== 0;`; killed by fixture: flat_fee
- net-keeps-the-fee: `signal net <== principal - lane.fee;` -> `signal net <== principal;`; killed by fixture: flat_fee
- ltv-off: `ltv.over === 0;` -> (deleted); killed by refused: one unit over the LTV line
- ltv-on-principal: `ltv.owed <== intr.owed;` -> `ltv.owed <== principal;`; killed by refused: owed over the line, principal under it
- ctx-price-digest-constant: `hc.inputs[8] <== priceH.out;` -> `hc.inputs[8] <== 0;`; killed by any check
- pad0-pk-zero: `pad0.pk <== padPk0;` -> `pad0.pk <== 0;`; killed by any check
- hout-pad1-is-pad0: `ho.inputs[5] <== pad1.out;` -> `ho.inputs[5] <== pad0.out;`; killed by any check
- dummy-seed-zero: `dummy.seed <== dummySeed;` -> `dummy.seed <== 0;`; killed by any check
- relayer-fee-free: `relayer_fee === 0;` -> (deleted); killed by refused: relayer_fee 7
- fee-flat-cap-off (lib/fee_flat.circom): `feeCap.out === 1;` -> (deleted); killed by refused: principal one unit under 10 F
- fee-flat-fee-is-q (lib/fee_flat.circom): `fee <== live * fee_min;` -> `fee <== live * q;`; killed by fixture: flat_fee
