# Z1 LoanRefiSettle short mutant list

Generated from `mutants.mjs` (`mdLine` in `loan_settle/mutants.mjs`); `test/z1-c1-mutants.test.mjs` fails if the
two differ. Run one per unit: `node circuits/v3/joinsplit/mutants.run.mjs loan_refi --only <id>`. The checks are in
`mutants.checks.mjs`.

- round-zero-allowed: `roundZ.out === 0;` -> (deleted); killed by refused: round 0
- tree-root-off: `tree.root === root;` -> (deleted); killed by refused: the lock is not in the tree
- enc-point-free: `b === blindH.out;` -> (deleted); killed by refused: the borrower's own enc point under the lender's lock
- path-index-zero: `tree.pathIndices <== lockIndex;` -> `tree.pathIndices <== 0;`; killed by any check
- lock-round-0: `lf.inputs[2] <== round;` -> `lf.inputs[2] <== 0;`; killed by refused: a round-0 lock of the same loan
- lock-amount-is-collateral: `lock.amount <== principal;` -> `lock.amount <== collAmt;`; killed by any check
- lock-unlock-zero: `lock.unlock_s <== unlock_s;` -> `lock.unlock_s <== 0;`; killed by any check
- nlock-is-the-leaf: `nLock <== lock.N;` -> `nLock <== lock.lock;`; killed by any check
- rate-not-posted: `intr.rate_bps <== max_rate_bps;` -> `intr.rate_bps <== 0;`; killed by any check
- terms-owed-maturity-swapped: `terms.owed <== intr.owed; / terms.maturity_s <== maturity;` -> `terms.owed <== maturity; / terms.maturity_s <== intr.owed;`; killed by any check
- old-terms-owed-maturity-swapped: `termsOld.owed <== owedOld; / termsOld.maturity_s <== maturityOld;` -> `termsOld.owed <== maturityOld; / termsOld.maturity_s <== owedOld;`; killed by any check
- old-terms-lender-is-new: `termsOld.lenderPk <== lenderPkOld;` -> `termsOld.lenderPk <== lenderPk;`; killed by any check
- base-free: `base === principal;` -> (deleted); killed by refused: base 10 F for a principal under 10 F
- fee-off: `lane.on <== 1;` -> `lane.on <== 0;`; killed by fixture: flat_fee
- rest-keeps-the-fee: `signal paySum <== owedOld + lane.fee;` -> `signal paySum <== owedOld;`; killed by fixture: flat_fee
- payoff-amount-zero: `payNote.amount <== owedOld;` -> `payNote.amount <== 0;`; killed by any check
- ltv-off: `ltv.over === 0;` -> (deleted); killed by refused: one unit over the LTV line
- ltv-on-principal: `ltv.owed <== intr.owed;` -> `ltv.owed <== principal;`; killed by refused: owed over the line, principal under it
- old-price-digest-constant: `hold.inputs[3] <== priceH.out;` -> `hold.inputs[3] <== 0;`; killed by any check
- pad-pk-zero: `pad.pk <== padPk;` -> `pad.pk <== 0;`; killed by any check
- hout-payoff-is-pad: `ho.inputs[4] <== payNote.out;` -> `ho.inputs[4] <== pad.out;`; killed by any check
- dummy-seed-zero: `dummy.seed <== dummySeed;` -> `dummy.seed <== 0;`; killed by any check
- relayer-fee-free: `relayer_fee === 0;` -> (deleted); killed by refused: relayer_fee 7
- fee-flat-cap-off (lib/fee_flat.circom): `feeCap.out === 1;` -> (deleted); killed by refused: principal one unit under 10 F
- fee-flat-fee-is-q (lib/fee_flat.circom): `fee <== live * fee_min;` -> `fee <== live * q;`; killed by fixture: flat_fee
