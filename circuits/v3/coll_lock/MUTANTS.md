# coll_lock short mutant list (Z1, padded per coordinator ruling Q1)

Run: `node circuits/v3/joinsplit/mutants.run.mjs coll_lock --only <ids>` (ids below; edits and checks are in `mutants.mjs` / `mutants.checks.mjs`). Each line: id | file | anchor -> replacement | expected result.

- `hout-change-unbound` | coll_lock/coll_lock.circom | anchor "ho.inputs[1] <== change;\n" -> "ho.inputs[1] <== 0;\n" | killed by: any check
- `hout-fee-note-unbound` | coll_lock/coll_lock.circom | anchor "ho.inputs[2] <== fee_note;\n" -> "ho.inputs[2] <== 0;\n" | killed by: any check
- `hout-pad0-unbound` | coll_lock/coll_lock.circom | anchor "ho.inputs[3] <== pad0.out;\n" -> "ho.inputs[3] <== 0;\n" | killed by: any check
- `hout-pad1-unbound` | coll_lock/coll_lock.circom | anchor "ho.inputs[4] <== pad1.out;\n" -> "ho.inputs[4] <== 0;\n" | killed by: any check
- `hout-pad0-pad1-swapped` | coll_lock/coll_lock.circom | anchor "    ho.inputs[3] <== pad0.out;\n    ho.inputs[4] <== pad1.out;\n" -> "    ho.inputs[3] <== pad1.out;\n    ho.inputs[4] <== pad0.out;\n" | killed by: any check
- `hout-arity-4` | coll_lock/coll_lock.circom | anchor "    component ho = Poseidon(5);\n" -> "    component ho = Poseidon(4);\n" ; anchor "    ho.inputs[4] <== pad1.out;\n" -> "" | killed by: any check
- `hout-is-lock` | coll_lock/coll_lock.circom | anchor "hOut <== ho.out;\n" -> "hOut <== lk.out;\n" | killed by: any check
- `pad0-pk-unbound` | coll_lock/coll_lock.circom | anchor "pad0.pk <== padPk0;\n" -> "pad0.pk <== 0;\n" | killed by: any check
- `pad1-pk-is-pad0-pk` | coll_lock/coll_lock.circom | anchor "pad1.pk <== padPk1;\n" -> "pad1.pk <== padPk0;\n" | killed by: any check
- `conservation-off` | coll_lock/coll_lock.circom | anchor "    js.sumIns === amt + cAmt + lane.fee + relayer_fee;\n" -> "" | killed by: refused: change raised by 1 | refused: lock raised by 1 | refused: prover keeps the relayer fee
- `n1-not-public` | coll_lock/coll_lock.circom | anchor "component main {public [root, n0, n1]}" -> "component main {public [root, n0]}" | killed by: probe: 6 public signals
