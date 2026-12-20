# reclaim_coll short mutant list (Z1, uniform 2 nullifiers / 4 leaves)

Run: `node circuits/v3/joinsplit/mutants.run.mjs reclaim_coll --only <ids>` (ids below; edits and checks are in `mutants.mjs` / `mutants.checks.mjs`). Each line: id | file | anchor -> replacement | expected result.

- `dummy-seed-unbound` | reclaim_coll/reclaim_coll.circom | anchor "    dn.seed <== dummySeed;\n" -> "    dn.seed <== 0;\n" | killed by: any check
- `dummy-is-seed` | reclaim_coll/reclaim_coll.circom | anchor "    nDummy <== dn.out;\n" -> "    nDummy <== dummySeed;\n" | killed by: accepted: other pads and dummy seed
- `dummy-is-null` | reclaim_coll/reclaim_coll.circom | anchor "    nDummy <== dn.out;\n" -> "    nDummy <== n.out;\n" | killed by: any check
- `hout-1-unbound` | reclaim_coll/reclaim_coll.circom | anchor "    ho.inputs[1] <== outN.out;\n" -> "    ho.inputs[1] <== 0;\n" | killed by: any check
- `hout-2-unbound` | reclaim_coll/reclaim_coll.circom | anchor "    ho.inputs[2] <== lane.fee_note;\n" -> "    ho.inputs[2] <== 0;\n" | killed by: any check
- `hout-3-unbound` | reclaim_coll/reclaim_coll.circom | anchor "    ho.inputs[3] <== pad0.out;\n" -> "    ho.inputs[3] <== 0;\n" | killed by: any check
- `hout-4-unbound` | reclaim_coll/reclaim_coll.circom | anchor "    ho.inputs[4] <== pad1.out;\n" -> "    ho.inputs[4] <== 0;\n" | killed by: any check
- `hout-3-4-swapped` | reclaim_coll/reclaim_coll.circom | anchor "    ho.inputs[3] <== pad0.out;\n    ho.inputs[4] <== pad1.out;\n" -> "    ho.inputs[3] <== pad1.out;\n    ho.inputs[4] <== pad0.out;\n" | killed by: any check
- `hout-arity-4` | reclaim_coll/reclaim_coll.circom | anchor "    component ho = Poseidon(5);\n" -> "    component ho = Poseidon(4);\n" ; anchor "    ho.inputs[4] <== pad1.out;\n" -> "" | killed by: any check
- `pad0-pk-unbound` | reclaim_coll/reclaim_coll.circom | anchor "    pad0.pk <== padPk0;\n" -> "    pad0.pk <== 0;\n" | killed by: any check
- `pad1-pk-is-pad0-pk` | reclaim_coll/reclaim_coll.circom | anchor "    pad1.pk <== padPk1;\n" -> "    pad1.pk <== padPk0;\n" | killed by: any check
- `hctx-8-unbound` | reclaim_coll/reclaim_coll.circom | anchor "    hc.inputs[8] <== encHash;\n" -> "    hc.inputs[8] <== 0;\n" | killed by: any check
- `pad-amount-one` | lib/pad.circom | anchor "    h.inputs[0] <== 0;\n" -> "    h.inputs[0] <== 1;\n" | killed by: any check
- `dummy-domain-unbound` | lib/pad.circom | anchor "    h.inputs[0] <== DOM_DUMMY();\n" -> "    h.inputs[0] <== 0;\n" | killed by: any check
