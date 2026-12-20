# health: Z1 short mutant list

One mutant per row. Paths are relative to `circuits/v3/`. Each anchor matches its file exactly once; `\n` in an anchor is a newline. Kill = the named test turns red with the mutant applied.

| Id | File | Anchor | Replacement | Breaks | Killed by |
|---|---|---|---|---|---|
| Z1H-01 | health/health.circom | `    lane.base <== 0;` | `    lane.base <== seize;` | seizures pay fee 0 (scope D7) | test/b10-health.test.mjs "Z1 D7: every mode pays fee 0 under any config, and fee plus keeper still fits the bonus" |
| Z1H-02 | health/health.circom | `    s3 * (hRest - rest.out) === 0;` | `` | TOPUP opens hRest (scope §9) | test/b10-health.test.mjs "Z1 D18: outside TOPUP the hidden terms fields take garbage; TOPUP opens hRest" |
| Z1H-03 | lib/terms2.circom | `    h.inputs[1] <== owed;\n    h.inputs[2] <== maturity_s;` | `    h.inputs[1] <== maturity_s;\n    h.inputs[2] <== owed;` | the outer terms hash order (scope §9) | test/b11-health.test.mjs "stored fixtures: one valid case per mode, equal in the circuit, the reference and circomlibjs" |
| Z1H-04 | health/health.circom | `    out1.pk <== seizing * (borrowerPk - padPk1) + padPk1;` | `    out1.pk <== seizing * borrowerPk;` | no constant leaf: out1 is a pad outside a seizure (UNIFORM-SHAPE) | test/b10-health.test.mjs "Z1 UNIFORM-SHAPE: outside a seizure out1 and out2 are zero notes under the prover's pad keys" |
| Z1H-05 | health/health.circom | `    out2.pk <== keeperPk;` | `    out2.pk <== seizing * keeperPk;` | no constant leaf: out2 is a pad outside a seizure (UNIFORM-SHAPE) | test/b10-health.test.mjs "Z1 UNIFORM-SHAPE: outside a seizure out1 and out2 are zero notes under the prover's pad keys" |
| Z1H-06 | health/health.circom | `    hd.inputs[6] <== dummy0.out;` | `    hd.inputs[6] <== 0;` | the first dummy nullifier is bound in hD | test/b10-health.test.mjs "Z1 UNIFORM-SHAPE: two dummy nullifiers fold into hD and move with their seeds" |
| Z1H-07 | health/health.circom | `    hd.inputs[7] <== dummy1.out;` | `    hd.inputs[7] <== dummy0.out;` | the second dummy nullifier is its own | test/b10-health.test.mjs "Z1 UNIFORM-SHAPE: two dummy nullifiers fold into hD and move with their seeds" |
| Z1H-08 | health/health.circom | `    hs.inputs[8] <== hp.out;` | `    hs.inputs[8] <== 0;` | hS binds the market and time row hP (scope D4) | test/b11-health.test.mjs "stored fixtures: one valid case per mode, equal in the circuit, the reference and circomlibjs" |
| Z1H-09 | health/health.circom | `    s3 * (168700 * encX2 + encY2 - 1 - 168696 * encXY) === 0;` | `` | EQUIVALENT: in TOPUP `lnd.pubX/pubY` are the lender point and lib/ecdh_blind.circom:42-44 BabyCheck refuses it off the curve | none (equivalent; see the report) |
