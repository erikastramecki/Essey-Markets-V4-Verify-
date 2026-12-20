# Picus verdicts (generated from verdicts/*.json)

Each cell: result, wall, peak memory (cgroup memory.peak, sampled each second). cvc5 `--timeout 5000` unless a
solver is named. A `safe` on the z3 rung is not accepted (GLUE.md 4a). Caps: pieces per run-pieces.sh tier
(A 600 s, cut 1,800 s, B 3,600 s), new wrappers 3,600 s or 600 s, escalations 3,600 s; js4c and loan_action whole
86,400 s; the four cvc5 60000 ms curve escalations 14,400 s; `feelane_cut` 7,200 s; R2 fault ladder 1,800 s per rung. `timeout` means the run reached its wall cap
(`run-picus-new.sh:30`); the `oom` label (`:38`) is for a container that died of OOM by itself. Five rows below ran to
the cap with `oom=true`, Docker's flag for any OOM kill inside the container (`:34`): their cvc5 query processes were
OOM-killed at the container memory cap, so the queries did not get their 60 s; each row cites its `.log:1`.

Server logs for the Dec 15 rows (the build server, under `/root/p5/`): js4c `vw2/js4c.default.log:1`,
`logs/whole2.js4c.out:1`; loan_action `vw2/loan_action.default.log:1`, `logs/whole2.loan_action.out:1`; cvc5 60000 ms
escalations `logs/reviewA.out:3-4` (babypbk, segmul148), `logs/reviewB.out:1-2` (escmulsafe253, segmul105);
`feelane_cut` strong `logs/reviewB.out:3`; R2 faults `fr-note-amount-free`, `mem-commit-secret-free` `logs/splitA.out:27-28`
(cvc5 5 s rung only) and `vs/fault-{fr_owner,mem_cred}-*.json` (the cvc5 60 s and z3 5 s rungs).

## Whole circuits

| Circuit | r1cs (O0) sha256 | default | strong |
|---|---|---|---|
| membership_v4 | `968a2fa41e7a9c9d…` | safe, 5 s, 319 MB | timeout, 21602 s, 5222 MB |
| deposit | `9446df503bacd497…` | timeout, 21601 s, 4969 MB | not run |
| funds_read | `b7d961c4bd7ddf75…` | safe, 9 s, 294 MB | unknown, 12 s, 414 MB |
| js4 | `105a78ce33c8ae37…` | timeout, 21601 s, 6460 MB | not run |
| js4c | `771b02b45646cb72…` | timeout, 86401 s, 5788 MB | not run |
| loan_action | `c70fe13d8e6ccd1e…` | timeout, 86402 s, 12288 MB | not run |

## Pieces

| Piece | r1cs sha256 | default | strong |
|---|---|---|---|
| babyadd | `4efb7cc0a3c3d4a7…` | unknown, 13 s, 251 MB<br>unknown (cvc5 60000 ms), 125 s, 251 MB<br>safe (z3 5000 ms), 5 s, 285 MB | unknown, 13 s, 252 MB |
| babydbl | `a8bffef7155d7f2e…` | safe, 3 s, 180 MB | safe, 3 s, 180 MB |
| babypbk | `48be988c79dec0e6…` | timeout, 3601 s, 1598 MB<br>timeout (cvc5 60000 ms), 14401 s, 5120 MB, ran to the wall cap; cvc5 query processes OOM-killed at the 5 GiB container cap (oom=true, peak = limit; `vb/babypbk.default.cvc5.60000.log:1`) | timeout, 3601 s, 1535 MB |
| bitmulsafe | `9007497564fb17eb…` | unknown, 163 s, 319 MB<br>unknown (cvc5 60000 ms), 1927 s, 641 MB<br>safe (z3 5000 ms), 7 s, 272 MB | unknown, 163 s, 318 MB |
| bool | `305bcd4543dc1446…` | safe, 2 s, 181 MB | safe, 2 s, 206 MB |
| bps10k | `40c23626bdc9a86d…` | safe, 2 s, 180 MB | safe, 2 s, 180 MB |
| capct | `4d062f2ef91e14fa…` | safe, 2 s, 246 MB | safe, 3 s, 246 MB |
| capid | `2d6199dc21aa3a83…` | safe, 2 s, 247 MB | safe, 3 s, 225 MB |
| capnul | `3fe3de18de40d62a…` | safe, 2 s, 232 MB | safe, 2 s, 246 MB |
| capparams | `ec872d48dab669a5…` | safe, 2 s, 245 MB | safe, 2 s, 245 MB |
| capstate | `ac15542e3887a56f…` | safe, 3 s, 246 MB | safe, 3 s, 202 MB |
| capstep | `f5d49d784960d53f…` | unknown, 28 s, 521 MB<br>safe (cvc5 60000 ms), 20 s, 379 MB | unknown, 12 s, 518 MB |
| collfor | `d34e72d7423e2061…` | safe, 2 s, 246 MB | timeout, 601 s, 754 MB |
| colllock | `9833918b168e7e4c…` | safe, 2 s, 246 MB | safe, 2 s, 200 MB |
| colllockv4 | `9833918b168e7e4c…` | safe, 2 s, 181 MB | safe, 2 s, 245 MB |
| deadline | `f07ba0e0985a2a40…` | safe, 2 s, 245 MB | safe, 2 s, 245 MB |
| divrem64 | `4db179410e7bc4db…` | safe, 2 s, 181 MB | unknown, 7 s, 430 MB |
| divrem80 | `b2ac91361b234858…` | safe, 3 s, 207 MB | unknown, 7 s, 450 MB |
| divrem96 | `263269ee3b709361…` | safe, 3 s, 182 MB | unknown, 7 s, 599 MB |
| dummynull | `efda71ef8a6a8a33…` | safe, 2 s, 246 MB | safe, 2 s, 246 MB |
| e2m | `7706014099d87e6e…` | unsafe, 2 s, 181 MB | unsafe, 2 s, 180 MB |
| ecdh | `68993e64dc2f88ac…` | timeout, 3602 s, 1496 MB | timeout, 3602 s, 1502 MB |
| ecdh_cut | `84ed1612f784e080…` | safe, 2 s, 180 MB | unknown, 1109 s, 975 MB |
| escmulsafe253 | `038ccca2a78dfbd2…` | timeout, 3601 s, 1524 MB<br>timeout (cvc5 60000 ms), 14401 s, 5120 MB, ran to the wall cap; cvc5 query processes OOM-killed at the 5 GiB container cap (oom=true, peak = limit; `vb/escmulsafe253.default.cvc5.60000.log:1`) | timeout, 3602 s, 1747 MB |
| feeflat | `78925efdb5d332d6…` | timeout, 3602 s, 1907 MB | timeout, 3601 s, 1807 MB |
| feeflat_cut | `19f09b7d3bfd8dca…` | timeout, 1801 s, 3583 MB | timeout, 1800 s, 3551 MB |
| feelane | `a1a0a01d8c547891…` | timeout, 3601 s, 3139 MB | timeout, 3601 s, 3252 MB |
| feelane_cut | `0db9fff549332fb4…` | error, 5687 s, 3307 MB | unknown, 5868 s, 4239 MB |
| forceeq | `fefc1e3856fd27c8…` | safe, 4 s, 246 MB | unsafe, 4 s, 247 MB |
| fr_bind | `09cfb313be98ed02…` | safe, 5 s, 246 MB | safe, 5 s, 246 MB |
| fr_commit | `cbfc887b4636a457…` | safe, 4 s, 246 MB | safe, 5 s, 249 MB |
| fr_floor | `182f521cdc395461…` | safe, 4 s, 246 MB | safe, 4 s, 245 MB |
| fr_nonzero | `90ed869851fc79e5…` | safe, 6 s, 225 MB | unsafe, 6 s, 246 MB |
| fr_owner | `d1a7284cb79b0524…` | safe, 7 s, 270 MB | safe, 7 s, 277 MB |
| interest | `3700955a9e62a114…` | safe, 2 s, 246 MB | unknown, 12 s, 694 MB |
| isequal | `5260927be4fde0eb…` | safe, 2 s, 246 MB | unsafe, 3 s, 181 MB |
| iszero | `62747d89ea5867a9…` | safe, 2 s, 245 MB | unsafe, 2 s, 246 MB<br>unsafe, 5 s, 246 MB |
| joinsplit2 | `9905a6e50773f08d…` | safe, 5 s, 352 MB | unknown, 34 s, 760 MB |
| joinsplitc | `d501f21c3874b0e7…` | safe, 5 s, 350 MB | unknown, 35 s, 666 MB |
| le64 | `5ef00d30f093008e…` | safe, 2 s, 246 MB | safe, 2 s, 245 MB |
| le65 | `21090e8119d578e7…` | safe, 3 s, 246 MB | safe, 3 s, 246 MB |
| lock5 | `743251bb74e8287a…` | safe, 3 s, 230 MB | safe, 2 s, 247 MB |
| lockv4 | `bdf7188a5f5e545a…` | safe, 2 s, 245 MB | safe, 2 s, 246 MB |
| lt14 | `b0e38c0ab7305f2b…` | safe, 3 s, 246 MB | safe, 2 s, 246 MB |
| lt64 | `1640b1168f9000aa…` | safe, 3 s, 221 MB | safe, 2 s, 246 MB |
| m2e | `e254e13679c984f0…` | unsafe, 3 s, 180 MB | unsafe, 3 s, 185 MB |
| maddsafe | `adf944f68ebb16e7…` | unsafe, 4 s, 254 MB | unsafe, 2 s, 187 MB |
| mdouble | `1739c736f274d6b3…` | unsafe, 2 s, 180 MB | unsafe, 2 s, 181 MB |
| mem_cred | `91afac83210f551d…` | safe, 5 s, 249 MB | safe, 5 s, 248 MB |
| mem_ctx | `0462348aca282b49…` | safe, 5 s, 249 MB | safe, 4 s, 246 MB |
| mem_domrange | `d218801d3ad873de…` | safe, 5 s, 224 MB | safe, 4 s, 246 MB |
| mem_domset | `6d01b635af27e4ef…` | safe, 4 s, 233 MB | unsafe, 5 s, 250 MB |
| mem_expiry | `d4831d2da39b64ce…` | safe, 5 s, 248 MB | safe, 5 s, 247 MB |
| mem_sig | `c3f54d1b406aa1fa…` | safe, 9 s, 310 MB | timeout, 3601 s, 1559 MB |
| mem_tag | `1d657f49d21ee147…` | safe, 5 s, 250 MB | safe, 5 s, 249 MB |
| merkle20 | `9b17733fb33206d3…` | safe, 3 s, 266 MB | safe, 3 s, 266 MB |
| min184 | `891a6600df11c27c…` | safe, 3 s, 246 MB | safe, 2 s, 246 MB |
| mux2safe | `31ccedf3af31deac…` | safe, 2 s, 246 MB | safe, 2 s, 181 MB |
| n2b253 | `a44e8894ffe19595…` | safe, 2 s, 247 MB | safe, 2 s, 246 MB |
| n2b32 | `1bd64990bca65411…` | safe, 2 s, 246 MB | safe, 2 s, 247 MB |
| n2b55 | `cb74c44dac8a5ec2…` | safe, 2 s, 246 MB | safe, 2 s, 245 MB |
| note | `bd97bc7001bb155a…` | safe, 2 s, 246 MB | safe, 2 s, 245 MB |
| notepk | `1bdad364cab0763e…` | safe, 2 s, 246 MB | safe, 2 s, 246 MB |
| notidentity | `a67d7464c696ff51…` | safe, 2 s, 180 MB | unsafe, 2 s, 180 MB |
| outblind0 | `11fbbb88d16026ac…` | safe, 2 s, 246 MB | safe, 2 s, 246 MB |
| outblind1 | `31a655993db4ae5f…` | safe, 3 s, 237 MB | safe, 2 s, 246 MB |
| overline | `cf187cdcd86a0d61…` | safe, 2 s, 247 MB | safe, 2 s, 246 MB |
| padleaf | `e81e0f7c9247e8c3…` | safe, 2 s, 240 MB | safe, 3 s, 246 MB |
| poseidon1 | `513840ae3a8cfdf4…` | safe, 3 s, 180 MB | safe, 3 s, 246 MB |
| poseidon10 | `cebfd24031b99f1f…` | safe, 3 s, 246 MB | safe, 3 s, 180 MB |
| poseidon12 | `c6b619f25e180384…` | safe, 3 s, 245 MB | safe, 2 s, 246 MB |
| poseidon14 | `90c141a8c8beaeb6…` | safe, 2 s, 233 MB | safe, 2 s, 180 MB |
| poseidon16 | `9fe20772288f5e89…` | safe, 2 s, 180 MB | safe, 2 s, 246 MB |
| poseidon2 | `0c4dab783ae51c11…` | safe, 3 s, 180 MB | safe, 3 s, 246 MB |
| poseidon3 | `cc822658a3430b7e…` | safe, 2 s, 180 MB | safe, 2 s, 246 MB |
| poseidon4 | `b1891cfa7cd4bc99…` | safe, 2 s, 246 MB | safe, 2 s, 181 MB |
| poseidon5 | `53ba3f0fbb4f29f6…` | safe, 3 s, 246 MB | safe, 3 s, 180 MB |
| poseidon6 | `cd5c956fc60ac58a…` | safe, 3 s, 180 MB | safe, 3 s, 246 MB |
| poseidon7 | `efdcdb4a6cfcc53f…` | safe, 2 s, 246 MB | safe, 2 s, 246 MB |
| poseidon8 | `3faec81a0d63228f…` | safe, 2 s, 180 MB | safe, 2 s, 180 MB |
| poseidon9 | `d5c99f15c97eebe7…` | safe, 2 s, 180 MB | safe, 2 s, 246 MB |
| poseidonex16 | `830f5b334483adce…` | safe, 2 s, 181 MB | safe, 3 s, 246 MB |
| poseidonex5 | `6aab322953bd4bff…` | safe, 2 s, 246 MB | safe, 3 s, 246 MB |
| pow10_18 | `4a96546216e94429…` | safe, 27 s, 262 MB | unsafe, 28 s, 261 MB |
| pow10_36 | `5f914b6295d4443a…` | unknown, 752 s, 293 MB<br>safe (cvc5 60000 ms), 768 s, 283 MB | unknown, 751 s, 292 MB |
| range32 | `0a2929cdfe6783c1…` | safe, 2 s, 180 MB | safe, 2 s, 211 MB |
| range64 | `438dc4c1ddddb2a1…` | safe, 2 s, 182 MB | safe, 2 s, 187 MB |
| ratesum | `9a93b18a838bb406…` | safe, 2 s, 246 MB | safe, 2 s, 246 MB |
| segmul105 | `8e4380a059e5f05f…` | timeout, 3601 s, 3418 MB<br>timeout (cvc5 60000 ms), 14402 s, 5120 MB, ran to the wall cap; cvc5 query processes OOM-killed at the 5 GiB container cap (oom=true, peak = limit; `vb/segmul105.default.cvc5.60000.log:1`) | timeout, 3601 s, 3395 MB |
| segmul148 | `86700388a2ec45ae…` | timeout, 3601 s, 2434 MB<br>timeout (cvc5 60000 ms), 14401 s, 5120 MB, ran to the wall cap; cvc5 query processes OOM-killed at the 5 GiB container cap (oom=true, peak = limit; `vb/segmul148.default.cvc5.60000.log:1`) | timeout, 3601 s, 2074 MB |
| stcfg | `9aa343efe061a098…` | safe, 2 s, 246 MB | safe, 3 s, 246 MB |
| stcover | `6d6fc9399ec23d82…` | safe, 2 s, 246 MB | safe, 2 s, 246 MB |
| stleaf | `dcaf7f57823c8a72…` | safe, 2 s, 246 MB | safe, 3 s, 226 MB |
| stround | `69a7fdc6391dd82b…` | safe, 2 s, 246 MB | safe, 2 s, 245 MB |
| termsouter | `47ead25693ad7bf0…` | safe, 2 s, 246 MB | safe, 2 s, 181 MB |
| termsrest | `0f0e5ee70959eb10…` | safe, 3 s, 229 MB | safe, 3 s, 246 MB |
| u64 | `eefee68fbee9ef84…` | safe, 2 s, 181 MB | safe, 2 s, 180 MB |
| valueat | `02b955549135570c…` | safe, 2 s, 246 MB | timeout, 602 s, 834 MB |

## Planted faults

| Fault run | file | default | strong | caught |
|---|---|---|---|---|
| fault-capstate-capstate-leaf-free | `v4/lib/cap.circom` | unknown, 11 s, 1480 MB | not run | no |
| fault-capstep-capstep-ok-free | `v4/lib/cap.circom` | unknown, 35 s, 368 MB<br>unknown (cvc5 60000 ms), 257 s, 1228 MB<br>unknown (z3 5000 ms), 35 s, 369 MB | not run | no |
| fault-deposit-dep-hctx-free | `v3/deposit/deposit.circom` | timeout, 3601 s, 2450 MB | not run | no |
| fault-fr_bind-fr-bindlo-free | `v3/funds_read/funds_read.circom` | unsafe, 5 s, 250 MB | not run | yes |
| fault-fr_floor-fr-floor-in-free | `v3/funds_read/funds_read.circom` | unknown, 384 s, 349 MB<br>timeout (cvc5 60000 ms), 1802 s, 1859 MB<br>safe (z3 5000 ms), 12 s, 288 MB | not run | no |
| fault-fr_nonzero-fr-zero-in-free | `v3/funds_read/funds_read.circom` | unsafe, 4 s, 245 MB | not run | yes |
| fault-fr_owner-fr-note-amount-free | `v3/funds_read/funds_read.circom` | timeout, 1801 s, 1489 MB<br>timeout (cvc5 60000 ms), 1801 s, 4096 MB, ran to the wall cap; cvc5 query processes OOM-killed at the 4 GiB container cap (oom=true, peak = limit; `vs/fault-fr_owner-fr-note-amount-free.default.cvc5.60000.log:1`)<br>timeout (z3 5000 ms), 1801 s, 2344 MB | not run | no |
| fault-joinsplit2-js2-sumins-free | `v3/lib/joinsplit.circom` | unknown, 56 s, 600 MB | not run | no |
| fault-joinsplitc-jsc-sumins-free | `v4/lib/joinsplit_c.circom` | unknown, 55 s, 843 MB | not run | no |
| fault-js4-js4-hout-free | `v3/joinsplit/js4.circom` | timeout, 3601 s, 4533 MB | not run | no |
| fault-lockv4-lockv4-null-free | `v4/lib/lock_v4.circom` | unknown, 10 s, 1170 MB | not run | no |
| fault-mem_cred-mem-commit-secret-free | `?` | timeout, 1802 s, 2720 MB<br>timeout (cvc5 60000 ms), 1802 s, 2892 MB<br>timeout (z3 5000 ms), 1802 s, 654 MB | not run | no |
| fault-mem_domset-mem-gap-free | `v4/membership/membership_v4.circom` | unsafe, 5 s, 248 MB | not run | yes |
| fault-mem_domset-mem-keeper-in-free | `v4/membership/membership_v4.circom` | unsafe, 5 s, 239 MB | not run | yes |
| fault-mem_tag-mem-tag-nonce-free | `v4/membership/membership_v4.circom` | timeout, 1801 s, 1205 MB<br>timeout (cvc5 60000 ms), 1802 s, 1289 MB<br>timeout (z3 5000 ms), 1801 s, 560 MB | not run | no |
| fault-membership_v4-mem-commit-secret-free | `v4/membership/membership_v4.circom` | not run | timeout, 3602 s, 2662 MB | no |
| fault-membership_v4-mem-tag-check-off | `v4/membership/membership_v4.circom` | not run | timeout, 3601 s, 3528 MB | no |
| fault-merkle20-merkle-root-free | `v3/lib/merkle.circom` | unknown, 13 s, 363 MB | not run | no |
| fault-min184-min184-sel-free | `v3/lib/value.circom` | unknown, 14 s, 400 MB<br>unknown (cvc5 60000 ms), 124 s, 3229 MB<br>unknown (z3 5000 ms), 14 s, 416 MB | not run | no |
| fault-mux2safe-mux2safe-sel-free | `v3/lib/escalarmul_safe.circom` | unsafe, 4 s, 251 MB | not run | yes |
| fault-note-note-blinding-free | `v3/lib/note.circom` | timeout, 601 s, 742 MB | not run | no |
| fault-note-note-out-free | `v3/lib/note.circom` | unknown, 10 s, 410 MB | not run | no |
| fault-note-note-out-sign | `v3/lib/note.circom` | unknown, 9 s, 405 MB | not run | no |
| fault-range64-range-bind-free | `v3/lib/divrem.circom` | not run | unknown, 331 s, 354 MB<br>timeout (cvc5 60000 ms), 602 s, 1120 MB<br>unsafe (z3 5000 ms), 5 s, 274 MB | yes |
| fault-ratesum-ratesum-ok-free | `v4/lib/health_parts.circom` | unknown, 14 s, 288 MB<br>timeout (cvc5 60000 ms), 121 s, 432 MB<br>unknown (z3 5000 ms), 15 s, 280 MB | not run | no |
| fault-stleaf-stleaf-out-free | `v4/lib/state_v4.circom` | unknown, 11 s, 982 MB | not run | no |
