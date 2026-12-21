# X-batch3: rented-server batch 3 (V4 (W)-completion, l certificate, Picus 6 h closure)

All numbers MEASURED from files in this folder unless marked. Interim copy of out/ (taken 12:04Z): `interim/out/`
(from `interim2.tgz`). Final copy lands as `out.tgz` + `constraints.tgz` + `drive.final.log` via the collector
(`collect-and-destroy.sh`, log `collect.log`).

## Server
- Rented the build server (8 dedicated vCPU, 32 GB), Ubuntu 24.04.5,
  created 2026-12-05T09:55:42Z (`create.json`). A larger dedicated type was refused by the API: `resource_limit_exceeded`,
  `dedicated core limit exceeded` (first create call). Price from /v1/server_types + /v1/pricing (currency USD):
  the build server $0.266/h, primary IPv4 $0.001/h (the larger type would have been $0.528/h).
- Destroy: systemd timers on this box run `collect-and-destroy.sh` at 22:30Z and 23:30Z (copy results, DELETE,
  poll GET for 404, list servers into collect.log, write DESTROYED); watchdog at 2026-12-06T01:55Z copies an interim
  tar and deletes regardless.

## Shipped
`git archive` of circuits/ only, V4A `git write-tree` a490b9c4…, staged diff sha256 efccbe2e… (confirmed), 336 files,
b3src.tgz sha256 2e926593…8e7763 (server sha matched). Plus driver scripts in ship/. Secret scans: `ship.txt`.

## Job 1 (RUNBOOK X-v4done)
| Item | Result |
|---|---|
| compile | total **153,810** (cap 262,144, 586/1000); vs (W) 152,293: **+1,517** (non-linear 91,592, +480; linear 62,218, +1,037). Runbook Estimate +485..+810: non-linear matches (+483 est.), linear above. Wires 151,724; 1,026 template instances; 12.8 s, 3.02 GB RSS |
| enc hash | 194 (unchanged) |
| inputs / witnesses | 17 / 17 OK incl. fault |
| negatives | 23/23 `refused at` the runbook line, incl. N22 :919, N23 :919, N24 :419; 0 PASS, 0 wrong line |
| range64 | `expiry=2^64 refused in template Num2Bits_0 line: 38`; `horizon=expiry refused in template Range64Lane_3 line: 21`; `expiry=horizon+1 accepted`. Lane 198 constraints. (First run failed: batch.sh range64 has no mkdir for build/r64, `invalid output path`; re-run after mkdir) |
| prove | dev key setup 21.2 s, contribute 16.1 s; 17/17 `OK!`; 41 proof walls 4.39–4.51 s |
| crosscheck | `0 mismatches over 119 values`, exit=0 |
| N21 | exactly `hCtx=MISMATCH`, all else ok |
| mutants | S1: N17, N18 `PASS (accepted)`; N2 `refused at :549, WANT :214` (same known deviation as last run). S3: exactly settle + refi_settle hDel MISMATCH, `2 mismatches over 119 values`, exit=1 |
| item 14 proxy | 153,810 → 154,415 (+605) |
| refi baseline | 69,775 |
| V4B | range64_lane.circom:12-21 = V4B membership_v4.circom:156-167, 9/9 lines (local, ship.txt). V4B's own circuit not run: only V4A circuits may ship |
| three-way inputs | la.public.<17 actions>.json in out/ (for `gen-move-kat.mjs --want-from`), la.inputs.sha256 (20 files); inputs/ in final out.tgz |

Picus job-1 tiers (anchored extractor `^The circuit is (properly constrained|underconstrained)|^Cannot determine`):
112 jobs: 91 properly constrained, 10 underconstrained, 7 cannot determine, 4 TIMEOUT (valueat/collfor strong 600 s,
feeflat_cut both 1,800 s), 0 OOM. Verdict identical to X-v4wrun/verdicts.rederived.tsv on all 110 shared jobs;
new poseidonex5 (1,372 constraints) properly constrained in both modes. `verdicts.job1.normalized.tsv`.

## Job 2 (l certificate)
l = 2736030358979909402780800718157159386076813972158567259200215660948447373041 = 21888242871839275222246405745257275088614511777268538073601725287587578984328 / 8 (remainder 0),
equal to SUBGROUP_L in origin/main 1dbf5421 packages/sdk-v3/src/v3/eph.ts:4.
- Generator: PARI/GP 2.15.4 (pari-gp 2.15.4-2.1build1) `primecert` (ECPP, 6 steps, final q 1548029660943649357,
  61 bits); exported `primecertexport(c,0)` (l.primecert.txt) and `(c,1)` Primo format (l.primo.cert);
  PARI `primecertisvalid` 1 (same implementation, not counted as independent).
- Independent check 1: Math::Prime::Util 0.73 (+ ::GMP 0.52) `verify_prime`: **VALID** on l.mpu.cert. MPU 0.73
  refuses Primo input (`Unknown certificate type: PRIMO`, PrimalityProving.pm verify_cert accepts only `[MPU - …]`),
  so the PARI steps were restated in MPU ECPP format (B from the point, M = N+1−t, Q = M/s) by prime2.sh.
- Independent check 2: verify_ecpp.py (self-written for this batch, no PARI/MPU code): VALID.
- Negatives (a4+1 in step 1): MPU INVALID on l.mpu.bad.cert (prime2.sh), verify_ecpp INVALID (`[q][s]P != O`), PARI 0.
  The batch also ran MPU on a Primo-format negative; its generator wrote 0 bytes (it parsed `$` hex, PARI writes
  `0x`), so that INVALID line and the empty `l.primo.bad.cert` were removed on Dec 16 (`prime.sh`, `negatives.out`).
- Files: interim/out/prime/ (cert.sha256: l.primecert.gp `267f338a4ef82c4c75191a07955bccc28e09b05c4f2243dd4fb65bddb251ee6e`, l.primecert.txt `fa53f837986d760fbe7b3704ba584c62b1826db16f9020a2093d68022616385f`, l.primo.cert `288fca9d5bbd2e7f71c5585216c949b6e804c2aa2630e5be2aabe4e208049c84`).

## Job 3 (Picus 6 h closure)
Started 10:07:51Z, 12 jobs, 6 at a time (8 cores), limit 21,600 s each, same container settings (cvc5,
--timeout 5000, 4 GB). Wave 1 (babypbk, segmul105, segmul148 × 2 modes) still running at 12:04Z; wave 2 (escmulsafe253,
ecdh, feeflat) expected to end by about 22:10Z (Estimate). Verdicts: out/picus/verdicts.six.tsv in the final out.tgz.

## Final (coordinator, 2026-12-05 22:40Z)
- Batch server DELETED 22:30:35Z: GET → 404; it no longer appears in the server list. Leftover timers b3-collect-2 / b3-watchdog stopped.
- Life: created 09:55:42Z → deleted 22:30:35Z = 12 h 34 m 53 s. Cost: 13 started hours × ($0.266 + $0.001 IPv4) = **$3.47** (prorated 12.58 h = $3.36). Price from /v1/pricing at create.
- out.tgz sha256 1deec406fcebde6a7e958c100761aed955bedc7bf9042445e88ac206970b73c3 (server copy = local copy, collect.log).
- Job 3 Picus 6 pieces × 2 modes at 21,600 s: **12/12 TIMEOUT, no verdict.** segmul105 + segmul148 (both modes) were also OOM-killed (oom=true); babypbk, escmulsafe253, ecdh, feeflat ran the full 6 h. → these stay open: ARG-GLUE-2 written argument + external (Mysten/Sui) sign-off.
- Three-way check: gen-move-kat.mjs --want-from final/out (17 la.public files) → output byte-identical to V4A's staged move/v4/loan/tests/digest_kat_tests.move (0 diff lines). `sui move test digest_kat` (empty-keystore config) → 29/29 PASS. Control: settle public[0]+1 → generator output differs (2 diff lines). So circuit (server-proved publics) = Move = model.
