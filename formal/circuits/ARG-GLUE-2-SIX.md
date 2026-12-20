# ARG-GLUE-2-SIX: written arguments for the six circuit pieces Picus could not decide

Essey audit packet, 2026-12-06; revised 2026-12-15 for the review of §5 (items D1-D6: evidence committed, §5.3
interval derivation, line and pin refresh, the D4 trap as a test, scope extended to FeeLane). Audience: an external
cryptography reviewer. This note covers the six pieces where Picus returned no verdict, and it replaces re-running
them. It is a written argument, not a machine proof. Section 9 lists what it depends on.

Labels. **READ**: source at `file:line`. **MEASURED**: a command was run here, and its output is quoted or saved
under `six-check/`. **CARRIED**: an earlier run in this packet's history, re-run here, with identical output. **UNVERIFIED**:
not checked here.

**Evidence paths.** Every script and output this note cites is committed under `formal/evidence/arg-glue-2-six/`, each
file's sha256 in its `SHA256SUMS`: `six-check/` (the Dec 6 mechanical checks; compiled `build/` artefacts are not
committed, their r1cs sha256s are in `six-check/build/r1cs.sha256`), `glue/` (from the earlier `X-v4done/glue/`: the
`gap*` models, `bjj.py`, `factor_probe`, `ARG-GLUE-2.md`), `x-batch3/` (batch-3 `RESULTS.md`, `verify_ecpp.py`, the
certificates under `prime/`, the Picus tables under `picus/`) and `plan/` (`PICUS-PLAN.md`, `ARG-GLUE.md`). A path below
written as `X-v4done/glue/…`, `X-batch3/…`, `streams/V4D/…` or `streams/X-v4batch/…` names the original scratch folder;
the committed copy is the one under those four directories.

## 0. Sources and notation

Line numbers are READ at an internal development branch, commit `275a084893e15578dd62237de6f4a67fea0d9c5c` (re-read 2026-12-15; the Dec 6 packet was an earlier reading of the same library files). The library files have the same sha256 as on Dec 6:

| Short | File | sha256 |
|---|---|---|
| EB | `circuits/v3/lib/ecdh_blind.circom` | `60cfbf6636e7319b0a66e7679ec255b6df28b7f8e1f40abe13dc8d82810ac193` |
| EMS | `circuits/v3/lib/escalarmul_safe.circom` | `8070816cffb69c0745f850dc41cb3458bebf5ff39f7137a25c67bba0aee25f7c` |
| FF | `circuits/v3/lib/fee_flat.circom` | `6440226796219b1d5ef5d82ed00944c8fcf1da8583af50dc7aac2511eab008ea` |
| FL | `circuits/v3/lib/fee_lane.circom` | `ec83898ee106676c598d350c2f70db014a9ff76624dfc5ce2e7819e5dea84be9` |
| CL/babyjub | circomlib `circuits/babyjub.circom` | `fdd45cd3edd59621c203d478218c1a623a03acdd4d5be997208310bc72df61ce` |
| CL/montgomery | circomlib `circuits/montgomery.circom` | `63692077f57f4467960b172830abbeb4dfafdc3744cde6863433cccea7f0f2bf` |
| CL/escalarmulfix | circomlib `circuits/escalarmulfix.circom` | `32c3f23c33d6325156ba42ebcd83cd75f944ccb5fb4db042ddb9bec987b2c7e6` |
| CL/bitify | circomlib `circuits/bitify.circom` | `688f121303a2dd0154ceeda8d2f53a9d2d26789d10a69a46acd534642725683e` |
| CL/comparators | circomlib `circuits/comparators.circom` | `fd0c7723ee56e1467df1861131157cbb108e156fe2d9ec64895c8e68de14db20` |
| LA | `circuits/v4/loan_action/loan_action.circom` | `1443b8e62555b5f6bc4e70dd26b9dd62b9f12d3f29b38dd386dd9facc9368e77` (last changed in `793fd42ce9cb88d805d8631105b4f0684827a3c3`) |

- circomlib is version 2.0.5, pinned at `circuits/v3/package-lock.json:899-903` (integrity `sha512-O7NQ8OS+J4eshBuoy36z/TwQU0YHw8W3zxZcs4hVwpEll3e4hDm3mgkIPqItN8FDeLEKZFK3YeT/+k8TiLF3/A==`). The copy
  read has `package.json` `"version": "2.0.5"`.
- The `authOk` fix that the Dec 6 packet listed as pending is in this HEAD (commit `18c44713b60047860d3eac6d80ff832378763d2c`; the constraint is now
  LA:440). It does not touch any line cited here. LA is cited only where a piece is instantiated.

Curve notation. `E` is Baby Jubjub over the BN254 scalar field `p`, with `a = 168700` and `d = 168696`
(CL/babyjub:37-38, and the same constants in `MontgomeryDouble` at CL/montgomery:126-127). `O = (0,1)`. `l` = 2736030358979909402780800718157159386076813972158567259200215660948447373041.
`L` is the subgroup of order `l`. The Montgomery form used by `MontgomeryDouble` has `A = 168698` and `B = 1`, from `A = 2(a+d)/(a-d)` and `B = 4/(a-d)` at CL/montgomery:129-130 (`MontgomeryAdd` repeats the formula at :97-98). MEASURED,
`six-check/facts.out`.

**Property checked.** Write Det(T) for this: any two assignments that satisfy every constraint of T and agree on T's
`main` input signals also agree on T's output signals. That is Picus's default mode, and it is the definition the
decomposition used (`streams/V4D/PICUS-PLAN.md:52-54`). DetS(T) is the same with "all signals" in place of
"output signals" (`--strong`, the same place). The glue induction that turns Det of every piece into Det of
`LoanAction(20)` is at `streams/V4D/PICUS-PLAN.md:56-89` and `streams/X-v4batch/ARG-GLUE.md:13-16`. This note supplies
Det for the six pieces that the induction needs.

## 1. What Picus returned (MEASURED on server, not re-run)

`streams/X-batch3/final/out/picus/verdicts.six.tsv:1-12` holds 12 runs (6 pieces × default/strong). All 12 say
`TIMEOUT after 21600s, no verdict`. `segmul105` and `segmul148` were also OOM-killed (`oom=true`, lines 1-4). The setup
was cvc5 with `--timeout 5000` and a 4 GB container (`streams/X-batch3/RESULTS.md`, "Job 3"; runner
`circuits/v4/picus/run-pieces.sh:36-41`).

The constraint counts from my local compile (circom 2.2.2, `--O0`, the same wrapper files) equal the server's
`counts.six.txt`: babypbk 10114, segmul105 4917, segmul148 6938, escmulsafe253 12137, ecdh 22841, feeflat 28090
(MEASURED, `six-check/build/compile.*.log` against `X-batch3/final/out/picus/counts.six.txt`).

## 2. Common lemmas used by every piece

**L0. Where non-determinism can come from (READ).** Each piece is built from `<==` (a constraint plus its assignment) and
these `<--` hints, each pinned by one constraint `h·den = num`:

| Hint | Pin | `h` is unique iff |
|---|---|---|
| `BabyAdd.xout`, `.yout` (CL/babyjub:45, :48) | `(1+dτ)·xout = β+γ` (:46), `(1-dτ)·yout = …` (:49) | `1 ± dτ ≠ 0` |
| `Edwards2Montgomery` `u`, `v` (CL/montgomery:34-35) | `u(1-y) = 1+y`, `v·x = u` (:38-39) | `y ≠ 1` and `x ≠ 0` (`y = 1` gives no witness; `x = 0` with `u = 0` leaves `v` free) |
| `Montgomery2Edwards` `x`, `y` (:53-54) | `x·v = u`, `y(u+1) = u-1` (:56-57) | `v ≠ 0` and `u ≠ -1` |
| `MontgomeryAdd.lamda` (:102) | `λ(u2-u1) = v2-v1` (:103) | `u1 ≠ u2` |
| `MontgomeryDouble.lamda` (:137) | `λ·(2·B·v) = 3u²+2·A·u+1` (:138). The template sets `a = 168700`, `d = 168696` (:126-127) and `A = 2(a+d)/(a-d) = 168698`, `B = 4/(a-d) = 1` (:129-130), the same formulas as `MontgomeryAdd` (:94-98). `2·B ≠ 0`, so the denominator is 0 exactly when `v = 0` | a witness determines `λ` whenever `v ≠ 0`. `λ` is free only when `v = 0` and `3u²+2Au+1 = 0` together. No point of this Montgomery curve is in that case (next paragraph) |
| `MontgomeryAddSafe.lamda` (EMS:29) | `λ·dx = dy` (EMS:30) and `sameX·λ = 0` (EMS:31) | always: `dx ≠ 0` fixes it by :30; `dx = 0` makes `sameX = 1`, which fixes `λ = 0` by :31 |
| `IsZero.inv` (CL/comparators:30) | `out = 1 - in·inv` (:32), `in·out = 0` (:33) | `out` is always unique; `inv` is free only when `in = 0` |
| `Num2Bits(n).out[i]` (CL/bitify:32) | `b(b-1) = 0` (:33), `Σ 2^i b_i = in` (:38) | always, for `n ≤ 253`, because `2^253 < p` |
| EB `pPrimeX`, `pPrimeY` (EB:52-53) | `BabyCheck(P')`, `8·P' = Pub` (EB:54-67) | never: the 8 solutions `P' + T`, `T ∈ E[8]` (see 6.4) |

**Where `MontgomeryDouble` fails to determine `λ` (READ against circomlib 2.0.5 `montgomery.circom`, sha256 in §0).**
The hint at :137 divides by `2·B·v`. The only constraint on `λ` is :138. With `B = 1` (MEASURED, `six-check/facts.out`):

- `v ≠ 0`: :138 fixes `λ = (3u²+2Au+1)/(2v)`. One output.
- `v = 0` and `3u²+2Au+1 ≠ 0`: :138 is `0 = nonzero`. No witness, so there are not two outputs.
- `v = 0` and `3u²+2Au+1 = 0`: :138 is `0 = 0` and `λ` is free. This is the only underconstrained case. Picus reporting `mdouble` `unsafe` at `v = 0` is this off-curve case. The curve equation is not a constraint of `MontgomeryDouble`.

On the curve `B v² = u³ + A u² + u`, `v = 0` forces `u(u² + A u + 1) = 0`. `u = 0` gives numerator `1` (`facts.out`), so `(0,0)` has no witness. The other factor `u² + A u + 1 = 0` has discriminant `A² − 4`, a non-square (`facts.out`), so it has no root. No curve point makes `λ` free, and the only curve point with `v = 0` is `(0,0)`, which is not a witness.

`MontgomeryAddSafe` (EMS:15-18) uses the same `a`, `d`, so the same `A`, `B`. It runs an inner `MontgomeryDouble(in1)` (EMS:36-38), which is this circomlib template, not a second implementation. That double's output reaches `out` only when `sameX = 1` (EMS:40-41). Muxes (`Mux2Safe`, EMS:44-51; `MultiMux3`, CL mux3.circom:21-56) are polynomials in their selector, so they are unique for any selector value.

**Why every doubled point in this packet has `v ≠ 0`.** Let `Q ∈ L \ {O}` and write `M = e2m(Q)`. `L` has odd order `l`, so it has no element of order 2. The only Edwards point with Montgomery `v = 0` is `(0,−1)`: `u = (1+y)/(1−y) = 0` iff `y = −1`, and the curve then forces `x = 0` (L2). `(0,−1)` is that order-2 point, so it is not in `L`, and neither is `2^i·Q` for any `i ≥ 0`. Also `2^i·Q ≠ O`, because the order of `Q` is `l` and `l` is an odd prime, so `l` does not divide `2^i`. This does not need `2^i < l`. (`2^251 > l` and `2^252 > l`; the sentence "`i ≤ 252 < log2 l`" is false and is not used.) `e2m` is therefore defined (`x ≠ 0`, `y ≠ 1`) and its `v` is nonzero, so :138 fixes `λ`.

The calls, by source line, and the Edwards point each one doubles:

| Call | Lines | Point doubled |
|---|---|---|
| `BitMulSafe`'s doubler, segment 0 (`n = 148`) | EMS:60, wired at EMS:92-106 | `2^i·Pub` for `i = 0..146` |
| same, segment 1 (`n = 105`), base `2^148·Pub` | EMS:157-165 then EMS:92-106 | `2^(148+i)·Pub` for `i = 0..103`, i.e. exponents `148..251` |
| join `MontgomeryDouble` | EMS:157-161 | `2^147·Pub` (`segments[0].dbl`, EMS:108-109) |
| inner double of `MontgomeryAddSafe` | EMS:36-38 | the outer doubler's output: exponents `1..147` (segment 0) and `149..252` (segment 1) |

Every one of those points is `2^t·Pub` with `Pub ∈ L \ {O}` and `t ≥ 0`, so `v ≠ 0` by the order argument. The inner double's output is multiplied by `sameX` (EMS:40-41). Section 3.3 shows `sameX = 0` on this path, so that output does not reach `out`; `v ≠ 0` still makes its own `λ` unique.

**L1. Uniqueness step.** Walk the circuit in witness order. If every input of a hint is already unique and the
denominator in its row of L0 is non-zero at those values, the hint is unique. Each `<==` signal is then a polynomial in
unique values, so it is unique too. This is the per-template form of the induction at `PICUS-PLAN.md:75-81`.

**L2. Curve facts.**
- `a` is a square and `d` is not (MEASURED, `six-check/facts.out`, Euler's criterion). The twisted Edwards addition law is
  then complete: `1 ± d·x1x2y1y2 ≠ 0` for any two affine points on `E`. That is Bernstein, Birkner, Joye, Lange and
  Peters, "Twisted Edwards Curves", 2008, Theorem 3.3 (https://eprint.iacr.org/2008/013; **UNVERIFIED**: the theorem is
  not re-derived here). So `BabyAdd` and `BabyDbl` are unique on curve points, and their output is the true sum.
- `A² - 4` is not a square, so the only affine Montgomery point with `v = 0` is `(0,0)`, of order 2 (MEASURED, facts.out).
- `(A-2)/B` is not a square, so no Montgomery curve point has `u = -1` (MEASURED, facts.out).
- On `E`, `x = 0` holds only at `O` and `(0,-1)`, and `y = 1` only at `O` (from `ax² + y² = 1 + dx²y²`).
- `#E = 8l`, `Base8 ∈ L \ {O}`, and `E` has a point of order exactly 8 (script `glue/gap1_cofactor.py`,
  output `glue/gap1_cofactor.out`; a re-run is `formal/evidence/arg-glue-2-six/rerun.sh`). So `E[8](F_p)` is cyclic of order 8 and
  `8·E = L`.
- `l` passes BPSW (Miller-Rabin with 128 bases plus strong Lucas, same output), and is **proven prime by an ECPP
  certificate** (see section 9, D1).
- `2^148 < l` and `2^250 < l < 2^251` (MEASURED, facts.out).

Consequences used below. A point `Q ∈ L \ {O}` has `x ≠ 0` and `y ≠ ±1`, its Montgomery image has `v ≠ 0` and `u ≠ -1`,
and `k·Q ≠ O` for every `0 < |k| < l`. Two Montgomery points `k1·Q` and `k2·Q` (with `k1, k2 ≢ 0`) have equal `u` iff
`k1 ≡ ±k2 (mod l)`. With `+`, `λ` is free and Det fails. With `−`, `λ·0 = -2v ≠ 0` has no witness (a completeness
issue, not a Det issue).

## 3. Piece `segmul148` and piece `segmul105`: `SegmentMulSafe(148)`, `SegmentMulSafe(105)`

**3.1 What it computes and where it is used.**
- Wrappers: `circuits/v4/picus/segmul148.circom:3` and `segmul105.circom:3`. Template: EMS:81-129.
- Given base `p` (Edwards) and bits `e[0..n-1]`, it returns `out = (Σ e_i 2^i)·p` (Edwards) and `dbl = 2^(n-1)·p`
  (Montgomery).
- Its only instantiation is EMS:149, inside `EscalarMulSafe(253)`: segment 0 has 148 bits and segment 1 has 105 bits
  (EMS:137-138). `EscalarMulSafe` is instantiated only at EB:80 (MEASURED: grep for `SegmentMulSafe(` and
  `EscalarMulSafe(` over `circuits/**/*.circom`, outside `node_modules` and `picus/`, finds only EMS:149 and EB:80).
  Since Dec 15 the caller sites are a test, `circuits/v4/test/curve-callers.test.mjs`: it lists every instantiation of the two
  templates in that tree and in every file those files `include`, any extension or directory (`curve-callers.mjs`; a symlink in the tree other than `node_modules`/`picus` and an include that resolves nowhere are refused), and fails on any site other than these two. `circuits/v4/test/glue-maintainer-trap.test.mjs`
  also pins the sha256 of each file this argument reads and the text of the lines it cites (D5).

**3.2 Claim.**
- Picus cut: inputs are `e[n]` and `p[2]` (107 and 150 private inputs; `six-check/build/compile.segmul*.log`). Outputs
  are `out[2]` and `dbl[2]`.
- Claim: **Det holds on the input domain P_seg = {`p ∈ L \ {O}`, every `e[i] ∈ {0,1}`}.**
- Det does **not** hold for every field input. At the order-2 point `p = (0,-1)`, `Edwards2Montgomery` leaves `v` free
  (L0 row 2), and the doubler output `dbl` then depends on that free `v`. This is argued from L0 and **not run**. So the
  precondition is necessary, and a Picus run on the bare cut would rightly have been allowed to report
  "underconstrained".

**3.3 Argument.** Let `Q = p ∈ L \ {O}` and `M = e2m(Q)`.
1. `e2m` (EMS:88-90): `Q.x ≠ 0` and `Q.y ≠ 1` (L2), so `M` is unique and equals the Montgomery image of `Q`.
2. `BitMulSafe` number `i`, for `i = 0..n-2` (EMS:53-79, wired at EMS:92-106), receives:
   - `dblIn = 2^i·M`;
   - `addIn = k_i·M` with `1 ≤ k_i ≤ 2^(i+1) - 1` (it starts at `M`, EMS:93-96, and adds `2^(j+1)·M` when `e[j+1] = 1`);
   - `sel = e[i+1]`.

   Under those inputs:
   - The doubler (EMS:60, :65-66) is circomlib `MontgomeryDouble`. Its input is `2^i·M` with `M = e2m(Q)` and `Q` the segment base, `Q ∈ L \ {O}`, `i = 0..n-2` (`i ≤ 146` in segment 0, `i ≤ 103` in segment 1). Section 2: `l` does not divide `2^i`, so this point is not `O` and not the order-2 point, and `v ≠ 0`. :138 then fixes `λ`. `2^i < l` happens to hold for these segment-local `i`. It is not the reason. On segment 1 the exponent of the original `Pub` is `148+i`, up to 251 for this doubler and 252 for the inner double, and `2^251 > l`.
   - In `MontgomeryAddSafe(2^(i+1)·M, k_i·M)` (EMS:61, :67-70), equal `u` would need `k_i ≡ ±2^(i+1) (mod l)`. But
     `2^(i+1) - k_i ∈ [1, 2^(i+1) - 1]` and `2^(i+1) + k_i ≤ 2^(i+2) - 1 ≤ 2^148 - 1 < l`, so neither congruence holds.
     Hence `dx ≠ 0` and `sameX = 0`, the refusal at EMS:26 is never hit, `λ = dy/dx` is unique (EMS:30), and
     `out = addX/addY` (EMS:33-34, :40-41) is the true sum.
   - The inner `MontgomeryDouble` (EMS:36-38) sees `v(2^(i+1)·M) ≠ 0`. That point is unique, and it does not reach
     `out` anyway because `sameX = 0`.
   - `Mux2Safe` (EMS:71-74, :77-78) with `sel ∈ {0,1}` passes either `addIn` or the sum, so the next accumulator is
     again `k·M` with `k` in the stated range.
3. `dbl = 2^(n-1)·M` (EMS:108-109) is unique by step 2.
4. `m2e` (EMS:111-113) sees `k·M` with `1 ≤ k ≤ 2^n - 1 < l`, a point of `L \ {O}`, so `v ≠ 0` and `u ≠ -1`, and the
   output is unique.
5. `eadder = BabyAdd(m2e.out, -Q)` (EMS:115-119) adds two curve points, so it is unique (L2). The result can be `O` when
   all of `e[1..]` are 0; that is fine because the law is complete.
6. `lastSel` (EMS:121-128) selects by `e[0]`, a polynomial. So `out = (Σ e_i 2^i)·Q` is unique. ∎

The bound `max(k_i + 2^(i+1)) = 2^148 - 1 < l` over both segments is the run of
`glue/gap3_bitmulsafe.py` (output `glue/gap3_bitmulsafe.out`; `rerun.sh` regenerates it). The `i` in that script is the
coefficient of the segment base. On segment 1 the exponent of `Pub` is `148+i`. That
run also covers 313 concrete `(P ∈ L\{O}, e)` pairs, including 13 edge scalars, with `dx ≠ 0` at every add and `v ≠ 0`
at every double.

**3.4 Assumptions and where they are enforced.** Both are enforced in EB for the only caller chain, EB:80 → EMS:149,
whichever circuit calls EB (LA directly and through FF; deposit, js4 and js4c through FL:118; section 6.1):

| Assumption | Enforced at |
|---|---|
| `p ∈ L \ {O}` for segment 0 | EB:42-44 (`BabyCheck(Pub)`), EB:46-48 (`NotIdentity(Pub)`), EB:54-67 (`Pub = 8·P'` with `P'` on the curve, so `Pub ∈ 8E = L`). EMS passes `Pub` through unchanged because `zeropoint = 0` when `Pub.x ≠ 0` (EMS:144-145, :154-155) |
| `p ∈ L \ {O}` for segment 1 | its base is `m2e(MontgomeryDouble(2^147·Pub)) = 2^148·Pub` (EMS:157-165), which is in `L \ {O}` because `2^148 < l` |
| `e[i] ∈ {0,1}` | EB:77-78 (`Num2Bits(253)`, CL/bitify:33), wired at EB:81-83 and EMS:150-152 |

**3.5 Mechanical check (MEASURED, section 8).** On the compiled R1CS, 4 inputs per piece (random, `e = 0`, `e = 1`,
`e = 2^n - 1`; `p` random in `L \ {O}`): **4/4 outputs determined, 0 undetermined wires of 4817 / 6795.**

**Verdict: argued closed, under P_seg; P_seg is enforced at EB:42-67 and EB:77-78.**

## 4. Piece `escmulsafe253`: `EscalarMulSafe(253)`

**4.1 What it computes and where it is used.**
- Wrapper: `circuits/v4/picus/escmulsafe253.circom:3`. Template: EMS:132-185.
- It computes `out = (Σ e_i 2^i)·p` in Edwards form, as two segments joined by a `BabyAdd`.
- Its only instantiation is EB:80, giving `S = e·Pub`. Only `S.x` is used (EB:86).

**4.2 Claim.** Picus cut: inputs are `e[253]` and `p[2]` (255 private inputs); outputs are `out[2]`. **Det on
P_esc = {`p ∈ L \ {O}`, `e[i] ∈ {0,1}`}.** As in 3.2, Det for arbitrary field inputs is not claimed.

**4.3 Argument.**
1. `zeropoint = IsZero(p.x)` (EMS:144-145) is unique, and it is 0 because `p.x ≠ 0` (L2). So segment 0's base is `p`
   (EMS:154-155).
2. Segment 0 (148 bits) is unique by section 3, and it outputs `s0 = (Σ_{i<148} e_i 2^i)·p` and `dbl = 2^147·p`
   (Montgomery).
3. `doublers[0]` (EMS:157, :160-161) sees `v(2^147·p) ≠ 0`, giving `2^148·p`, which is unique. `m2e[0]` (EMS:158,
   :162-163) sees a point of `L \ {O}`, so it is unique.
4. Segment 1 (105 bits) on base `2^148·p ∈ L \ {O}` is unique by section 3, and it outputs
   `s1 = (Σ_{i<105} e_{148+i} 2^i)·2^148·p`.
5. `adders[0] = BabyAdd(s0, s1)` (EMS:159, :166-174) adds two curve points, so it is unique (L2).
6. `out` (EMS:182-183) with `zeropoint = 0` is `adders[0]`'s output. ∎

No step reduces `e` mod `l`, so every `e ∈ [0, 2^253)` is covered, including `e ≥ l`.

**4.4 Assumptions.** These are the same as 3.4, and they are enforced at the same lines (EB:42-67, EB:77-78). The
caller is EB:80 only.

**4.5 Mechanical check (MEASURED).** 7 inputs (2 random `(e, p)`; `e = 1`, `2^253-1`, `l+1`, `e0*±1` on Base8):
**2/2 outputs determined, 0 undetermined of 11891 wires.**

**Verdict: argued closed, under P_esc; P_esc is enforced at EB:42-67 and EB:77-78.**

## 5. Piece `babypbk`: `BabyPbk()` = `Num2Bits(253)` + `EscalarMulFix(253, Base8)`

**5.1 What it computes and where it is used.**
- Wrapper: `circuits/v4/picus/babypbk.circom:3`. Template: CL/babyjub:86-107.
- It computes `(Ax, Ay) = in·Base8`.
- Its only instantiation in the loan circuit is EB:69, giving the ephemeral `E = e·Base8`, which is published as
  `(Ex, Ey)` (EB:71-72).

**5.2 Claim.** Picus cut: input `in`, outputs `Ax` and `Ay`. **Det for every field value of `in`, with no
precondition.**

**5.3 Argument.**
1. `Num2Bits(253)` (CL/babyjub:96-97, CL/bitify:25-39) makes the bits unique and boolean, because `2^253 < p`. For
   `in ≥ 2^253` there is no witness at all.
2. `EscalarMulFix(253, Base8)` (CL/escalarmulfix:235-299). Its structure, re-derived from the source:
   - `nsegments = 2` (:239);
   - segment 0 is 249 bits in 83 three-bit windows (:240, :254-255);
   - segment 1 is bits 249-252 in 2 windows, padded with zeros (:263-265).

   Every curve operation in it acts on a known multiple `k·Base8`:
   - window doubles and adds `(w, j·w)` (:60-125);
   - the window mux output `(1+a_i)·w_i` (:54-58, :130-131);
   - the `cadders` chain and `dblLast` (:163-191);
   - the `adders` chain starting from `16·w_{n-1}` (:194-205);
   - the conversions (:155-157, :207-213, :271-278);
   - two `BabyAdd`s (:215-222, :272, :281-288), which are complete (L2).
3. By L1 and L2, Det reduces to two conditions: no `MontgomeryAdd` sees `k1 ≡ k2 (mod l)`, and no double or conversion
   sees `k ≡ 0`. circomlib's own note (:42-46) states this informally. It is checked exactly below.
4. **Symbolic check over every `e ∈ [0, 2^253)`.** Script `glue/gap4_babypbk.py`, output `glue/gap4_babypbk.out`
   (`rerun.sh`). For each segment-0 adder `i` the script asserts that the interval it searches is exactly the closed
   form derived in the next paragraph, `[2^250 + S_i, 2^250 + S_i + 8^i - 1]`. It also prints that the comment at
   CL/escalarmulfix:42-46 (other input `≤ 2^246`) does not hold for the 83-window code, which reaches `2^249`.
   - In segment 0 the accumulator before adder `i` ranges over the contiguous interval `2^250 + S_i + [0, 8^i - 1]`,
     which is tested against `±(1+a_i)·8^i` for all 8 digits.
   - Segment 1 is enumerated exactly, modulo `l`.
   - 680 `MontgomeryAdd`s, 87 `MontgomeryDouble`s and 7 conversions were checked.
   - Result: **`k1 ≡ k2` is reachable at no add.**

   **Derivation of the segment-0 intervals (D3, READ from CL/escalarmulfix).** Write every point as `k·Base8`; `Base8`
   has order `l` (L2), so two points are equal iff their `k` agree mod `l`, and a point is `O` iff `k ≡ 0`.
   - Layout: `nsegments = (253-1)\246 + 1 = 2` (:239), `nlastsegment = 253 - 249 = 4` (:240). Segment 0 has 249 bits,
     `nWindows = (249-1)\3 + 1 = 83` (:254-255); segment 1 has 4 bits in `(4-1)\3 + 1 = 2` windows, padded with zeros
     (:263-265).
   - Window `i` of segment 0 has base `w_i = 8^i`: window 0 takes `e2m(Base8)` (:170), window `i` takes window `i-1`'s
     `out8` (:175), which is 8 times its base (:52, :127). Its output is the mux entry `(1 + a_i)·w_i`, with `a_i ∈ [0, 7]`
     the window's 3-bit digit (:54-58, :130-131; the mux table holds `base, 2·base, …, 8·base`).
   - `dblLast` doubles the last window's `out8 = 8^83 = 2^249`, so the adder chain starts at `2^250` (:164, :187-190,
     :197-198). Adder `i` adds window `i`'s output (:194-205), so its accumulator input is
     `A_i = 2^250 + Σ_{j<i} (1 + a_j)·8^j = 2^250 + S_i + E_i`, with `S_i = Σ_{j<i} 8^j = (8^i - 1)/7` and
     `E_i = Σ_{j<i} a_j·8^j`. The `a_j` are free base-8 digits, so `E_i` takes every value in `[0, 8^i - 1]`: these are
     the offset constants `2^250` (from `dblLast`) and `S_i` (from the `+1` in each window).
   - `k1 ≡ k2` at adder `i` means `A_i - (1 + a_i)·8^i ≡ 0`. Over `i ≤ 82` and all digits that difference lies in
     `[2^250 + S_i - 8^(i+1), 2^250 + S_i - 1]` ⊂ `[2^249, 2^250 + S_82]`, inside `(0, l)` because `8^83 = 2^249` and
     `2^250 + 2^249 < l` (MEASURED inline: `log2 l = 250.597`, `2^250 + 2^249 < l` True). So it is never `≡ 0`.
   - **The mod-`l` wrap.** Every `k` in segment 0 lies in `(0, 2l)`: the largest, the final accumulator, is at most
     `2^250 + S_83 + 8^83 - 1` = 2843109333951960155489466149766890594611539802058138849183110321622867022408 `< 2l`
     (MEASURED, inline python). So `k ≡ 0`, `k1 ≡ k2` and `k1 ≡ -k2` reduce to "the interval contains a multiple of `l`",
     and `gap4_babypbk.py` `solutions_in` lists every multiple of `l` in each interval, not only `l` itself. Window
     internals (`(w, j·w)`, `j ∈ 2..7`, sums and differences `≤ 8·8^82 = 2^249`) and the `cadders` chain (`S_{i+1}`
     against `8^(i+1)`, and finally `S_83` against `2·8^83 = 2^250`, total `2^250 + S_83 < l`) stay inside `(0, l)`, so
     none of them meets a multiple of `l` either.
   - Segment 1 starts at `2^249·Base8` (segment 0's `dbl` through `m2e[0]`, :224-225, :274-278), so its multiples
     (`2^249`, `2^252`, `dblLast` at `2^256`) exceed `l`. There the wrap is handled by enumerating all `8 × 2` digit
     combinations and reducing each `k` mod `l` exactly (`gap4_babypbk.py`, the `b != 1` branch).
   - The `k1 ≡ -k2` hit below is the one place the sum interval `[A_i + (1+a_i)·8^i]` reaches `l`: adder 82, digit 7.
     The same scalar family makes segment 0's final accumulator equal `l`, which gap4 also prints as
     `(0, 'm2e', None) sum k = 1*l`; at those scalars adder 82 already has no witness, so that `m2e` is never reached.
   - For the end of segment 1, the 16 final accumulators `16·2^252 + (1+a0)·2^249 + (1+a1)·2^252` (`a0 ∈ 0..7`,
     `a1 ∈ {0,1}`) are all `≢ 0 (mod l)`, and the cadder total is `≢ 0` (MEASURED here, inline python, output
     "any = 0 mod l: False", "cadder total k mod l != 0: True").
5. Hence every hint is unique and `(Ax, Ay)` is unique for every `in`. ∎

**Completeness note (not a Det issue).** `k1 ≡ -k2` is reachable at exactly one place: segment 0, adder 82, top digit 7.
That happens at `e mod 2^249 = e0*` = 797546722194482024037982888770643071568945925300745316575367714387401675944
(gap4 output). There `λ·0 = -2v ≠ 0` has no witness, so the 16 scalars `e0* + t·2^249` (`t = 0..15`) cannot be proven.
This is a liveness gap with probability 16/2^253 for a random ephemeral. It never yields two outputs. The cause is that
circomlib uses 249-bit segments, even though its own comment says 246 "for security" (:239).

**5.4 Assumptions.** None for Det. EB additionally refuses `e ≡ 0 (mod l)` (EB:38-40, EB:73-75), but Det does not need
that.

**5.5 Mechanical check (MEASURED).** 7 inputs (2 random; `1`, `2^253-1`, `l+1`, `e0*-1`, `e0*+1`): **2/2 outputs and all
10115 wires determined.** One negative control (section 8) shows the check is not vacuous.

**Verdict: argued closed, unconditionally (for all field inputs).**

## 6. Piece `ecdh`: `EcdhBlind()`

**6.1 What it computes and where it is used.**
- Wrapper: `circuits/v4/picus/ecdh.circom:3`. Template: EB:29-87.
- It computes `(Ex, Ey) = e·Base8` and `Sx = (e·Pub).x`.
- It is instantiated in LA (at `275a084893e15578dd62237de6f4a67fea0d9c5c`) at:
  - LA:588-591 (`d1`, with `Pub` = `(encX, encY)` or Base8);
  - LA:592-595 (`d2`, `(encXOld, encYOld)` or Base8);
  - LA:1026-1029 (`d3`, `(kX, kY)`);
  - inside `FeeFlat` at FF:74-79, which LA instantiates at LA:567-581.
- **FeeLane (D6).** deposit, js4 and js4c reach it through `FeeLane`, at FL:118-123 (`e = eph`, `Pub = (tX, tY)`), which
  they instantiate at `circuits/v3/deposit/deposit.circom:40`, `circuits/v3/joinsplit/js4.circom:86` and
  `circuits/v4/joinsplit/js4c.circom:174`. The claim in 6.2 has no precondition on the inputs, so it covers these calls
  unchanged. `FeeLane` uses only `ecdh.Ex`, `ecdh.Ey` (FL:122-123) and `ecdh.Sx` (FL:127, :137). Det of `FeeLane` itself is
  the composition lemma over its own components, `GLUE.md` §4 (`feelane` row) and the one-level walk in
  `COMPOSITION.md` ("FeeLane, one level down"); this note supplies only the `ecdh` row of that walk.
- The V3 circuits also use it (for example `circuits/v3/loan_repay/loan_repay.circom:91`). That is the same template,
  so the same argument applies; those circuits are outside this packet's scope.

**6.2 Claim.** Picus cut: inputs `e`, `pubX`, `pubY`; outputs `Ex`, `Ey`, `Sx`. **Det for every field value of the
inputs, with no precondition**, because EB checks its own inputs. **DetS does not hold** (6.4).

**6.3 Argument.** Take any satisfying assignment. Its constraints force:
1. `e ≠ 0` (EB:38-40, IsZero `out = 0`).
2. `Pub` is on `E` (EB:42-44) and is not `O` (EB:46-48, NotIdentity at EB:10-19).
3. `P'` is on `E` (EB:54-56). `d1 = 2P'`, `d2 = 4P'`, `d3 = 8P'` are true sums by completeness (L2, EB:57-65), and
   `8P' = Pub` (EB:66-67). So `Pub ∈ 8E = L` (L2), and therefore `Pub ∈ L \ {O}`.
4. `bits = Num2Bits(253)(e)` (EB:77-78) is unique and boolean.

So the inputs of `pbk` (EB:69-70: `e`) and of `mul` (EB:80-85: `bits` and `Pub`) are unique and satisfy section 5's
domain and P_esc. By sections 5 and 4, `pbk.Ax`, `pbk.Ay` and `mul.out` are unique, and so are `Ex`, `Ey` and `Sx`
(EB:71-72, :86). The `NotIdentity(E)` check (EB:73-75) only removes assignments (G4, `PICUS-PLAN.md:73`). ∎

**6.4 Strong mode: the residue that does not reach an output.** `pPrimeX`/`pPrimeY` (EB:52-53) are fixed only up to
`P' + T`, `T ∈ E[8](F_p)`. That group is cyclic of order 8 (L2), so there are exactly 8 values. `d1`, `d2` and the
`BabyCheck(P')` squares inherit that freedom; `d3 = 8P'` does not. Of these, only `d3.out` is used elsewhere, and only
in `===` against `pubX`/`pubY` (EB:66-67). `Ex`, `Ey` and `Sx` have no path from `P'`
(`glue/ARG-GLUE-2.md`, "Gap 6", grep output; re-read here at EB:52-86). The mechanical check finds
exactly this residue (6.5).

**6.5 Mechanical check (MEASURED).** 7 inputs (2 random `Pub ∈ L\{O}`; 5 edge scalars on Base8): **3/3 outputs
determined.** The only undetermined wires (44 of 22336) are `pPrimeX`, `pPrimeY`, `onPrime.{x,y,x2,y2}`, all of `d1.*`
and `d2.*`, and `d3`'s inputs and internals (`d3.x`, `d3.y`, `d3.adder.{x1,y1,x2,y2,beta,gamma,delta,tau}`) except
`d3.xout`/`d3.yout`. Those two are pinned by EB:66-67 (`six-check/prop.out`).

**Verdict: argued closed for Det, unconditionally. DetS fails only on the cofactor-hint chain (8 values), which
reaches no output.**

## 6.6 `FeeLane` is in scope (D6)

deposit, js4 and js4c instantiate `FeeLane` (`deposit.circom:40`, `js4.circom:86`, `js4c.circom:174`), not `FeeFlat`.
`FeeLane` instantiates `EcdhBlind` at FL:118-123 and reads `Ex`, `Ey` (FL:122-123) and `Sx` (FL:127, FL:137). Section 6.2
has no precondition, so it covers those three signals on this call.

The other outputs are not curve signals:

- `fee` (FL:102) is a polynomial in `base`, `fee_min`, `fee_max`, `q` and the outputs of `LessThan(64)`, `LessEqThan(14)`,
  `LessEqThan(78)` and `IsZero`. `q` and `r` are inputs of `FeeLane` (FL:35-36). `IsZero.out` is unique (L0). `LessThan`
  and `LessEqThan` are circomlib comparators whose `out` is a bit. The `Num2Bits` widths in this template are 14, 64 and
  78, all `≤ 253`, so their bits are unique (L0). `DivRem(64)` at FL:64-68 has no output signals; deleting one of its
  checks does not by itself free `fee`. Those checks are R3 rows (`R3-DELETIONS.md`).
- `fee_note` and `fee_ct` (FL:125-139) are `Poseidon(3)` and a field sum with `Poseidon(3)`, of `fee`, `fee_pk` and
  `ecdh.Sx`. `Poseidon(2)` and `Poseidon(3)` are default-`safe` (`GLUE.md` §4).
- `fee_commit` is an input, pinned by `commit.out === fee_commit` (FL:151) with `commit = Poseidon(9)` of the config
  inputs (FL:141-150). `Poseidon(9)` is default-`safe`.

So Det(`FeeLane`) is the composition lemma (`GLUE.md` §2, and the instance walk `COMPOSITION.md`, "FeeLane, one level
down") applied to `EcdhBlind` (this section) and those pieces. The one-level walk is generated; it is not a second curve
argument. Every `===` and unranged-bits deletion inside `FeeLane` has a row in `R3-DELETIONS.md`.

## 7. Piece `feeflat`: `FeeFlat()`

**7.1 What it computes and where it is used.**
- Wrapper: `circuits/v4/picus/feeflat.circom:3`. Template: FF:15-108.
- It computes the flat fee lane: `fee = on·(fee_bps ≠ 0)·fee_min` (FF:57-61), plus its note, ciphertext and ephemeral
  point.
- LA instantiates it once, at LA:567-581 (`lane`). deposit, js4 and js4c use `FeeLane` instead (6.1), not `FeeFlat`.

**7.2 Claim.** Picus cut: inputs are `on, base, fee_bps, fee_min, fee_max, fee_pk, tX, tY, fee_salt, cfg_version, eph,
q, r, fee_commit` (14 private inputs, FF:16-29); outputs are `fee, fee_note, ephX, ephY, fee_ct` (FF:31-35). **Det for
every field value of the inputs, with no precondition.**

**7.3 Argument (L1 walk over FF).**
1. `z = IsZero(fee_bps)` (FF:57-58): `z.out` is unique (L0).
2. `live = on·(1 - z.out)` and `fee = live·fee_min` (FF:59, :61) are `<==` from inputs, so they are unique.
3. `ecdh = EcdhBlind(eph, tX, tY)` (FF:74-77): its outputs are unique by section 6, for any inputs. So `ephX` and `ephY`
   (FF:78-79) are unique.
4. `rFee`, `note`, `ctBlind`: Poseidon(2) and Poseidon(3) of unique values (FF:81-94). Picus finds the Poseidon(2) and
   Poseidon(3) pieces "properly constrained" in both modes (`X-batch3/final/out/picus/verdicts.A.tsv:3-6`). So
   `fee_note` (FF:89) and `fee_ct = fee + ctBlind.out` (FF:95) are unique.
5. The other components do not feed an output; they only remove assignments:
   - `Num2Bits` range checks (FF:41-51, :65-68), unique for `n ≤ 78` (L0);
   - `LessEqThan` (FF:52-55, :69-72);
   - `commit = Poseidon(9)` with `=== fee_commit` (FF:97-107; `verdicts.A.tsv:17-18`);
   - `on·(1-on) = 0`, `q = 0`, `r = 0`, and `live·(fee_max - fee_min) = 0` (FF:37-39, :60). ∎

**7.4 Strong mode.** The residue is EB's 44 cofactor wires (6.4) plus `z.inv` when `fee_bps = 0` (L0). Neither reaches
an output.

**7.5 Static-analysis note.** circomspect reports "The signal `q` / `r` is not constrained by the template"
(FF:27-28; `six-check/circomspect-lib.txt`). That is a false positive. FF:38-39 (`q === 0`, `r === 0`) compile to the
R1CS rows `0·0 = -q` and `0·0 = -r` (MEASURED: each wire appears in exactly one constraint, with C = `{q: -1}`).

**7.6 Mechanical check (MEASURED).** 3 inputs (live fee; `on = 0`; `fee_bps = 0`), each with a valid `fee_commit`
computed by circomlibjs Poseidon: **5/5 outputs determined.** The undetermined wires are the 44 EB cofactor wires, plus
`main.z.inv` in the `fee_bps = 0` case only.

**Verdict: argued closed for Det, unconditionally. The DetS residue (cofactor hint, `IsZero.inv` at 0) reaches no
output.**

## 8. Mechanical checks run for this note

Everything ran on Dec 6 under `systemd-run --scope -q -p MemoryMax=1G`; the scripts, inputs and outputs are committed
in `formal/evidence/arg-glue-2-six/six-check/`. No worktree was written: compiles read the wrappers in place and wrote
to `six-check/build` (not committed; r1cs sha256s in `six-check/build/r1cs.sha256`). Total wall time was under
2 minutes, apart from the gap4 re-run (57 s).

**(a) Concrete-input uniqueness propagation on the real R1CS** (`r1cs_prop.py`, `run.sh`, `gen_inputs.py`,
`feecommit.cjs`).
- Setup: compile each wrapper (circom 2.2.2, `--O0`, the same counts as the server), compute a witness with the
  generated wasm, and mark the inputs as fixed.
- Rule 1: for a constraint `A·B = C` with the fixed wires substituted, if `A` or `B` is constant and exactly one unfixed
  wire has a non-zero coefficient, that wire is fixed.
- Rule 2 (the Num2Bits step): a linear row whose unknowns are all boolean wires with coefficients `c·2^k`, distinct `k`
  spanning at most 253, fixes all of them.
- Both rules are sound: a fixed wire takes the same value in every satisfying assignment that agrees on the inputs. The
  check is not complete, and it proves Det only **at the inputs tried**. It cross-checks the written argument on the
  actual constraints; it is not a substitute for that argument.

Results (`six-check/prop.summary.txt`, 32 runs; every witness satisfies all constraints):

| Piece | Inputs tried | Outputs determined | Undetermined wires |
|---|---|---|---|
| segmul105 | 4 | 4/4 each | 0 / 4817 |
| segmul148 | 4 | 4/4 each | 0 / 6795 |
| escmulsafe253 | 7 | 2/2 each | 0 / 11891 |
| babypbk | 7 | 2/2 each | 0 / 10115 |
| ecdh | 7 | 3/3 each | 44 / 22336, the cofactor chain (6.5) |
| feeflat | 3 | 5/5 each | 44, or 45 with `z.inv` when `fee_bps = 0` |

**Negative controls (`six-check/mut.out`).** The same checker on two one-line mutants built in `six-check/mut/` (copies,
never the worktree; committed as the two wrapper files and the one-line diffs `M1-escalarmul_safe.diff`,
`M2-circomlib-montgomery.diff`):
- **M1** deletes `lamda * dx === dy;` (EMS:30). `segmul105` then gives `outputs-determined=2/4`, with
  `OUTPUT NOT DETERMINED: main.out[0]`, `main.out[1]`, and 104 `bits.adder.lamda` undetermined. `dbl` stays determined,
  as expected: it does not use the adder.
- **M2** deletes the `MontgomeryAdd` pin (CL/montgomery:103). `babypbk` then gives `outputs-determined=0/2`.

So the check fails when a hint pin is removed.

**(b) Re-runs of the model scripts.** `bash formal/evidence/arg-glue-2-six/rerun.sh` runs `glue/gap1_cofactor.py`,
`glue/gap3_bitmulsafe.py`, `glue/gap4_babypbk.py`, `glue/factor_probe.py`, `six-check/facts.py` and
`x-batch3/verify_ecpp.py`, and diffs them against the stored outputs, ignoring a trailing `wall=` line. The Dec 15
copies under `six-check/rerun/` are that day's re-run of the scripts as they stood then. `gap4_babypbk.py` now also
prints and checks the segment-0 interval derivation, so its stored output is the one `rerun.sh` diffs.

**(c) circomspect** at WARNING on EB, EMS and FF (`six-check/circomspect-lib.txt`) gives 6 warnings:
- EB:52-53, `<--` for `pPrime`: pinned by EB:54-67, strong-only (6.4);
- EMS:29, `<--` and a division: pinned by EMS:30-31, and the divisor `dx + sameX` is never 0 (L0);
- FF:27-28, `q`/`r`: a false positive (7.5).

Running circomspect on the wrapper files alone analyses only the wrapper and prints "No issues found", so that result
carries no weight.

**Not run, by brief:** Picus (no local docker; the long runs were ruled out) and a compile of the loan circuit.

## 9. What the arguments depend on

- **D1. `l` is prime.** All four curve pieces need every `Q ∈ L \ {O}` to have order greater than `2^149`. Given
  `l < 2^251`, that is equivalent to `l` being prime. Here `l` passes BPSW (CARRIED gap1), and **is proven prime** by an
  ECPP certificate made in batch 3 on the rented server (MEASURED, `X-batch3/RESULTS.md` Job 2): PARI/GP 2.15.4
  `primecert` (6 steps, final q of 61 bits), accepted by two independent checkers, Math::Prime::Util 0.73
  `verify_prime` (VALID) and a separately written `verify_ecpp.py` (VALID), with a one-coefficient-changed negative
  refused by both. Certificate files, committed in `formal/evidence/arg-glue-2-six/x-batch3/prime/` (from
  `X-batch3/interim/out/prime/`; the `final/out/prime/` copy is byte-identical, `diff -r` empty Dec 15), sha256:
  `l.primecert.txt` `fa53f837986d760fbe7b3704ba584c62b1826db16f9020a2093d68022616385f`,
  `l.primo.cert` `288fca9d5bbd2e7f71c5585216c949b6e804c2aa2630e5be2aabe4e208049c84`,
  `l.mpu.cert` `a903a11e48cd561960d09dd35b907d243cff850a0d3e9d9974a8d6adfe6ee09c`; the checker is
  `x-batch3/verify_ecpp.py`, its run outputs `prime/py.out`, `prime/mpu2.out`, `prime/negatives.out`. Pocklington alone
  was not possible (only `2^4·3·5·11²·17·967` of `l-1` factored, `glue/factor_probe.out`).
- **D2. Twisted Edwards completeness** for a square `a` and non-square `d` (L2). The literature result is cited, not
  re-derived (**UNVERIFIED** here). The `a`/`d` square test is MEASURED.
- **D3. The glue induction** (`PICUS-PLAN.md:56-81`, committed as `plan/PICUS-PLAN.md`; its current form for the six
  circuits is `GLUE.md` §2) is itself a written argument, with facts G1-G4 checked by grep and by the compiler.
- **D4. The P_seg/P_esc preconditions are enforced only inside EB.** Today `SegmentMulSafe` and `EscalarMulSafe` have no
  other caller (3.1). **A future direct instantiation of `EscalarMulSafe` outside `EcdhBlind` would lose Det**,
  because the bare template is not deterministic at 2-torsion inputs (3.2). Since Dec 15
  `circuits/v4/test/curve-callers.test.mjs` fails on any such instantiation, and
  `circuits/v4/test/glue-maintainer-trap.test.mjs` fails if a pinned template hash or a cited line's text changes.
  The trap is caught rather than only documented; it is not a current defect.
- No upstream audit of circomlib is relied upon. Any such audit is **UNVERIFIED** here.

## 10. FINDINGS

- **No unenforced assumption was found.** Each precondition in sections 3-7 is enforced at the EB lines given, and EB is
  the only route by which LA (directly and through FF) and deposit, js4 and js4c (through FL:118, 6.1) reach the
  conditional pieces.
- Notes for the reviewer. None of them is a Det break:
  - N1: the BabyPbk liveness gap at `e0*` (5.3), 16 unprovable scalars;
  - N2: DetS fails on the EB cofactor-hint chain (8 values) and on `IsZero.inv` at 0, and neither reaches an output;
  - N3: the circomspect `q`/`r` warning is a false positive;
  - N4: D1 primality rests on the batch-3 ECPP certificate (two independent checkers);
  - N5: the maintainer trap (caller sites, template hashes, cited lines), pinned by
    `circuits/v4/test/curve-callers.test.mjs` and `circuits/v4/test/glue-maintainer-trap.test.mjs`.
