# ARG-GLUE-2: closing the review's §3.1 gaps 1-6 for `LoanAction(20)` (stream X-v4done/glue, 2026-12-04)

Extends `streams/X-v4batch/ARG-GLUE.md`. Ruling: `tool-results/bz57dskce.txt:206-242`. All scripts and outputs are in
this folder (`SCR`); each runs with plain `python3 -I` (or `bash`), and none writes to the circuit tree.

Sources, READ at these sha256 values: EB `v3/lib/ecdh_blind.circom` `60cfbf6636e7319b0a66e7679ec255b6df28b7f8e1f40abe13dc8d82810ac193`, EMS `v3/lib/escalarmul_safe.circom`
`8070816cffb69c0745f850dc41cb3458bebf5ff39f7137a25c67bba0aee25f7c`, `v3/lib/fee_flat.circom` `6440226796219b1d5ef5d82ed00944c8fcf1da8583af50dc7aac2511eab008ea`, `v4/picus/feeflat_cut.circom` `b876ccc62433fb31df3873c4a0144ff33858b686ada951ea07f764c5671865ad`, CL `babyjub` `fdd45cd3edd59621c203d478218c1a623a03acdd4d5be997208310bc72df61ce`,
`escalarmulfix` `32c3f23c33d6325156ba42ebcd83cd75f944ccb5fb4db042ddb9bec987b2c7e6`, `montgomery` `63692077f57f4467960b172830abbeb4dfafdc3744cde6863433cccea7f0f2bf`, `comparators` `fd0c7723ee56e1467df1861131157cbb108e156fe2d9ec64895c8e68de14db20`, `bitify` `688f121303a2dd0154ceeda8d2f53a9d2d26789d10a69a46acd534642725683e`.
CL = `circuits/v3/node_modules/circomlib/circuits/`, a symlink to a shared node_modules tree, identified by the sha256s
above (`gap5_6_grep.out`, line 3; worktree paths there are written relative to the repo root). **LA (`v4/loan_action/loan_action.circom`) changed while this was written**: the
EcdhBlind lines moved 548/552/980 → 557/561/1003 and `needRest` became `toStored`. LA line numbers below are at sha256
`798891eb5d98d9af44c79ce43c27c353b606e68b9a005b843d90fc2e44b315f9` (`gap5_6_grep.dec4.out`, line 2, the Dec 4 run). The Dec 16 run on LA `1443b8e62555b5f6bc4e70dd26b9dd62b9f12d3f29b38dd386dd9facc9368e77` (`gap5_6_grep.out`, line 2) finds the same sites, LA moved to 567/588/592/1026 (lines 60-63 there). Nothing below depends on LA's selectors, because EB checks its own inputs for
every caller.

## Gap 1: the cofactor. MEASURED (`gap1_cofactor.py` → `gap1_cofactor.out`)

- `l` prime: trial division to 10^5 finds no factor. Miller-Rabin passes with the 64 smallest prime bases and with 64 random
  bases. The strong Lucas test passes too, so `l` passes BPSW. The tests are self-checked first: 2047 passes base-2 MR
  and fails Lucas, and 561 and `p·l` fail both. **This is probabilistic, not a certificate.** Pocklington needs about 126
  factored bits of `l-1`. Only `2^4·3·5·11^2·17·967` came out, and the 222-bit cofactor is composite but did not factor
  in 60 s of Pollard–Brent (`factor_probe.py` → `factor_probe.out`). A deterministic proof (ECPP or a full `l-1`
  factorization) is UNVERIFIED.
- `Base8` (CL babyjub.circom:91-94) is on the curve, is not O, and `l·Base8 = O`.
- `#E = 8l`, derived rather than looked up:
  - a point `T` with `4T ≠ O` and `8T = O` exists, so `8 | #E`;
  - `Base8` has order `l`, so `l | #E`, and therefore `8l | #E`;
  - the only multiple of `8l` inside the Hasse interval `p+1 ± 2√p` is `k = 1`;
  - `8l` equals the EIP-2494 constant 21888242871839275222246405745257275088614511777268538073601725287587578984328
    (`True`).
  - The step "affine twisted-Edwards points = the whole group" uses the completeness that ARG-GLUE §3.1 established
    (`a` is a square, `d` is not). That step is a literature fact (Bernstein et al., twisted Edwards completeness) and
    is not re-derived here.
- 32 random curve points (random `y`, solve for `x`): `8l·P = O` for all 32, and 30 of them have `l·P ≠ O`, so the
  cofactor is real. One example is printed, and `8P ∈ L` for it.

## Gap 2: Picus counterexamples. MEASURED (`gap2_picus_cex.py` → `gap2_picus_cex.out`)

Logs: `streams/X-v4run/out/out/picus/`. ANSI codes are stripped before parsing. Montgomery form is `A = 168698`, `B = 1`.
`A²-4` is not a square, so the only affine 2-torsion point is `(0,0)`.

| Piece | Mode | Counterexample input | Classification |
|---|---|---|---|
| e2m | default, strong | `(x,y) = (0, p-1)` | on the curve, order 2 |
| m2e | default, strong | `(u,v) = (0,0)` | on the curve, `v = 0`, order 2 |
| mdouble | default, strong | `u = 19227…0156`, `v = 0` | off the Montgomery curve |
| maddsafe | default | `in1 = in2 = (19227…0156, 0)` | off the curve, an identical (equal-`u`) pair; the inner `MontgomeryDouble` gets `v = 0` |
| maddsafe | strong | `in1 = (19227…0156, 0)`, `in2 = (5670…4494, 1)` | both off the curve; inner double `v(in1) = 0` |

**No counterexample is a point of L \ {O}.** The argument stands.

Verdicts for the rest (log lines, quoted):
- `bitmulsafe` and `babyadd`: "Cannot determine whether the circuit is properly constrained", both modes.
  `bitmulsafe` took 162 s against a 3600 s limit, so it **did not time out**.
- `babypbk`, `segmul105`, `segmul148` and `feeflat_cut`: "Command terminated by signal 9" at the limit, no verdict.
- `ecdh`, `escmulsafe253` and `feeflat`: "Terminated" / "user break", no verdict.
- `ecdh_cut`: "properly constrained" in default mode, "Cannot determine" in strong mode.
- `babydbl`: "properly constrained", both modes.

Correction to the ruling's premise: `maddsafe` **did** produce a verdict (underconstrained, with the counterexamples
classified above). `verdicts.B.tsv:9-10` and `:13-14` hold the log's `start …` line rather than the verdict, which is
a bug in the extractor.

## Gap 3: `bitmulsafe`. READ plus MEASURED (`gap3_bitmulsafe.py` → `gap3_bitmulsafe.out`)

- **Piece and use site.** `v4/picus/bitmulsafe.circom:3` instantiates `BitMulSafe()` (EMS:53-79). LA reaches it only
  through `EcdhBlind` → `EscalarMulSafe(253)` (EB:80) → `SegmentMulSafe(148)` and `SegmentMulSafe(105)`
  (EMS:137-149). Those segments use `bits[i]`, `i = 0..n-2` (EMS:92-106).
- **Hints and their denominators:**
  - the doubler `MontgomeryDouble` (EMS:60): `lamda <-- …/(2·B·v(dblIn))` (CL montgomery.circom:137-138);
  - `MontgomeryAddSafe` (EMS:61): `lamda <-- dy·(1-sameX)/(dx+sameX)` (EMS:29), where `dx + sameX` is never 0 (EMS:28);
  - its inner `MontgomeryDouble(in1)` (EMS:36-38): denominator `2·B·v(in1)`;
  - two `IsZero` hints `inv` (EMS:22-25, CL comparators.circom:30);
  - `Mux2Safe` (EMS:44-51) is `<==` only.
- **Inputs LA feeds it.** `Q` is the segment base: `Pub` for segment 0 (EMS:154-155, with `zeropoint = 0` because
  `Pub.x ≠ 0` on L \ {O}), and `2^148·Pub` for segment 1 (EMS:157-165). Both are in L \ {O}: EB:42-67 and gap 1.
  `BitMulSafe` number `i` gets:
  - `dblIn = 2^i·Q`;
  - `addIn = k·Q` with `1 ≤ k ≤ 2^(i+1)-1`: it starts at `Q` (EMS:93-96) and adds `2^(j+1)·Q` on `e[j+1] = 1`;
  - `adder.in1 = 2^(i+1)·Q`.
- **Why no input is exceptional:**
  - Every multiplier is `< 2^148 < l`. `k1 - k2` lies in `[1, 2^(i+1)-1]` and `k1 + k2 ≤ 2^148 - 1 < l`.
  - So `dx ≠ 0`: `sameX = 0`, `lamda` is fixed, and the refusal at EMS:26 is never hit.
  - The doubler's `v(2^i·Q)` and the inner double's `v(2^(i+1)·Q)` are non-zero. These are points of L \ {O}, and L has
    odd order, so neither is 2-torsion.
  - `sel = e[i+1]` is boolean (`Num2Bits`, EB:77-78; CL bitify.circom:33).
- **Script check.** The symbolic pass confirms the bounds for both segments: max `k1+k2 = 2^148-1 < l`. The concrete pass
  runs 313 pairs `(P ∈ L\{O}, e)`, 13 of them with edge scalars (`1, 2, 3, l±1, 2^147, 2^148-1, 2^148, 2^148+1,
  2^252, 2^253-1, (2^148-1)·2^105+1, 5l+1`). Every `MontgomeryAddSafe` had `dx ≠ 0`, every double had `v ≠ 0`, and every output equalled `e·P`.
  (ARG-GLUE §3.3's looser bound `2^149` also holds.)

## Gap 4: `babypbk` = `EscalarMulFix(253, Base8)`. READ plus MEASURED (`gap4_babypbk.py` → `gap4_babypbk.out`)

**How circomlib builds it, re-derived from the source:**
- `nsegments = (253-1)\246 + 1 = 2` (escalarmulfix.circom:239).
- The segment size is **249**, not 246 (`:240`, `:254`, `:260`). Segment 0 is bits 0-248, 83 windows with no padding.
  Segment 1 is bits 249-252 in 2 windows; window 1 holds bit 252 plus two zero pads (`:263-265`), so its digit is in
  `{0,1}`. The script prints `[(0, 249, 83), (249, 4, 2)]`.

**What the script models.** Every op is modelled as a multiple `k` of Base8:
- window `i` with base `w_i = b·8^i`: `dbl2` and `adr3`..`adr8`, giving `(w, j·w)` for `j = 2..7`
  (`:60-125`);
- the mux output `(1+a_i)·w_i` (`:27`, `:130-131`);
- the `cadders` chain and `dblLast` (`:163-191`);
- the `adders` chain starting from `16·w_{n-1}` (`:194-205`);
- `m2e`/`cm2e` (`:207-213`), the final `BabyAdd` (`:215-222`, complete), and the segment link through
  `m2e(dbl)` (`:274-278`).

**Symbolic pass, covering every `e` in `[0, 2^253)`:**
- In segment 0, the accumulator before adder `i` takes exactly the contiguous range `2^250 + S_i + [0, 8^i-1]` (the
  digits `a_j ∈ 0..7` are ordinary base-8 digits). The script tests that whole interval against `±(1+a_i)·8^i` for all 8
  digit values.
- Segment 1 has base `2^249`, and its multipliers exceed `l` (`w_1 = 2^252`, `dbl = 2^255`). It is enumerated exactly,
  modulo `l`.
- 680 `MontgomeryAdd`, 87 `MontgomeryDouble` and 7 conversions were checked.

**Results:**
- `k1 ≡ k2 (mod l)` is reachable at **0** `MontgomeryAdd` instances. Det therefore holds for every scalar, including
  `e ≥ l` and the segment boundary.
- No input is O, and none is 2-torsion (all lie in L).
- **New finding, a completeness hole and not a Det hole:**
  - `k1 ≡ -k2` is reachable at exactly one place: segment 0, adder 82, top digit 7.
  - It happens for exactly one segment-0 value, `e mod 2^249 = e0* = l - 2^250 - (8^83-1)/7` =
    797546722194482024037982888770643071568945925300745316575367714387401675944.
  - There `u1 = u2` and `v1 = -v2`, so `lamda·0 = -2v ≠ 0` (montgomery.circom:103) is unsatisfiable: **no witness**.
  - This happens because circomlib uses 249-bit segments, even though its own comment says 246 "for security" (`:239`).
    Its note at `:42` ("cannot be equal nor zero") fails for this one value.
  - Effect: the 16 scalars `e0* + t·2^249`, `t = 0..15`, cannot be proven. Seeing it needs a random ephemeral to hit
    probability 16/2^253. It never yields two outputs.

**Concrete pass, with real field arithmetic op by op:**
- 2000 random `e ∈ [1, 2^253)`: `u1 ≠ u2` at every add, `v ≠ 0` at every double, and the output equals `e·Base8`
  (2000/2000).
- Edges:
  - `1, 2, 7, 8, l-1, l+1, 2^249-1, 2^249, 2^252, 2^253-1, e0*±1`: fine.
  - `l, 2l, 5l, 0`: output is O. This is fine for BabyPbk; EB refuses these scalars (below).
  - `e0*`, `e0*+2^249`, `e0*+15·2^249`: stop at segment 0, adder 82, with `v1 = -v2`. This confirms the symbolic finding.

**Smallest allowed `e`.** EB enforces `e ≠ 0` (EB:38-40), `e < 2^253` (EB:77-78, CL babyjub.circom:96-97) and
`E = e·Base8 ≠ O` (EB:73-75). So `e ≢ 0 (mod l)`, which excludes `l..5l` (`5l < 2^253 < 6l`, asserted in the script).
The smallest allowed value is `e = 1`, and the symbolic pass covers every `e` anyway.

## Gap 5

**(a) Every `BabyAdd` reachable from LA.** READ, grep in `gap5_6_grep.dec4.out` (LA lines below are that run's).

The include closure of LA is 32 files. `BabyAdd()`/`BabyDbl()` are instantiated only at EB:57, 60, 63, EMS:115, 159,
CL babyjub.circom:58 (inside `BabyDbl`), and escalarmulfix.circom:215, 272. The templates holding them are reached only
through `EcdhBlind`. There are four instances: `lane` (LA:536 → fee_flat.circom:74), `d1` LA:557, `d2` LA:561 and
`d3` LA:1003. Each `EcdhBlind` holds **9** `BabyAdd`, so LA has 36:

| # | Instance | `(x1,y1)` from | `(x2,y2)` from | Why on the curve |
|---|---|---|---|---|
| 1-3 | `BabyDbl` d1, d2, d3 (EB:57-65 → babyjub:58) | d1: `pPrime` (EB:58-59); d2: d1.out (EB:61-62); d3: d2.out (EB:64-65) | same as x1 | `BabyCheck(pPrime)` (EB:54-56). The output of a `BabyAdd` on curve points is the true sum (denominators ≠ 0, ARG-GLUE §3.1), so it is on the curve |
| 4-5 | EMS `eadder`, one per segment (EMS:115-119) | `m2e(acc)` (EMS:111-117) | `(-p.x, p.y)` (EMS:118-119) | `acc = k·Q`, `Q ∈ L\{O}`, `1 ≤ k < 2^148`: a Montgomery-curve point with `v ≠ 0`, `u ≠ -1`, mapped birationally. Negation keeps the curve (the equation is even in `x`). `p` is `Pub` (BabyCheck EB:42-44) or `m2e(2^148·Pub)` |
| 6 | EMS `adders[0]` (EMS:159, 166-174) | `segments[0].out` | `segments[1].out` | each is `Mux2Safe` (EMS:121-128) with boolean `e[0]` choosing row 4-5's output or `m2e(acc)`, both on the curve |
| 7-8 | `EscalarMulFix` `cAdd`, one per segment (escalarmulfix:215-219) | `m2e(adders out)` | `(-cm2e.x, cm2e.y)` | multiples of Base8 that are ≢ 0 (gap 4). Only at `e0*` would the accumulator be O, and that case has no witness earlier, at adder 82 |
| 9 | `EscalarMulFix` `adders[0]` (escalarmulfix:272, 281-288) | `segments[0].out` | `segments[1].out` | outputs of rows 7-8 |

The fee lane adds nothing else: `fee_flat.circom` has no other curve template, per the closure grep.

**(b) `maddsafe` inner `MontgomeryDouble`, `v(in1) ≠ 0`.** READ plus MEASURED. In LA, `in1` is always `doubler.out = 2^(i+1)·Q`
(EMS:67-68), with `i+1 ≤ 147` and `Q ∈ L\{O}`. So `in1 ∈ L\{O}`, which has odd order, so it is not 2-torsion and
`v ≠ 0`. The concrete pass in `gap3_bitmulsafe.out` asserts it for every bit of 313 multiplications. Picus's two `maddsafe`
counterexamples both have `v(in1) = 0` on off-curve points (gap 2).

**(c) `feeflat_cut`.** It has no Picus verdict: killed at 1800 s in both modes (`feeflat_cut.{default,strong}.log`).
The ruling says "DivRem and Range", but neither `fee_flat.circom` nor `feeflat_cut.circom` contains `DivRem` or
`Range` (grep rc = 1). The non-curve part is the following (READ, `feeflat_cut.circom:29-98`):
- every signal is `<==` or a component output, and there is no `<--` outside circomlib templates;
- the outputs are `fee = live·fee_min` and `live = on·(1 - z.out)` (`:51-53`);
- `ephX`/`ephY` are the cut inputs (`:69-70`);
- `fee_note` and `fee_ct` are Poseidon(3)/Poseidon(2) of `fee`, `fee_pk` and `cutSx` (`:72-86`);
- `commit.out === fee_commit` is a constraint only (`:98`).

Det of each component:
- `IsZero`: `out` is fixed by `in` (CL comparators.circom:30-33; Picus `iszero` default "properly constrained").
- `Num2Bits(n)` for n ∈ {14, 64, 78} and `LessEqThan(14/78)` → `LessThan` → `Num2Bits(n+1 ≤ 79)` (comparators.circom:89-99):
  the bits are boolean and sum to `in` (bitify.circom:32-38). That sum is unique for `n ≤ 253` because `2^253 < p`. The
  Picus `n2b32/55/253`, `lt14` and `le64` pieces are "properly constrained".
- Poseidon(2/3/9): the Picus `poseidon2/3/9` pieces are "properly constrained" in both modes (`verdicts.A.tsv`).

So the outputs are functions of the inputs (written argument). The only strong-mode freedom is `IsZero.inv` when
`fee_bps = 0`, and it does not reach `out` (gap 6). The `EcdhBlind` part is covered by §3.2-3.3 of ARG-GLUE plus gaps
1, 3 and 4.

**(d) `segmul148` / `segmul105`** = `SegmentMulSafe(148/105)` (`v4/picus/segmul*.circom:3`). They are covered by
ARG-GLUE §3.3 plus gap 1 (L has prime order `l`, and `8·P'` is in L) plus gap 3 (bounds re-derived and run).

## Gap 6: `pPrimeX`/`pPrimeY` and `IsZero.inv` reach no output. READ (grep output pasted from `gap5_6_grep.dec4.out`; the EB lines are the same in `gap5_6_grep.out`)

```
ecdh_blind.circom:52:    signal pPrimeX <-- mulByInv8Coord(pubX, pubY, 0);
ecdh_blind.circom:53:    signal pPrimeY <-- mulByInv8Coord(pubX, pubY, 1);
ecdh_blind.circom:55:    onPrime.x <== pPrimeX;
ecdh_blind.circom:56:    onPrime.y <== pPrimeY;
ecdh_blind.circom:58:    d1.x <== pPrimeX;
ecdh_blind.circom:59:    d1.y <== pPrimeY;
(pPrime occurrences in LA, grep -c: 0)
d1/d2/d3 uses in EB: 58,59 (d1 <- pPrime), 61,62 (d2 <- d1.out), 64,65 (d3 <- d2.out), 66,67 (d3.out === pubX/pubY)
EB outputs: 71 Ex <== pbk.Ax; 72 Ey <== pbk.Ay; 86 Sx <== mul.out[0]
comparators.circom:30 inv <-- in!=0 ? 1/in : 0;   :32 out <== -in*inv +1;
'.inv' read in LA, EB, EMS, fee_flat: none (grep rc=1)
```

**How far `pPrime` reaches.** It flows only into `onPrime`, which has no output (babyjub:69-83), and into the chain
d1 → d2 → d3. That chain ends in two `===` constraints against `pubX`/`pubY`. `Ex`, `Ey` and `Sx` come from `pbk(e)`
and `mul(bits(e), pubX, pubY)`, with no path from `pPrime`.

**How far `IsZero.inv` reaches.** It enters only `out <== -in·inv + 1`. When `in = 0`, `out = 1` whatever `inv` is, and
no file reads `.inv`.

Conclusion: neither reaches an output.

## Picus precondition mode (help.txt, quoted verbatim, lines 20-21)

```
  --precondition <precondition>
     path to precondition json (default: none)
```

The option exists. `help.txt` does not describe the JSON schema, so the input format is **UNVERIFIED**; Picus's source or
docs would settle it.

## Other notes

- Newer server logs: `streams/X-v4wrun/` holds only `RESULTS.head.md`, `drive.sh`, `ship.list`, `ship.txt` and
  `v4wbatch.tgz`. It has **no `out/` and no Picus logs**.
- Gap 7 (the external reviewer's name and date) was not in this brief and stays open as a ceremony gate.
