# GLUE: how piece verdicts compose to the six circuits (P4.2.2, P4.2.4 item 1)

**Review line.** The review's written review: **PENDING** (not yet reviewed). Outside reviewer sign-off of the written curve
argument (§5): **PENDING**. Until both are in, no circuit that depends on §5 passes the F3 gate (standing decision 1).

Sources: `main` `3e196e06e827e5c794df7180c23606a1b698a71a`. Verdicts: `verdicts/*.json` (one per run: circuit, r1cs sha256, image digest, solver, timeout,
mode, result, wall, peak memory, host). Status table: `verdicts/SUMMARY.md`. Picus `veridise/picus:v1.0.3`
(`sha256:06a96b4a70e707730226d639af85913e199fb6ceca1736a7bac462dd4bd703a1`), cvc5, `--timeout 5000` unless a row says otherwise.

## 0. What is checked, and what is not

- **Det(T)** (Picus default mode): any two assignments that satisfy every constraint of T and agree on T's inputs also
  agree on T's outputs. **DetS(T)** (`--strong`): the same for every signal of T.
- Det is **determinism of the public outputs**, the F3 soundness gate the owner set (standing decision 2). It is not the
  statement "the circuit enforces the intended relation". A deleted check such as `isOwner * (holder.pk - ownerPk) === 0`
  leaves every signal a function of the inputs, so Picus reports nothing; that class of fault is the witness mutants'
  job (`circuits/v4/joinsplit/mutants.run.mjs`, `circuits/v4/loan_action/mutants.run.mjs`) and the semantic specs of
  P4.2.4 item 6. See §6.
- **Two circuits have no public outputs.** `membership_v4` (7 public inputs, 0 outputs) and `funds_read` (4 public inputs,
  0 outputs) (`snarkjs r1cs info`, `INVENTORY.md`). Det is vacuous for them: Picus default returns `safe` because there
  is no output to disagree on. Their whole-circuit `safe` is recorded but **carries no weight**; what is checked for them
  instead is DetS on the whole circuit (§1), the R2 pieces with outputs (§8) and the witness mutants that already exist (`circuits/v3/funds_read/mutants.mjs`;
  membership has none today, P4.2.4 item 3).
- **Every input of a piece is fixed, including the prover's hints.** Picus asks whether outputs are a function of all
  inputs, public and private. The division hints `q`, `r` (`fee_lane.circom:35-36`, `fee_flat.circom`) and
  `q_target`, `r_target`, `q_seize`, `r_seize`, `q_kf`, `r_kf` (loan_action) are such inputs. That the prover supplied
  the right values is checked by the ranges around each `DivRem` and by the KATs and witness mutants (R3,
  `R3-MAP.md`), not by Picus (§9.7, §9.11).
- **A cvc5 `safe` stands as evidence; Picus is not the fault detector here** (Dec 15). Measured: of the
  planted output-freeing faults, Picus caught only those in tiny cones (`mux2safe`, the R2 pieces `mem_domset`,
  `fr_nonzero`, `fr_bind`) and, on `range64`, only on the z3 rung, replayed as two witnesses (PLANTED-FAULTS.md). Fault
  detection for the six circuits is carried by the witness mutants and KATs (`R3-MAP.md`: 43 of 43 deleted checks
  killed) and the Move agreement.

## 1. Gate status per circuit

| Circuit | Whole, default | Whole, `--strong` | Route | F3 status |
|---|---|---|---|---|
| membership_v4 | `safe` 5 s, 318 MB (vacuous, no outputs) | `timeout` 21,602 s, 5,222 MB | R2 pieces (§8) | **open**: §8 pieces `safe` and faults caught; `mem_sig` rests on circomlib EdDSA; review pending |
| deposit | `timeout` 21,601 s, 4,969 MB (not `unsafe`) | not run | pieces + §2-§5, §9 | **open** |
| funds_read | `safe` 9 s, 294 MB (vacuous, no outputs) | `unknown` 12 s, 414 MB | R2 pieces (§8) | **open**: §8 pieces `safe` in both modes (bar `IsZero.inv`) and faults caught; review pending |
| js4 | `timeout` 21,601 s, 6,460 MB (not `unsafe`) | not run | pieces + §2-§5, §9 | **open** |
| js4c | `timeout` 86,401 s, 5,788 MB (cap 86,400 s; not `unsafe`) | not run | pieces + §2-§5, whole measured | **open** |
| loan_action (P2) | `timeout` 86,402 s, 12,288 MB (cap 86,400 s; peak = the 12 GiB container limit, oom=false; not `unsafe`) | not run | pieces + §2-§5, whole measured | **open** |

All times 2026-12-14 UTC, the build server; js4c and loan_action ended 2026-12-15T21:23:44Z and 21:23:45Z
(`/root/p5/vw2/js4c.default.log:1`, `/root/p5/vw2/loan_action.default.log:1`; `verdicts/js4c.default.json`,
`verdicts/loan_action.default.json`). The four whole runs in default mode share 8 vCPU with the
piece runs, so their wall times are not a clean measure. On the pieces route, deposit, js4, js4c and loan_action all
reach `EcdhBlind` (through `FeeLane` or directly), and every curve piece under it timed out (§4), so that route rests
on §5 for all four.

## 2. The composition lemma

**Claim.** Let M be a main template. If Det(k) holds for every component instance k that M instantiates, then Det(M).
With DetS(k) for every k, DetS(M).

**Facts it needs (each re-checked at `3e196e06e827e5c794df7180c23606a1b698a71a`):**
- **G1.** No `<--` in any main template or project library except three hint sites:
  `grep -rn "<--"` over the six entries, `circuits/v3/lib/*.circom` and `circuits/v4/lib/*.circom` (comment lines
  excluded) prints only `circuits/v3/lib/ecdh_blind.circom:52-53` (`pPrimeX`, `pPrimeY`) and
  `circuits/v3/lib/escalarmul_safe.circom:29` (`lamda`). Both sit inside pieces (`ecdh`, `maddsafe`), so at every level
  above those pieces each signal is set by `<==` (a constraint `x === e` plus its assignment) or is a component output,
  and each component input is wired by `<==` from main inputs, earlier signals, earlier component outputs or constants.
- **G2.** circom's witness order is acyclic: each `<==` right side is computed before its left side (an unassigned read is
  a compile error). So the main-level signals and the component instances have a topological order.
- **G3.** `var` expressions are linear combinations of signals, not signals; they add no unknown.
- **G4.** `===` lines only remove assignments; they cannot make two satisfying assignments differ.

**Proof.** Take two satisfying assignments σ, σ' that agree on M's inputs. Walk the order of G2. A main-level signal
`x <== e`: e reads only earlier signals, on which σ and σ' agree, and `x = e` holds in both, so σ(x) = σ'(x). A
component instance k: its inputs are wired (G1) from earlier signals, so σ and σ' agree on them; σ restricted to k
satisfies k's constraints (a subset of M's), and so does σ'; by Det(k) they agree on k's outputs. The outputs of M are
main-level signals, so σ and σ' agree on them. The strong version is the same walk with DetS(k). ∎

This is the induction of `streams/V4D/PICUS-PLAN.md` §3.2 (Dec 4), restated and re-grounded here so this file stands
alone.

**What the lemma does not give.** It needs Det of each component **for the inputs the circuit can actually feed it**.
A piece that is Det only away from some inputs (the curve pieces, §5) needs a proof that the circuit never feeds it
those inputs. That proof is outside Picus.

## 3. Decomposition, per circuit (component instances of each main template)

Read from the sources (`grep -oE "[A-Z][A-Za-z0-9]*\(" ` over each main template; parameters as instantiated).

| Circuit | Component instances (piece that checks it) |
|---|---|
| deposit (`circuits/v3/deposit/deposit.circom`) | `Range(64)` (range64), `FeeLane` (feelane), `Note` (note), `Poseidon(8)` (poseidon8) |
| js4 (`circuits/v3/joinsplit/js4.circom`) | `JoinSplit2(20)` (joinsplit2), `Bool` (bool), `FeeLane` (feelane), `Note` ×3 (note), `Range(64)` (range64), `Poseidon(5)`, `Poseidon(9)` |
| js4c (`circuits/v4/joinsplit/js4c.circom`) | `JoinSplitC(20)` (joinsplitc), `FeeLane` (feelane), `CapId`, `CapState` ×2, `CapNul`, `CapParams`, `CapStep`, `CapCt` (cap*), `NotePk` (notepk), `Note` ×3, `Bool` ×2, `IsEqual` ×2, `Range(64)` ×3, `Poseidon(4, 5, 12)` |
| loan_action (`circuits/v4/loan_action/loan_action.circom`) | `JoinSplit2(20)`, `EcdhBlind` ×3 (ecdh), `FeeFlat` (feeflat), `Interest`, `CollFor`, `ValueAt` ×2, `OverLine` ×2, `Min184`, `LockV4` (lockv4), `CollLockNote` (colllockv4), `DummyNull`, `PadLeaf` ×3, `OutBlind(0/1)`, `DeadlineEarly` (deadline), `RateSumLe` (ratesum), `Bps10k` ×6, `DivRem(64/80)`, `StateCfg`, `StateCover` ×2, `StateLeaf` ×2, `StateRound` ×2, `TermsOuter` ×2, `TermsRest` ×2, `MerkleProof(20)` ×3 (merkle20), `NotePk`, `Note` ×6, `Poseidon(2,3,4,5,8,12,16)`, `PoseidonEx(16,·)`, `PoseidonEx(5,·)`, `ForceEqualIfEnabled` ×3 (forceeq), `IsEqual` ×12, `IsZero` ×4, `LessThan(14/64)`, `LessEqThan(64/65)`, `Num2Bits(32/55)`, `Range(64)` ×14 |
| FeeLane (`circuits/v3/lib/fee_lane.circom`, inside deposit, js4, js4c) | `EcdhBlind` (ecdh), `DivRem(64)` (divrem64), `Num2Bits(14/64/78)`, `LessThan(64)`, `LessEqThan(14/78)`, `IsZero`, `Poseidon(2,3,9)` |
| JoinSplit2 / JoinSplitC | `MerkleProof(20)`, `Note`, `NotePk`, `Poseidon(3)` ×2, `IsEqual`, `ForceEqualIfEnabled`, `Bool` (JoinSplitC) |

circomlib widths without their own wrapper (`Num2Bits(n)`, `LessThan(n)`, `LessEqThan(n)` at the widths above) are Det
by the standard argument: `Num2Bits(n)` bits are unique for n ≤ 253 (`2^253 < p`; `bitify.circom:32-38`), and
`LessThan(n)` is `Num2Bits(n+1)` of a linear expression (`comparators.circom:89-99`). The wrappers `n2b32/55/253`,
`lt14/64`, `le64/65` check sample widths of the same templates.

## 4. Every piece Picus does not report `safe` in default mode, with why it is harmless or what it still needs

Standing decision 2 asks for every intermediate Picus reports underconstrained, with a one-line reason. The `--strong`
list is `UNDERCONSTRAINED.md`; this table is the default-mode (output) list, which is what the gate reads.

| Piece | Default verdict | Reason it is harmless / what is open |
|---|---|---|
| `e2m` (`Edwards2Montgomery`) | `unsafe` at `in = (0, -1)` | exceptional input `x = 0` (v free). Inside `EcdhBlind` the point is on the curve, not the identity and in the prime-order subgroup, so x ≠ 0 there (§5) |
| `m2e` (`Montgomery2Edwards`) | `unsafe` at `in = (0, 0)` | exceptional input `v = 0` (2-torsion). Not reachable from a prime-order point (§5) |
| `mdouble` (`MontgomeryDouble`) | `unsafe` at `v = 0` | doubling denominator `2Bv = 0` (2-torsion). Not reachable (§5) |
| `maddsafe` (`MontgomeryAddSafe`) | `unsafe` at `in1 = in2`, `v = 0` | the inner doubling at a 2-torsion point. Not reachable (§5) |
| `capstep` | `unknown` (cvc5 5 s, 28 s) | escalated: **`safe`** with cvc5 60 s (20 s, 379 MB). Closed |
| `pow10_36` | `unknown` (cvc5 5 s, 752 s) | escalated: **`safe`** with cvc5 60 s (768 s, 282 MB). Closed |
| `babyadd` (circomlib `BabyAdd`) | `unknown` (cvc5 5 s) | cvc5 60 s `unknown` (125 s); z3 `safe` (5 s) is **not accepted** (§4a). Open; covered by the §5 written argument (L0 row `BabyAdd`: unique when `1 ± dτ ≠ 0`, which completeness gives on the curve) |
| `bitmulsafe` | `unknown` (cvc5 5 s, 163 s) | cvc5 60 s `unknown` (1,927 s); z3 `safe` (7 s) is **not accepted** (§4a). Open; covered by §5 (`ARG-GLUE-2-SIX` gap3, `bitmulsafe` model) |
| `feeflat_cut` | `timeout` at 1,800 s (3.6 GB) | open |
| `babypbk`, `segmul105`, `segmul148`, `escmulsafe253`, `ecdh`, `feeflat` | `timeout` at 3,600 s, both modes (1.5-3.4 GB) | the Dec 6 runs gave `timeout` at 21,600 s too; their Det argument is the written one of §5. Open until the outside reviewer signs it |
| `feelane` (new wrapper, `FeeLane`) | `timeout` at 3,600 s, both modes (3.1-3.3 GB) | `FeeLane` = `EcdhBlind` + ranges, `DivRem(64)`, comparators, `IsZero`, Poseidon; Det by §2 from those pieces (Poseidon 2/3/9 default `safe`; `Num2Bits`, comparators by the §3 width note; `DivRem` has no outputs; `ecdh` is §5). No `<--` in `fee_lane.circom` (G1). The walk over its 24 instances in dependency order is generated in `COMPOSITION.md`, "FeeLane, one level down" (Dec 15 item 2) |

### 4a. A `safe` from z3 is not evidence (measured false `safe`)

P4.2.2's escalation ends with `--solver z3`. On Picus v1.0.3 that rung returned **`safe` for a circuit that is plainly
underconstrained**: `logs/step5/z3dbg/m32.circom` is `Num2Bits(32)` on `a` and `b`, `LessThan(32)`, and
`out <== sel·(a - b) + b` with `sel` a free bit (`sel <-- 1; sel·(1 - sel) === 0`). `a = 0, b = 1, sel ∈ {0, 1}` gives two
outputs, and `snarkjs r1cs print` shows `sel` in exactly those two constraints. Picus `--solver z3` (5 s and 60 s)
prints "The circuit is properly constrained" (debug log `m32.z3.debug.log`: `[solver] checking 1 … verified`,
`weak uniqueness: safe`); the same file at 64 and 184 bits does the same with z3 60 s; cvc5 at 5 s and 60 s says
`unknown`. The smaller `t1.circom` (no `Num2Bits`) is `unsafe` under both solvers.

Consequence: **every `safe` reached only on the z3 rung is treated as `unknown` here** (babyadd, bitmulsafe), and the
P4.2.2 escalation should end at cvc5 (ruling R1, approved on Dec 15). A second measured case: the planted
fault `fr-floor-in-free` (a free `atFloor.in[1]`) got cvc5 `unknown` and `timeout`, then z3 `safe`
(`verdicts/fault-fr_floor-fr-floor-in-free.default.z3.5000.json`). It also matters for any earlier verdict that came from
z3. The tool's README says z3 "does not have a finite field theory" (`/Picus/README.md:158-163` in the image).

## 5. The curve pieces: a written argument, not a Picus verdict

`ecdh`, `escmulsafe253`, `segmul105`, `segmul148`, `babypbk` and `feeflat` carry a per-piece written Det argument in the
Dec 6 audit packet, committed as `ARG-GLUE-2-SIX.md` in this directory and revised for the review's §5 review
(D1-D6). `FeeLane` is in that argument too (ARG §6.6): deposit, js4 and js4c reach the curve pieces only through it, and
its other outputs are the composition lemma on `Num2Bits`, the comparators, `IsZero` and Poseidon, with `DivRem` carrying
no outputs (R3, `R3-DELETIONS.md`). The file's sha256 is `01132a6d6be104cfd1a299931c9b26f1a9f0155bdf76ba71157330b1a496b82e`, pinned in `../TRUST-LEDGER.md` (Dec 6 text
`1ce774b86cebe3257f57eb5963080da4b953dc7fd4337c84852b5db063e027e6`). Its line numbers are
at `275a084893e15578dd62237de6f4a67fea0d9c5c`, and its scripts, inputs, outputs and the ECPP certificates are committed in
`../evidence/arg-glue-2-six/` (sha256s in that folder's `SHA256SUMS` and in the ledger). It is the audit packet
for the outside reviewer; §2 lemma L0 lists each `<--`
hint, its pin and the exact inputs where it is not unique; §3-§7 show `EcdhBlind` never feeds those inputs; §8 checks it
on the real R1CS with a concrete-input propagation and two negative controls; §9 lists its dependencies: `l` prime by an
ECPP certificate, twisted-Edwards completeness cited not derived, and the maintainer trap D4 that `EscalarMulSafe` is Det
only behind `EcdhBlind`'s checks, now the test `circuits/v4/test/curve-callers.test.mjs`).

The library files it reads have the same sha256 as on Dec 6 (full values in the ARG §0 table and `../TRUST-LEDGER.md`,
measured Dec 15 with `sha256sum`), and circomlib is still 2.0.5.

The Picus counterexamples measured in this run (`e2m`, `m2e`, `mdouble`, `maddsafe`, §4) are exactly the exceptional
inputs that packet's lemma L0 predicts. That agreement is evidence for L0, not a proof of the reachability part.

Under standing decision 1 this is a **written manual proof**: it passes the gate only with the outside reviewer's
sign-off, which it does not have yet.

## 6. What Picus cannot catch here, by construction

Of the 27 constraint-deleting mutants in `circuits/v4/joinsplit/mutants.mjs` (`JS4C_MUTANTS` filtered to edits that only
delete a line holding `===` or `<==`), most delete a **check** of the form `flag * (a - b) === 0`. After such a
deletion every signal is still a function of the inputs, so Det holds and Picus correctly says nothing. P4.2.4 item 3's
wording ("every constraint-deleting case ... yields unsafe") cannot be met by Picus for those cases; they are caught by
the witness mutant runner instead (`R3-MAP.md`).

Picus does **not** reliably catch output-freeing faults in these circuits either. Every planted fault that frees an
output in a piece with Poseidon or a wide bit decomposition in its cone came back `unknown` or `timeout`: `note`,
`merkle20`, `joinsplit2`, `joinsplitc`, `capstate`, `stleaf`, `lockv4`, `min184`, `capstep`, `ratesum`, and the whole
deposit, js4 and membership_v4 runs (PLANTED-FAULTS.md). The `mux2safe` catch shows the tool works on a small cone; it
does not show that the gate's fault detection is met. That is carried by the witness mutants, KATs and Move agreement
(§0).

## 7. Planted faults

See `PLANTED-FAULTS.md` (per fault: circuit, edit, mode, Picus result, caught = `unsafe` only).

## 8. R2: membership_v4 and funds_read split into pieces with outputs (second pass, Dec 15)

Ruling R2 (proposal followed until the review answers): with no public outputs, Det of these two circuits is vacuous, so
their main-template logic is cut into pieces whose **outputs are the main template's own intermediates**.

**How the pieces are made.** `split-main.mjs` copies anchor-checked line ranges of the real main template
(`MembershipV4`, `circuits/v4/membership/membership_v4.circom`; `FundsRead`, `circuits/v3/funds_read/funds_read.circom`)
into `circuits/v4/picus/<piece>.circom`, declares the main inputs a piece reads as its inputs, and exports the listed
intermediates as outputs. It fails unless every statement of the main body (other than `signal input`) lands in
exactly one piece or in the list of checks below; `node formal/circuits/split-main.mjs --check` prints
`split pieces current: 12` on this branch. `plant-faults.mjs` regenerates the pieces after editing the source, so a
fault planted in the real circuit reaches its piece (each of the eight faults below changes exactly one line of
exactly one piece, measured on the server).

| Piece | Source lines (main template) | Outputs | Default | Strong |
|---|---|---|---|---|
| `mem_cred` | `commit = Poseidon(3)` … `msg.inputs[4]` | `commit.out`, `msg.out` | `safe` | `safe` |
| `mem_sig` | `BabyCheck` … `sig.M` (`msg.out` read as input `msgOut`) | none (EdDSA checks only) | `safe`, vacuous | `timeout` (3,601 s, 1,559 MB) |
| `mem_tag` | `t = Poseidon(5)` … `t.inputs[4]` | `t.out` | `safe` | `safe` |
| `mem_domset` | domain set check; `domainIsKeeper` … `keeper` | `domainGap`, `keeper` | `safe` | `unsafe` at `IsZero.inv` only (UNDERCONSTRAINED.md) |
| `mem_domrange` | `zero`, `domainLimit`, the `Num2Bits(8)` and `LessThan(8)` checks of domain and role | none | `safe`, vacuous | `safe` |
| `mem_expiry` | `Num2Bits(64)` on expiry, horizon, epoch; `notExpired` | none | `safe`, vacuous | `safe` |
| `mem_ctx` | `c = Poseidon(6)` … `c.inputs[5]` | `c.out` | `safe` | `safe` |
| `fr_owner` | `NotePk`, `Note`, `MerkleProof(20)` wiring | `owner.pk`, `note.out`, `tree.root` | `safe` | `safe` |
| `fr_nonzero` | `zero = IsZero()` on `amount` | `zero.out` | `safe` | `unsafe` at `IsZero.inv` only |
| `fr_floor` | `minR = Num2Bits(64)`, `atFloor = LessEqThan(68)` | `atFloor.out` | `safe` | `safe` |
| `fr_commit` | `commit = Poseidon(9)` over the fee opening | `commit.out` | `safe` | `safe` |
| `fr_bind` | `bindLoSq`, `bindHiSq` | both | `safe` | `safe` |

All cvc5 5 s; times and memory in `verdicts/SUMMARY.md` (every run under 10 s except `mem_sig` strong).

**Checks left to the composition** (`split-main.mjs` `checks`): membership_v4 `tag === t.out`, `role === keeper`,
`ctx === c.out`; funds_read `tree.root === root`, `zero.out === 0`, `atFloor.out === 1`, `commit.out === fee_commit`.

**Claim.** In any two satisfying assignments of the whole circuit that agree on all of its inputs (public and private),
every main-template intermediate and every component output above agrees.

**Proof.** The pieces are main-template code verbatim, so each piece's constraints are a subset of the whole circuit's.
Take the pieces in the order above: each piece's inputs are main inputs, except `mem_sig`'s `msgOut`, which is
`mem_cred`'s output. By each piece's default `safe` its outputs agree; by its strong `safe` all its signals agree, except
the `IsZero.inv` hints named above, which no output reads. The checks only remove assignments (§2 G4). ∎
**Exception:** `mem_sig` has no outputs and its strong run timed out, so the internals of circomlib's
`EdDSAPoseidonVerifier` (curve arithmetic with Montgomery `<--` hints) are not shown unique by Picus. None of them feeds
another piece or a check outside `mem_sig`; what matters there is that the verifier accepts only valid signatures,
a circomlib property outside Picus.

**What it gives, and what it does not.** It closes the gap the first pass found: no intermediate of these two main
templates is free once the prover's inputs are fixed, so no check can be met through a free signal (the faults below show
Picus sees such a signal at once). It says nothing about whether the checks state the intended relation (a deleted check
keeps Det, §6): that is the semantic specs' job (`SEMANTIC-SPECS.md`) and, for membership_v4, the Move agreement run
(`logs/step5/agree/`). `mem_sig`'s soundness is circomlib's `EdDSAPoseidonVerifier` with `enabled = 1`, plus the
`BabyCheck` on R8.

**Planted faults (each edits the real source; caught = `unsafe`).** membership_v4: `mem-keeper-in-free`
(`domainIsKeeper.in <--`), counterexample `domain = 1`, `keeperOut` 0 vs 1; `mem-gap-free` (`domainGap <--`),
`domain = 3`, `domainGapOut` 0 vs 1. funds_read: `fr-zero-in-free` (`zero.in <--`), `amount = 0`, `zeroOut` 0 vs 1 (the
zero-amount check bypassed); `fr-bindlo-free` (`bindLoSq <--`), `bindLo = 0`, `loSq` 0 vs 1. All four `unsafe` at
cvc5 5 s in under 10 s. The faults whose cone holds Poseidon or a wide bit decomposition are listed in
`PLANTED-FAULTS.md` with their (not caught) results, as in the first pass.

## 9. The review's review of §5 (Dec 15): deposit, js4, js4c, loan_action

Twelve points, answered in order. Line numbers are at `main` `3e196e06e827e5c794df7180c23606a1b698a71a` (circuits unchanged on this branch). EB =
`circuits/v3/lib/ecdh_blind.circom`, EMS = `circuits/v3/lib/escalarmul_safe.circom`, FF = `circuits/v3/lib/fee_flat.circom`,
FL = `circuits/v3/lib/fee_lane.circom`, CL = circomlib 2.0.5. The full written argument for the curve pieces is the Dec 6
packet `ARG-GLUE-2-SIX.md` (the audit packet); §9.3 restates every condition it uses with today's parent lines.

### 9.1 Verdict table per piece (point 1)

`PIECES.md`, generated by `glue-tables.py` from the wrappers and `verdicts/*.json`: one row per run with piece,
template(params), every parent instantiation `file:line`, mode, solver and query timeout, verdict, wall time and log
path. A z3-only `safe` is printed as `unknown (z3-only safe, R1)`. The R2 split pieces are in §8.

### 9.2 Composition in dependency order (point 2)

`COMPOSITION.md`, same generator: for each of deposit, js4, js4c and loan_action, every component instance of the main
template in dependency order, the line that instantiates it, the lines that wire its inputs, and what feeds them: main
inputs, or instances earlier in the list (reached through main-level `<==` signals). The generator stops with
`NO ORDER` on a cycle; none was found. Together with G1-G4 (§2) this is the walk of the composition lemma written out.

### 9.3 The curve chain (point 3)

Callers: deposit, js4 and js4c through `FeeLane` (`deposit.circom:40`, `js4.circom:86`, `js4c.circom:174`), which
instantiates `EcdhBlind` at FL:118-123; loan_action through `FeeFlat` (`loan_action.circom:567`; FF:74-79) and directly
at `d1` (`:588`), `d2` (`:592`) and `d3` (`:1026`). `EcdhBlind` is the only caller of `EscalarMulSafe` (EB:80), and
`EscalarMulSafe` the only caller of `SegmentMulSafe` (EMS:149, `SegmentMulSafe(nseg)` with `nseg` 148 then 105,
EMS:137-138; `PIECES.md` lists `segmul148`/`segmul105` as wrapper-only because the parent passes `nseg`, not a literal).
`PIECES.md`'s parent column shows `EscalarMulSafe(253)` only at EB:80 and `EcdhBlind()` only at FF:74, FL:118 and
loan_action 588, 592, 1026.

**`ecdh_cut` proves only the frame.** It replaces `BabyPbk` and `EscalarMulSafe` by free inputs `cutAx`, `cutAy`, `cutSx`
(mechanical diff in 9.6), so its `safe` covers EB's checks and wiring, not `Ex`, `Ey`, `Sx`. Those need either `babypbk`
and `escmulsafe253` `safe` under cvc5, or `segmul148` and `segmul105` `safe` plus the joins EMS:157-174 argued. Status:
first pass `timeout` at 3,600 s for all four (cvc5 5 s); a cvc5 60 s escalation of all four is running on the build
server (§9.12, `verdicts/SUMMARY.md` when it ends). Until one route decides, they rest on the written argument below.

**Conditions, and the parent line that guarantees each** (hint table: ARG-GLUE-2-SIX §2 L0, lines re-read here):

| Template (hint) | Unique iff | Guaranteed for every call by |
|---|---|---|
| `Edwards2Montgomery` (CL montgomery:34-35) | `y ≠ 1` and `x ≠ 0` | input is `Pub` or `2^148·Pub` with `Pub ∈ L \ {O}`: EB:42-44 on curve, EB:46-48 not identity, EB:54-67 `Pub = 8·P'` with `P'` on curve (prime-order subgroup); on `L \ {O}`, `x ≠ 0` and `y ≠ 1` |
| `MontgomeryDouble` (CL montgomery:137-138) | `v ≠ 0` makes `λ` unique; `λ` is free only if `v = 0` and `3u²+2Au+1 = 0` together, and no curve point has both (A, B from :126-130) | every doubled point is `e2m(2^t·Pub)` for `Pub ∈ L \ {O}` and some `t ≥ 0`. `l` odd prime does not divide `2^t`, so the Edwards point is not `O`; `L` has no order-2 point, and the only Edwards point with Montgomery `v = 0` is the order-2 point `(0,−1)`. Calls: segment 0 exponents `0..146` (EMS:92-106), segment 1 exponents `148..251` (base `2^148·Pub`, EMS:157-165), the join doubles `2^147·Pub` (EMS:157-161), the inner double (EMS:36-38) sees one higher exponent, up to `252`. Checked against circomlib 2.0.5 `montgomery.circom` (sha256 in ARG §0). The old row "`i ≤ 252 < log2 l`" is false (`2^251 > l`) and is not the reason |
| `MontgomeryAddSafe` (EMS:29-31) | always (`sameX` fixes `λ = 0` at `dx = 0`) | no condition; in addition, inside `SegmentMulSafe` its operands `2^(i+1)·M`, `k_i·M` never share `u` (`k_i + 2^(i+1) < 2^148 < l`), so `out` is the addition branch |
| inner `MontgomeryDouble` of `MontgomeryAddSafe` (EMS:36-41) | `v(in1) ≠ 0`, used only when `sameX = 1` | `sameX = 0` on every call above, and `v ≠ 0` anyway |
| `Montgomery2Edwards` (CL montgomery:53-54) | `v ≠ 0`, `u ≠ −1` | input `k·M`, `1 ≤ k < 2^148 < l`, in `L \ {O}`; no Montgomery point has `u = −1` |
| `BabyAdd` (CL babyjub:45, :48) | `1 ± dτ ≠ 0` | both operands on the curve (complete addition law, BBJLP 2008 Thm 3.3, cited not re-derived) |
| `Num2Bits(253)` (EB:77-78) | always (`2^253 < p`) | — |
| EB `pPrimeX`, `pPrimeY` (EB:52-53) | never: 8 values `P' + T`, `T ∈ E[8]` | reaches no output (9.4) |

Intermediate points: segment 0's accumulator is `k·M` with `1 ≤ k ≤ 2^148 − 1`, the doubler chain is `2^i·M`
(EMS:92-109); segment 1 starts at `2^148·Pub` (EMS:157-165, `zeropoint = 0` because `Pub.x ≠ 0`, EMS:144-155); the join
`BabyAdd` (EMS:159, :166-174) adds two curve points. So every intermediate meets its row (ARG-GLUE-2-SIX §3.3, §4.3; its
mechanical propagation on the R1CS fixed every output wire on 2-7 inputs per piece and failed on two planted mutants).

`BabyPbk` (CL babyjub:86-107) uses `EscalarMulFix(253, Base8)` (CL escalarmulfix:235) with circomlib's unpatched
`MontgomeryAdd` (pin CL montgomery:102-103, unique iff `u1 ≠ u2`). No cvc5 verdict yet (escalation running). The
no-collision argument: every add in it combines known multiples `k1·Base8`, `k2·Base8`; an exhaustive symbolic check
over all `e ∈ [0, 2^253)` (680 adds, 87 doubles, 7 conversions) finds `k1 ≡ k2 (mod l)` at no add (ARG-GLUE-2-SIX §5.3,
`gap4_babypbk.py`). It finds `k1 ≡ −k2` at one add for 16 scalars, which has no witness (liveness, not Det).

### 9.4 Harmless free values, named (point 4)

- `P'` (EB:52-53): 8 values, `P' + T` for `T ∈ E[8]`; `d1`, `d2` inherit them, `d3 = 8P'` does not, and only `d3`'s
  outputs are used, in `===` against `Pub` (EB:66-67). No path to `Ex`, `Ey`, `Sx`.
- `IsZero.inv` (CL comparators:30) when its input is 0; `out` stays unique (`:32-33`). Control: the `iszero` strong run,
  `unsafe` with counterexample `in = 0`, `inv` differing (first pass 2 s; re-run Dec 15 as the control, 5 s, which is the
  record now in `verdicts/iszero.strong.json`, log `logs/step5/picus/iszero.strong.log`).

### 9.5 Templates with no outputs (point 5)

Picus default mode checks nothing in these; their default `safe` is vacuous (`PIECES.md` marks each such row:
`bool`, `bps10k`, `divrem64/80/96`, `forceeq`, `notidentity`, `range32`, `range64`, `u64`). What covers them:

| Template | Used by | Strong verdict | What carries it (R3) |
|---|---|---|---|
| `DivRem(nb)` | FL:64-68; loan_action `divT` (`:704-708`), `divK` (`:726-730`) | `unknown` (64/80/96) | the range argument at `divrem.circom:6-11` and the KATs / witness mutants (9.11) |
| `Range(nb)`, `U64` | every amount range | `safe` (`range64`, `range32`, `u64`) | `Num2Bits`, unique for `nb ≤ 253`; deleted range: `R3-MAP.md` (`value-range-off`, `relayer-fee-range-off`) |
| `Bool` | `js4.circom:79`, `js4c.circom` `wB`, `stOutB`, JoinSplitC `stB` | `safe` | `in·(in−1) = 0` |
| `Bps10k` | loan_action ×6 | `safe` | `Num2Bits(14)` + `LessEqThan(14)` |
| `BabyCheck` | EB:42-44, :54-56 | (inside `ecdh_cut`) | the curve equation; its effect is the 9.3 conditions |
| `NotIdentity` | EB:46-48, :73-75 | `unsafe` at `IsZero.inv` only | 9.4 |
| `ForceEqualIfEnabled` | JoinSplit2/C root check, loan_action ×3 | `unsafe` at `IsZero.inv` only | 9.4; semantic: `SEMANTIC-SPECS.md` §1.4 |

A deleted check in any of these keeps Det; those faults are covered by the Move agreement and KATs (R3, approved Dec 15;
the per-mutant map is `R3-MAP.md`).

### 9.6 Cut pieces equal their sources apart from the cut lines (point 6)

`logs/step5/cutdiff/{ecdh_cut,feeflat_cut,feelane_cut}.diff`: `diff` of the template body in the source against the cut
template. Each differs only in the template name, the replaced component (`BabyPbk`+`EscalarMulSafe` in EB; `EcdhBlind`
in FF and FL) and the two reads of `Sx`; every other line is identical.

### 9.7 Scope (point 7)

Picus fixes every input of a piece, public or private. The prover's hints are such inputs: `q`, `r` (FL:35-36,
FF), `q_target`, `r_target`, `q_seize`, `r_seize`, `q_kf`, `r_kf` (loan_action). Det says the outputs are a function of
them; that the prover chose the right values is the range/KAT side (R3), not Picus.

### 9.8 FeeLane (point 8)

deposit, js4 and js4c use `FeeLane` (FL), not `FeeFlat`. Wrappers on this branch: `feelane.circom` (whole FeeLane, first
pass `timeout` 3,600 s both modes) and, new, `feelane_cut.circom`, built on the `feeflat_cut` pattern (FL with
`EcdhBlind` replaced by `cutEx`, `cutEy`, `cutSx`; diff in 9.6). The review then ruled the cut optional (§4 already gets
Det(FeeLane) from the lemma: `FeeLane`'s components are `safe` pieces or covered by the §3 width note, plus `ecdh`), so
the default run was stopped at 5,687 s, 3.3 GB without a verdict (`verdicts/feelane_cut.default.json` reads `error`:
killed, not a result). The strong run (cap 7,200 s) returned `unknown` at 5,868 s, 4.2 GB (`/root/p5/logs/reviewB.out:3`,
`verdicts/feelane_cut.strong.json`); it carries no weight either way.

### 9.9 js4c inherited checks (point 9)

`stIn` is wired to JoinSplitC's `stOn` (`js4c.circom:155`), made boolean there (`joinsplit_c.circom:42-43`); js4c uses it
at `:120` (`plain·stIn = 0`), `:123` (`isAgent·(1−stIn) = 0`) and `:230` (`newSeq`). `CapStep` leaves `capAct`, `capWin`,
`winLen_s`, `expiry_s` to its caller (`cap.circom:119`); js4c ranges them in `CapParams` (`js4c.circom:210-214`; `U64`,
`U64`, `Range(32)`, `U64` at `cap.circom:51-58`) and feeds the same main signals to `step` (`js4c.circom:216-220`).
`spend = isAgent·(inAmount[0] − outAmount1)` (`js4c.circom:208`), so it is 0 outside agent mode.

### 9.10 colllock (point 10)

loan_action uses V4's `CollLockNote` (`circuits/v4/lib/lock_v4.circom:51-74`). The wrapper `colllockv4.circom` includes
that file; `colllock.circom` includes the V3 one (`circuits/v3/lib/lock.circom:89`). Both compile to the same r1cs,
sha256 `9833918b168e7e4c830ee14d6be2928f0ab6173decd63d04d4a8a432a5f2ee05` (`verdicts/colllock.default.json`,
`verdicts/colllockv4.default.json`), both `safe` in both modes. The template text is identical too:
`circuits/v4/test/loan-action-ref.test.mjs:551-554` asserts it ("lock_v4.circom's CollLockNote is V3's, line for line").

### 9.11 DivRem in loan_action (point 11)

`divT = DivRem(80)` (`loan_action.circom:704-708`) and `divK = DivRem(64)` (`:726-730`) have no outputs; `q_target`,
`r_target`, `q_kf`, `r_kf` are prover inputs (9.7). They are R3 items: covered by the range argument of
`divrem.circom:6-11` and the loan_action KATs (first pass: 0/119 mismatches, `logs/step5/la.crosscheck.txt`), not by Picus.

### 9.12 maddsafe and bitmulsafe (point 12)

The earlier runs (server 179014475) went past 3,600 s. This pass: `maddsafe` decided fast, `unsafe` in both modes
(4 s, 2 s) at the exceptional input `in1 = in2` with `v = 0` (§4), which 9.3 shows is never fed. `bitmulsafe` is
`unknown` under cvc5 5 s (163 s) and cvc5 60 s (1,927 s); z3's `safe` is not accepted (R1). What replaces a Picus
verdict for both is the 9.3 argument (ARG-GLUE-2-SIX §3.3 step 2 covers `BitMulSafe` under its inputs). Escalation jobs
started Dec 15 ~01:20Z on the build server (cvc5 60 s, cap 14,400 s each): `babypbk`, `segmul148`, `escmulsafe253`,
`segmul105`; plus the `iszero` strong control (done) and `feelane_cut` (9.8). All four escalations ran to the wall cap and are recorded as
`timeout` (`/root/p5/logs/reviewA.out:3-4`, `/root/p5/logs/reviewB.out:1-2`; `verdicts/*.default.cvc5.60000.json`;
`exit=timeout`, wall 14,401-14,402 s, `/root/p5/vb/{babypbk,escmulsafe253,segmul105,segmul148}.default.cvc5.60000.log:1`;
`run-picus-new.sh:30` sets `timeout` only when the container is still running at the cap). Inside each run, cvc5 query
processes reached the 5 GiB container cap and were OOM-killed (`oom=true` is Docker's flag for any OOM kill in the
container, `run-picus-new.sh:34`; peak 5368709120 bytes = limit; kernel log from 07:01Z Dec 15 (earlier rotated): 1,625 cvc5 kills in container 3c760c35406c during segmul105 (last 10:14:21Z) and 1,864 in 6f36451f97a1 during segmul148 (last 10:54:17Z); babypbk and escmulsafe253 ended before 07:01Z, so
no kernel-log evidence is left for them), so their queries did not get their 60 s, and the §5 written argument still
carries them.
