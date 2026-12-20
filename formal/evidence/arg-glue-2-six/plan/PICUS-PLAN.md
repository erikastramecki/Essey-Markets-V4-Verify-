# Picus for loan_action: a decomposition that can finish (stream V4D, 2026-12-03)

Labels: MEASURED (a run, with its log), READ (source at file:line), Estimate (not measured), UNVERIFIED.
Paths `Q2/` = `streams/Q2-server/`, `src` = `circuits/` in the V4A worktree.

## 1. What the batch shows, and where it stalled

- MEASURED: whole circuit, default mode, 132,650 constraints: no verdict at the 3,600 s kill; 18 per-`act` copies: no
  verdict at 1,200 s each (Q2/RESULTS-V4A.md section 8, Q2/logs/picus/la.def.log, act0..17.log). The per-`act` copies
  were still 132,650 constraints (Q2/logs/picus/acts.counts): circom's default level does not fold `var act` through
  `IsEqual`, so they were the same problem 18 times, run six at a time beside the whole-circuit run on 8 vCPU.
- MEASURED: Picus prints nothing until it ends (every log is the `start` line, then `time -v`), so the logs cannot say
  where it stalled.
- MEASURED, same image and command: `item_release` at `--O0`, 20,909 constraints, a depth-20 `MerkleProof` plus
  Poseidon(3)/(6) and note templates: "properly constrained" in 2.75 s wall including container start
  (Q2/logs/picus/ir.o0.log); `Range(64)` in about 1 s (u64.o0.log). So Poseidon chains and Merkle paths are not the
  bottleneck at this size.
- READ: what loan_action has that item_release lacks: three `EcdhBlind` (src/v4/loan_action/loan_action.circom:542,
  :546, and the one inside `FeeFlat` at src/v3/lib/fee_flat.circom:74), each a 253-bit `BabyPbk` (circomlib
  `EscalarMulFix`) plus a 253-bit `EscalarMulSafe` whose Montgomery additions carry `<--` hints
  (src/v3/lib/escalarmul_safe.circom:29) and a doubling fallback; a `<--` hint pair for the cofactor check
  (src/v3/lib/ecdh_blind.circom:52-53); `ValueAt`/`CollFor` with `Pow10` and 184-bit ranges; about 30 comparators.
- Inference (UNVERIFIED until section 4 runs): the stall is in the curve arithmetic. The hints there are unique only
  away from exceptional points (dx = 0 in an addition, y = 0 in a doubling, x = 0 / y = 1 in the Edwards-Montgomery
  maps; src L-f3lint/LINT.md:174-177 lists each), which an SMT query over 253 chained additions cannot decide, so each
  query runs to its 5,000 ms timeout and there are thousands of them.

## 2. The decomposition

Every distinct template instance that loan_action's main template instantiates, checked alone as `component main`
(wrappers in `streams/V4D/picus/`, one file each, `--O0 --sym` as the Picus README recommends, L-f3lint/UNKNOWNS.md:16).
The list is complete against the main template: `grep -o "component .* = [A-Za-z0-9_]*(...)"` over loan_action.circom
gives 42 distinct instances (run in this stream); the ones with no output (`Range`, `Bps10k`, `ForceEqualIfEnabled`,
`DivRem`) have nothing for the default mode to check and appear only in the strong runs of their parents.

| Tier | Pieces (wrapper names) | Constraints | Wall limit | Estimate per piece |
|---|---|---|---|---|
| A, hashes and leaves | poseidon1..14 (the 12 arities used), note, notepk, padleaf, dummynull, lock5, colllock, termsrest, termsouter, stround, stcover, stcfg, stleaf, outblind0/1 | tens to about 1,000 each (Estimate) | 600 s | under 10 s each (from item_release's 2.75 s for 20,909) |
| A, paths | merkle20, joinsplit2 (two depth-20 paths + notes) | about 5,000 and 11,000 (Estimate) | 600 s | under 30 s |
| A, comparators and arithmetic | isequal, iszero, lt14, lt64, le64, le65, n2b32, n2b55, n2b253, interest, valueat, collfor, overline, min184, deadline, ratesum | 2 to about 1,500 (Estimate) | 600 s | under 60 s; valueat/collfor (184-bit products) may need the 600 s |
| cut | ecdh_cut (EcdhBlind with `BabyPbk` and `EscalarMulSafe` outputs made inputs), feeflat_cut (FeeFlat with the ECDH outputs made inputs) | about 2,000 and 1,000 (Estimate) | 1,800 s | under 5 min |
| B, curve | babydbl, babyadd, e2m, m2e, mdouble, maddsafe, bitmulsafe, segmul105, segmul148, babypbk, escmulsafe253, ecdh, feeflat | 4 to about 4,000 for the small ones; segment/ladder/ecdh about 3,000 to 12,000 (Estimate) | 3,600 s | small ones: seconds, but a verdict of `unsafe` at an exceptional point is EXPECTED (see 3.3); segment and ladder: may not finish |

Every piece runs twice: default (outputs, L3.1 as written at e06cb116-ESSEY-V4-SCOPE.md:335) and `--strong`
(every signal, the F3 definition (a) at :306). Total wall time with 6 parallel jobs (Estimate): tier A about 15 min,
cut about 30 min, tier B up to 2 h 30 min if half the pieces run to the limit; about 3 h 15 min for `all`.

## 3. How the pieces join: the glue argument (an argument, not a proof)

### 3.1 Statement

Write Det(T) for: any two assignments that satisfy all constraints of template instance T and agree on T's input
signals also agree on T's output signals (Picus default mode on T as main). Write DetS(T) for the same with "all of
T's signals" in place of "output signals" (`--strong`).

Claim. If Det(k) holds for every component instance k that the main template `LoanAction(20)` instantiates, then
Det(LoanAction(20)) holds: the seven public values are a function of the main template's inputs. With DetS(k) for every
k, DetS(LoanAction(20)) holds.

### 3.2 Why (induction over the witness order)

Facts a reviewer checks against the source:

- G1. The main template has no `<--`: `grep -n "<--" src/v4/loan_action/loan_action.circom src/v4/lib/*.circom`
  prints nothing (run in this stream). So every main-level signal is set by `<==` (constraint `x === e`) or is a
  component output, and every component input is set by `<==` from an expression over main inputs, earlier main
  signals and earlier component outputs, or from a constant (`is[i].in[1] <== i`, :196).
- G2. circom computes the witness in an order where each `<==` right side is known before its left side is set (the
  generated witness code is that order; an unassigned read is a compile error). So the main-level signals and the
  component instances form an acyclic order.
- G3. `var` expressions (the selector groups, :222-239, `selSum`, :192-199) are linear combinations of signals, not
  signals, so they add no unknown.
- G4. `===` lines (for example :200, :305, :372-379) only remove assignments; they cannot make two assignments differ.

Take two satisfying assignments σ, σ' of the whole circuit that agree on the main inputs. Walk the order of G2. A
main-level signal x with `x <== e`: e only reads earlier signals, on which σ and σ' agree, and the constraint x = e
holds in both, so σ(x) = σ'(x). A component instance k: its inputs are wired by G1 from earlier signals, so σ and σ'
agree on k's inputs; σ restricted to k's signals satisfies k's constraints (they are a subset of the whole circuit's),
and the same for σ'; by Det(k) they agree on k's outputs. The seven outputs are main-level signals (:179-184, set at
:351, :988, :786, :810, :837, :1021), so σ and σ' agree on them. The strong version is the same walk, with DetS(k)
giving agreement on all of k's internal signals too.

The same walk applies inside a piece that does not finish: `ecdh` = `ecdh_cut` + `babypbk` + `escmulsafe253`
(the cut wrapper's inputs `cutAx`, `cutAy`, `cutSx` are exactly `pbk.Ax`, `pbk.Ay`, `mul.out[0]` of
src/v3/lib/ecdh_blind.circom:69-86, and `pbk.in`, `mul.e`, `mul.p` are wired from `e`, `bits.out` and `pubX/pubY`,
inputs or earlier signals of EcdhBlind); `feeflat` = `feeflat_cut` + `ecdh` (cut inputs = `ecdh.Ex`, `ecdh.Ey`,
`ecdh.Sx` of src/v3/lib/fee_flat.circom:74-79); `escmulsafe253` = 2 segments (148 + 105) + `mdouble` + `m2e` +
`babyadd` + `iszero` (src/v3/lib/escalarmul_safe.circom:132-185); a segment = `e2m` + 147 or 104 `bitmulsafe` + `m2e`
+ `babyadd` + `Mux2Safe` (:81-129).

### 3.3 Where the argument needs more than Picus, and the honest gap

- Det for a curve piece holds only on the curve and away from its exceptional points. Alone, Picus sees all field
  inputs, so `mdouble`, `e2m`, `m2e`, `babyadd`, `maddsafe` may come back `unsafe` with a counterexample at such a point
  (y = 0 for the doubling, x = 0 or y = 1 for the maps). That is not a defect by itself: the glue then has to show the
  point is unreachable inside EcdhBlind, which checks the point is on the curve, not the identity and in the
  prime-order subgroup (src/v3/lib/ecdh_blind.circom:42-67) and maps p.x = 0 to Base8 (escalarmul_safe.circom:144-155).
  The ladder's no-collision part (no intermediate addition with dx = 0 except the doubling the Safe adder handles) is
  number theory over the subgroup order, not something Picus decides. Options, in the scope's L3.2 order
  (:336): (1) rerun those pieces with `--precondition` (format UNVERIFIED; section 4 step 0 dumps `--help`), stating
  "on curve, subgroup, not identity"; (2) this per-template split; (3) `circuits/v3/fuzz/determinacy.mjs` on
  loan_action (exists: src/v3/fuzz/determinacy.mjs; needs a witness, so the server); (4) a written per-signal waiver,
  which Decision 5 replaces with a Lean proof or the external reviewer's signed justification (:422).
- So the expected end state is: every tier A and cut piece `safe` by Picus, and the curve pieces closed either by
  Picus with a precondition or by a reviewed written argument for the exceptional points. The second is not a Picus
  result and, under :422, needs the external reviewer's sign-off before the ceremony.
- `JoinSplit2`'s root check is `ForceEqualIfEnabled` (no output); its `sumIns` and the nullifier equalities are what
  feed main, and its two `MerkleProof` outputs only enter `===`, so Det(joinsplit2) covers it.
- Det(k) is checked per instance with the same parameters as in main (`MerkleProof(20)`, `OutBlind(0)`, `OutBlind(1)`,
  `LessThan(64)` and so on). A template used with a different parameter elsewhere is a different piece.
- G1 is checked by grep, G2 by circom's compile; neither is a machine-checked lemma. This section is an argument for a
  reviewer, not a proof.

## 4. Server batch commands

```
# 0. on the build box, after the usual setup (Q2/scripts/q2-setup.sh) and `docker pull veridise/picus:v1.0.3`
cp -r <shipped>/V4D/picus ~/proto/circuits/v4/picus
docker run --rm veridise/picus:v1.0.3 bash -c 'cd /Picus && ./run-picus --help' > ~/proto/out/picus-v4d/help.txt 2>&1
# 1. tier A, then the two cut pieces, then tier B (each tier compiles its wrappers first, then runs default + strong)
bash ~/proto/circuits/v4/picus/run-pieces.sh A 6      # Estimate 15 min
bash ~/proto/circuits/v4/picus/run-pieces.sh cut 2    # Estimate 30 min
bash ~/proto/circuits/v4/picus/run-pieces.sh B 6      # Estimate up to 2 h 30 min
# 2. only for a tier B piece without `safe`: once with a 4x SMT timeout (L3.2 step 1), recorded
#    docker run ... ./run-picus --solver cvc5 --timeout 20000 /r1cs/<piece>.r1cs   (wall limit 7,200 s)
# 3. determinacy fuzz on the whole circuit at the 18 inputs (L3.2 step 3); script interface UNVERIFIED, read
#    circuits/v3/fuzz/run.mjs first
# 4. copy back ~/proto/out/picus-v4d/ (logs, counts.*.txt, verdicts.*.tsv, help.txt); no r1cs needed
```
Want: `verdicts.A.tsv` and `verdicts.cut.tsv` all "properly constrained" in both modes. Each tier B line is recorded
as it comes; a counterexample is copied back whole and goes into section 3.3's list.
