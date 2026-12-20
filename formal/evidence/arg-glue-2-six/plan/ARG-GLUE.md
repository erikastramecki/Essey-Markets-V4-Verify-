# Item 2: the glue for the Picus decomposition, with the exceptional points closed (stream X-v4batch, 2026-12-04)

This extends stream V4D's argument (`streams/V4D/PICUS-PLAN.md` section 3, "3.1 Statement", "3.2 Why", "3.3 the honest
gap") to the circuit as it is now and closes the gap the review named (§2 item 2): "show that entry never accepts an input
that reaches an exceptional point, or add the constraint". It is an argument for a reviewer, not a machine proof.

Paths (V4A worktree): LA = `circuits/v4/loan_action/loan_action.circom`; EB = `…/circuits/v3/lib/ecdh_blind.circom`;
EMS = `…/circuits/v3/lib/escalarmul_safe.circom`; CL = `…/circuits/v3/node_modules/circomlib/circuits/`. All READ.
VERIFIED marks a computation run in this stream.

## 1. The decomposition, updated for the new circuit

V4D's facts G1–G4 still hold: no `<--` in LA or `circuits/v4/lib` (`grep -n '<--'` over both prints nothing; run in this
stream), every main-level signal is `<==`, `===` only removes assignments, `var` groups add no unknowns. The induction
of V4D 3.2 then gives: if every component instance of `LoanAction(20)` is output-deterministic (Det) on the inputs the
main template can feed it, the seven publics are a function of the main inputs.

Pieces (tracked now: `circuits/v4/picus/`, runner `run-pieces.sh`): V4D's 42 instances, minus `Poseidon(11)` (no longer
used: hDel is Poseidon12, hCtx Poseidon10), plus `Poseidon(10)` (`LA:1079`), `Poseidon(16)` (`LA:1030`, `:1037`) and
`PoseidonEx(16, 16)` (`LA:1018-1026`); `StateCover` is now Poseidon6 (its piece `stcover.circom` includes the lib, so it
follows). The third `EcdhBlind` (`LA:977`) is the same template as `d1`, `d2` and the fee lane's, so the `ecdh` piece
covers it. Seven pieces carry no output (Range, Bps10k, ForceEqualIfEnabled, DivRem as V4D noted) and are judged in
`--strong` runs of their parents.

## 2. Where Det needs more than the piece alone

Run alone, a piece's inputs are free field elements. Its `<--` hints are pinned by a constraint `h · den = num`, which
fixes `h` only where `den ≠ 0`. Listing every such denominator in what LA instantiates:

| Template (source) | Hint and constraint | Denominator that must be non-zero |
|---|---|---|
| `IsZero` (CL comparators.circom:24-35) | `inv <-- 1/in` | none needed for Det: `out` is fixed in both cases; `inv` is free only when `in = 0` (a `--strong` finding, harmless: it reaches no output) |
| `Edwards2Montgomery` (CL montgomery.circom:30-40) | `u·(1-y) = 1+y`, `v·x = u` | `1 - y` and `x`: zero only at the Edwards points with `y = 1` (identity) or `x = 0` (identity, and the order-2 point `(0,-1)`) |
| `Montgomery2Edwards` (CL montgomery.circom:49-58) | `x·v = u`, `y·(u+1) = u-1` | `v` (zero only at 2-torsion) and `u + 1` (no curve point has `u = -1`: see 3.1) |
| `MontgomeryDouble` (CL montgomery.circom:122-139) | `λ·2Bv = 3u²+2Au+1` | `v`: zero only at 2-torsion |
| `MontgomeryAdd` (CL montgomery.circom:89-104), inside `EscalarMulFix` only | `λ·(u2-u1) = v2-v1` | `u2 - u1` |
| `MontgomeryAddSafe` (EMS:10-42) | `λ·dx = dy`, with `dx = 0` routed to the doubling and `dx = 0, dy ≠ 0` refused (EMS:22-31) | none for Det of the output; its inner `MontgomeryDouble` needs `v(in1) ≠ 0` |
| `BabyAdd` (CL babyjub.circom:24-50) | `xout·(1+dτ) = …`, `yout·(1-dτ) = …`, `τ = x1x2y1y2` | `1 ± dτ`: never zero for two points on the curve (3.1) |
| `EcdhBlind` cofactor hint (EB:52-53) | `P' <-- [8^-1]·Pub`, then `BabyCheck(P')` and `8·P' = Pub` (EB:54-67) | none for Det of the outputs; `P'` itself is fixed only up to the 8-torsion (8 values), a `--strong` finding that reaches no output |

So every possible non-determinism is at a curve point that is (i) off the curve, (ii) of order 1, 2, 4 or 8, or (iii)
an addition of two points with equal Montgomery `u`. The rest of this note shows LA never feeds such a point.

## 3. Why LA never reaches one

### 3.1 Two facts about Baby Jubjub (VERIFIED)

- `a = 168700`, `d = 168696` (CL babyjub.circom:37-38). Euler's criterion run in this stream:
  `a^((p-1)/2) = 1` (a is a square), `d^((p-1)/2) = p - 1` (d is not). By Bernstein–Lange (twisted Edwards
  completeness), the addition law has `1 ± d·x1x2y1y2 ≠ 0` for every pair of points on the curve, so `BabyAdd` and
  `BabyDbl` are deterministic on curve points; and the Montgomery point with `u = -1` would need `B v² = A - 2`, i.e.
  `v² = d`, which has no solution, so `Montgomery2Edwards`'s `u + 1` is never zero on the curve.
- The prime subgroup order `l = 2736030358979909402780800718157159386076813972158567259200215660948447373041` has 251
  bits (VERIFIED: `l.toString(2).length = 251`), so `2^148 < l` and `2^250 < l < 2^251`.

### 3.2 Every EcdhBlind input point is in the prime subgroup and not the identity

`EcdhBlind` itself enforces it, for every caller: `BabyCheck(Pub)` (EB:42-44), `NotIdentity(Pub)` (EB:46-48),
`BabyCheck(P')` and three doublings to `Pub` (EB:54-67: `Pub = 8·P'` with `P'` on the curve puts `Pub` in `8·E`, the
prime-order subgroup L, since `#E = 8l`, the curve order of EIP-2494, not recomputed here: UNVERIFIED), and `e ≠ 0` (EB:38-40), `e < 2^253` (`Num2Bits(253)`, EB:77-78), and
`E = e·Base8 ≠ identity` (EB:69-75), which excludes `e ≡ 0 (mod l)` and so also `e·Pub = identity`. LA's four
instances get `Pub` from: the fee config's `(tX, tY)` (inside `FeeFlat`), `(encX, encY)` or Base8 (`LA:546-549`),
`(encXOld, encYOld)` or Base8 (`LA:550-553`), and `(kX, kY)` (`LA:977-980`). Whatever the prover puts there, a witness
exists only if that point is in `L \ {O}`.

### 3.3 `EscalarMulSafe(253)` on `P ∈ L \ {O}` (EMS:132-185)

- `zeropoint` (EMS:144-155): `P.x = 0` only at `O` and the order-2 point, both excluded by 3.2, so the segment base is
  `P` itself.
- Segment of `n ≤ 148` bits on base `Q ∈ L \ {O}` (EMS:81-129): `Edwards2Montgomery(Q)`: `Q.y ≠ 1`, `Q.x ≠ 0`
  (3.2). The doubling chain holds `2^i·Q` for `i < n`, all in `L \ {O}` (L has odd prime order, so doubling never
  reaches `O` or 2-torsion); `MontgomeryDouble` sees `v ≠ 0`. The accumulator after bit `i` is `k_i·Q` with
  `1 ≤ k_i ≤ 2^(i+1) - 1` (it starts at `Q`, EMS:95-96, and adds `2^j·Q` for set bits). The adder at bit `i` gets
  `2^(i+1)·Q` and `k_i·Q`; equal `u` means `k_i ≡ ±2^(i+1) (mod l)`. Both `k_i` and `k_i + 2^(i+1)` lie in
  `(0, 2^(i+2)) ⊆ (0, 2^149)`, below `l`, so neither congruence holds: `dx ≠ 0` at every adder, the doubling branch of
  `MontgomeryAddSafe` is never taken and its refusal branch is never hit. `Montgomery2Edwards` of `k·Q` with
  `1 ≤ k < 2^148` sees a point of `L \ {O}`: `v ≠ 0`, `u ≠ -1`. The final `BabyAdd(·, -Q)` (EMS:115-119) is on curve
  points: deterministic by 3.1.
- Between segments (EMS:157-175): the next base is `MontgomeryDouble(2^147·Q) = 2^148·Q ∈ L \ {O}` (`2^148 < l`), then
  `Montgomery2Edwards` (fine as above) and `BabyAdd` of two curve points (3.1). For `n = 253` there are two segments,
  148 and 105 bits (EMS:137-138).

### 3.4 `BabyPbk(e)` = `EscalarMulFix(253, Base8)` (CL babyjub.circom:86-107, escalarmulfix.circom)

The fixed base is Base8 ∈ `L \ {O}`. circomlib's own design note (CL escalarmulfix.circom:31-46) is the argument: the
scalar is split into 3-bit windows with an offset so that "the accumulator input of the adder >= 2^247·B and the other
input is the output of the windows that it's going to be <= 2^246·B"; each window computes `j·base` for `j = 1..8`
from distinct small multiples (escalarmulfix.circom:48-123); the last subtraction is done in Edwards form by `BabyAdd`
(:215-221), complete by 3.1. With `l > 2^250`, the two inputs of every `MontgomeryAdd` are `k1·B`, `k2·B` with
`0 < k2 < k1 < l` and `k1 + k2 < l`, so `k1 ≢ ±k2` and `u2 ≠ u1`. This step rests on circomlib's stated invariant plus
the size of `l`; it is READ, not re-derived window by window here. The `babypbk` piece in tier B is the check; a
counterexample it prints must have a non-Base8 or non-binary input to be harmless.

### 3.5 Conclusion

For every input the main template accepts, every curve-template instance in LA runs only on points of `L \ {O}` (or on
curve points for `BabyAdd`), away from all denominators in section 2. So Det of each curve piece *restricted to these
inputs* holds, and V4D's induction gives Det of LA. No constraint needs adding.

## 4. What the server must show, and how to read a counterexample

- Tier A and cut pieces (`run-pieces.sh A`, `cut`): "properly constrained" in default mode is expected for every piece
  (they hold no curve hint). In `--strong` mode, expected underconstrained intermediates, each harmless because it
  reaches no output: `IsZero.inv` when `in = 0` (every `IsZero`/`IsEqual`), and `EcdhBlind`'s `pPrimeX`/`pPrimeY`
  (8 values, 2.). Any other strong-mode finding is new and is reported with its signal name.
- Tier B (curve) pieces: a default-mode "underconstrained" with a counterexample is expected for `e2m`, `m2e`,
  `mdouble`, `maddsafe`, `babyadd`, `babydbl`, `bitmulsafe`. Each counterexample is checked by hand against section 2:
  its input point must be off the curve, of order dividing 8, or (adds) an equal-`u` pair. If one is a point of
  `L \ {O}` (a pair of them for an add), this argument is wrong and the ceremony stays blocked.
- The pieces that may not finish (`segmul148`, `segmul105`, `escmulsafe253`, `babypbk`, `ecdh`, `feeflat`) are covered
  by 3.3 and 3.4, not by Picus. Under the scope's Decision 5 that needs the external reviewer's sign-off (V4D 3.3).

## 5. Open points

- 3.4 cites circomlib's invariant instead of re-deriving it per window (an exhaustive per-window check of `k1`, `k2`
  ranges is a small script; not written here).
- The precondition mode of Picus (`--precondition`, V4D 3.3 option 1) would let the tier B pieces run with "on curve,
  in L, not O" assumed; its input format is UNVERIFIED until the server's `help.txt` is read.
