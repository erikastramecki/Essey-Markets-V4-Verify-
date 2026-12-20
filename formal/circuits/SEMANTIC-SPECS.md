# Semantic specs (P4.2.4 item 6): written manual proofs, first circuits

**Status.** Written manual proofs for the four L3.6 properties of **js4** (§1) and the conservation, Merkle and
nullifier parts for **js4c** (§2). Standing decision 1: a written proof passes the gate only with the outside reviewer's
sign-off. **Outside reviewer sign-off: PENDING.** Not done yet: js4c ownership for capped notes and the cap path (§2.4),
all of loan_action L3.5 (§3). Picus Det (GLUE.md) is not used anywhere below; these are statements about what a
satisfying assignment means.

Sources: `main` 3e196e06e (circuits unchanged on an internal development branch). circomlib 2.0.5 (`circuits/v3/package.json`),
cited as `circomlib/<file>:<line>`. p is the BN254 scalar field order, p > 2^253.

Assumptions used, and nothing else:
- **A1 (Poseidon).** Collision and preimage resistance of circomlib Poseidon over the arities used (3, 1, 2, 5, 9).
- **A2 (field).** 2^67 < p.
- **A3 (prover inputs).** Every `signal input` not exported as public is chosen by the prover.

## 1. js4 (`circuits/v3/joinsplit/js4.circom`)

Ranges used below (each a `Num2Bits` that fixes the value below 2^n as an integer, `circomlib/bitify.circom:25-39`):

| Value | Bound | Where |
|---|---|---|
| `inAmount[i]` | < 2^64 | `JoinSplit2` `commit[i] = Note()` (`circuits/v3/lib/joinsplit.circom:33-34`) → `U64` (`circuits/v3/lib/note.circom:14-15`) → `Range(64)` (`circuits/v3/lib/range.circom:12-16`) → `Num2Bits(64)` (`circuits/v3/lib/divrem.circom:61-65`) |
| `outAmount0`, `outAmount1` | < 2^64 | `o0`, `o1 = Note()` (`js4.circom:101-108`), same chain |
| `lane.fee` | < 2^64 | `feeR = Num2Bits(64)` (`circuits/v3/lib/fee_lane.circom:104-105`) |
| `relayer_fee` | < 2^64 | `rf = Range(64)` (`js4.circom:114-115`) |
| `wd` | < 2^64 | `base === wd` (`js4.circom:84`), `baseR = Num2Bits(64)` on `base` (`fee_lane.circom:47-48`) |

### 1.1 Value conservation (L3.6 a)

**Claim.** In any satisfying assignment, as integers:
`inAmount[0] + inAmount[1] = outAmount0 + outAmount1 + fee + relayer_fee + w·wd`, with `w = withdraw ∈ {0, 1}`, and
`publicAmount = 0` when `w = 0`, `publicAmount = p − wd` when `w = 1` (the value `pool.move` `public_amount_withdraw`
packs, `move/v4/pool/sources/pool.move:798-800`).

**Proof.** `withdraw` is boolean (`Bool`, `js4.circom:79-80`, `divrem.circom:67-70`). If `w = 0`:
`publicAmount = 0` and `wd = 0` (`js4.circom:81-82`). If `w = 1`: `publicAmount + wd ≡ 0` (`js4.circom:83`), so
`publicAmount ≡ −wd`. `sumIns = inAmount[0] + inAmount[1]` (`joinsplit.circom:67`). The conservation constraint
(`js4.circom:117`) is `sumIns + publicAmount ≡ out0 + out1 + fee + relayer_fee (mod p)`; substituting gives
`in0 + in1 ≡ out0 + out1 + fee + relayer_fee + w·wd (mod p)`. By the table every term is in [0, 2^64), so the left side
is < 2^65 and the right side < 5·2^64 < 2^67 < p (A2). Two integers in [0, p) congruent mod p are equal. ∎

The pad slot carries amount 0 (`js4.circom:109-112`), so it adds no value. The relayer fee the proof used is the
ninth hCtx term (`js4.circom:136`), and `pool.move` folds the fee it pays into `h_ctx_js`, so a proof with a different
fee fails `verify` (measured, `move/v4/pool/tests/js4_proof_tests.move:145-166`, and the agreement run,
`logs/step5/agree/`).

### 1.2 Nullifier determinism (L3.6 b)

**Claim.** For input i, `nullifier[i] = Poseidon3(c, idx, Poseidon3(sk, c, idx))` with `c = Poseidon3(amount,
Poseidon1(sk), blinding)` and `idx = inPathIndices[i]`; so it is a function of the note (amount, sk, blinding) and its
leaf index. For a note with amount ≠ 0, `idx` is the position of `c` in the tree under `root`, so one leaf has exactly
one nullifier.

**Proof.** `pk[i] = Poseidon1(sk)` (`note.circom:24-31`, `joinsplit.circom:30-31`); `commit[i]` as stated
(`joinsplit.circom:33-36`, `note.circom:17-21`); `sig[i]` and `nul[i]` as stated, and `nul[i].out === nullifier[i]`
(`joinsplit.circom:38-47`). Every link is `<==`, so the value is fixed by (amount, sk, blinding, idx). `idx` enters
`MerkleProof` as `pathIndices` and is decomposed by `Num2Bits(20)` (`circuits/v3/lib/merkle.circom:16-17`), so
`idx < 2^20` and its bits are unique (no `idx + p` alias). With amount ≠ 0 the root check is on (§1.4), so the 20 bits
select a path from `c` to `root`; a second index with the same root needs a Poseidon2 collision (A1). The two
nullifiers of one proof differ (`IsEqual` with `out === 0`, `joinsplit.circom:62-65`). ∎

A zero-amount input skips the root check (§1.4), so its nullifier is unconstrained by the tree. That input carries no
value (§1.1), so its nullifier only consumes a slot in the nullifier set.

### 1.3 Ownership (L3.6 c)

**Claim.** Producing a valid input of amount ≠ 0 whose commitment `c` is a leaf under `root` requires a preimage `sk`
of the note's `pk = Poseidon1(sk)`.

**Proof.** `c = Poseidon3(amount, Poseidon1(sk), blinding)` with `sk = inPrivateKey[i]` (§1.2). A leaf in the tree was
written as `Poseidon3(amount, pk, blinding)` for the owner's `pk`. A prover who reaches the same `c` with some `sk'`
either has `Poseidon1(sk') = pk` (a preimage, A1) or found a second Poseidon3 preimage of `c` (A1). ∎

### 1.4 Merkle membership (L3.6 d)

**Claim.** For each input with `inAmount[i] ≠ 0`, `root` equals the Merkle root of `c` at index `idx` over
`inPathElements[i]`.

**Proof.** `tree[i].root` is the depth-20 Poseidon2 fold of `c` with the path, left/right chosen by bit k of `idx`
(`merkle.circom:16-30`, `Switcher` `circomlib/switcher.circom:30-42`). `rootOk[i] = ForceEqualIfEnabled` with
`enabled = inAmount[i]`, `in = (root, tree[i].root)` (`joinsplit.circom:56-59`). Its constraint is
`(1 − isz.out)·enabled = 0` with `isz = IsZero(tree.root − root)` (`circomlib/comparators.circom:48-57`). `IsZero`
gives `out = 1 − in·inv` and `in·out = 0` (`circomlib/comparators.circom:24-34`), so `out = 1` iff `in = 0`, for any
`inv`. With `enabled ≠ 0`, `isz.out = 1`, so `tree.root = root`. `rootOut <== root` (`js4.circom:63`) is the public
root `pool.move` checks against its known roots. ∎

## 2. js4c (`circuits/v4/joinsplit/js4c.circom`), partial

### 2.1 Value conservation

Same statement and proof as §1.1 with the js4c lines: `withdraw` boolean and the three withdraw lines plus
`base === wd` (`js4c.circom:167-172`), `FeeLane` (`js4c.circom:174-187`, same `fee_lane.circom` bounds), `o0`, `o1`,
`pad` notes (`js4c.circom:189-200`), `rf = Range(64)` (`js4c.circom:202-203`), conservation (`js4c.circom:205`).
`JoinSplitC` keeps `sumIns = inAmount[0] + inAmount[1]` (`circuits/v4/lib/joinsplit_c.circom:92`) and ranges both
through `Note` (`joinsplit_c.circom:55-56`). The state-leaf slot has amount 0 (`stOn` boolean and
`stOn * inAmount[1] === 0`, `joinsplit_c.circom:42-44`). ∎

### 2.2 Nullifier determinism

`JoinSplitC` replaces `sk` in the inner hash by `nkey[i] = capped[i]·(nk − sk) + sk` with `capped[i]` boolean, and for
slot 1 with `stOn = 1` publishes `stNul` instead (`nul1 <== stOn * (stNul - nul[1].out) + nul[1].out`). For a capped
note the nullifier is `Poseidon3(c, idx, Poseidon3(nk, c, idx))`, a function of the note, `nk` and the index, whoever
spends it (`capped[i]` boolean `joinsplit_c.circom:48`; `key[i]`, `nkey[i]` `:52-53`; `sig[i].inputs[0] <== nkey[i]`
`:61`; `nul1` `:84-85`). The index argument of §1.2 holds unchanged (same `MerkleProof`). **Open:** that `nk` is
fixed per cap (it is a prover input here); this needs the `CapId` / `CapNul` reading of §2.4.

### 2.3 Merkle membership

As §1.4, with `enabled = inAmount[1] + stOn` for slot 1 (`joinsplit_c.circom:78`) and the leaf
`stOn·(stLeaf − c1) + c1` (`joinsplit_c.circom:71`): when `stOn = 1` the
state leaf is checked against `root` although its amount is 0 (R8). `stOn` and `inAmount[1]` are both
non-negative small integers with `stOn·inAmount[1] = 0`, so `enabled ≠ 0` iff (`inAmount[1] ≠ 0` or `stOn = 1`). ∎

### 2.4 Not done

Ownership for capped inputs (`key[i] = cpk` replaces `Poseidon1(sk)`; who may spend is the `holder` / `ownerPk` /
`agentPk` / `CapId` logic at `js4c.circom:112-135`) and H-CAP (WAVE-P4 §P4.1c: `CapStep.ok` iff the window and spend
bounds hold) are not written yet.

## 3. loan_action L3.5: not started

Liquidation over-line, heartbeat expiry, surplus split (lender + borrower surplus + keeper + fee = collateral), settle
proceeds (principal − F), repay-before-release. Each needs the `OverLine`, `ValueAt`, `DeadlineEarly`, `RateSumLe`,
`Min184`, `DivRem` and `StateRound` readings over `circuits/v4/loan_action/loan_action.circom`.
