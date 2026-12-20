# Planted faults (P4.2.4 item 3)

Runner: `formal/circuits/plant-faults.mjs` (applies one edit to a scratch copy of `circuits/` with the one-occurrence
anchor check of `circuits/v3/joinsplit/mutants.run.mjs` `applyEdits`, compiles the target at `--O0`, runs Picus).
Faults: `formal/circuits/planted-faults.json`. Records: `verdicts/fault-*.json` (the edit is inside each record).
**Caught means Picus said `unsafe`.** `safe`, `unknown`, `timeout` are "not caught"; a timeout is never a catch.
Escalation per fault (added after the first round): cvc5 5 s, then cvc5 60 s, then z3 5 s, stopping at the first
`safe` or `unsafe`. Faults run before the ladder was added show one cvc5 5 s row.

## Result

| Fault | Edit (file) | Target | Mode | Result (solver, wall, peak) | Caught |
|---|---|---|---|---|---|
| `mux2safe-sel-free` | `Mux2Safe` output selector replaced by a free bit `s0 <-- 1; s0·(1-s0) === 0` (`circuits/v3/lib/escalarmul_safe.circom`) | `mux2safe` | default | `unsafe` (cvc5 5 s, 4 s, 251 MB); counterexample `in[1][0] = 1`, `in[0][0] = 0`, `s0 = 0` vs `1`, `out[0]` differs | **yes** |
| `min184-sel-free` | `Min184` selector replaced by a free bit (`circuits/v3/lib/value.circom`) | `min184` | default | `unknown` at all three rungs (14 s, 124 s, 14 s) | no |
| `capstep-ok-free` | `CapStep.ok` replaced by a free bit (`circuits/v4/lib/cap.circom`) | `capstep` | default | `unknown` at all three rungs (35 s, 257 s, 35 s) | no |
| `ratesum-ok-free` | `RateSumLe.ok` replaced by a free bit (`circuits/v4/lib/health_parts.circom`) | `ratesum` | default | `unknown` (cvc5 5 s), wall cap 120 s hit at cvc5 60 s, `unknown` (z3) | no |
| `range-bind-free` | `Range(nb)`: `b.in <== in` → `<--` (`circuits/v3/lib/divrem.circom`) | `range64` | strong | `unknown` (cvc5 5 s, 331 s), `timeout` (cvc5 60 s rung, 600 s cap), **`unsafe`** (z3 5 s, 5 s, 274 MB; counterexample `in = 0`, the bits `b.out[i]` differ) | **yes** (strong mode, z3 rung; an `unsafe` comes with a counterexample, unlike z3's `safe`, see GLUE.md §4a) |
| `note-out-free` | `Note.out <-- h.out` (`circuits/v3/lib/note.circom`) | `note` | default | `unknown` (10 s) | no |
| `note-out-sign` | `Note.out <-- h.out; out² === h.out²` | `note` | default | `unknown` (9 s) | no |
| `note-blinding-free` | `h.inputs[2] <-- blinding` | `note` | default | `timeout` (600 s cap) | no |
| `merkle-root-free` | `MerkleProof.root <-- …` (`circuits/v3/lib/merkle.circom`) | `merkle20` | default | `unknown` (13 s) | no |
| `js2-sumins-free` | `JoinSplit2.sumIns <-- …` (`circuits/v3/lib/joinsplit.circom`) | `joinsplit2` | default | `unknown` (56 s) | no |
| `jsc-sumins-free` | `JoinSplitC.sumIns <-- …` (`circuits/v4/lib/joinsplit_c.circom`) | `joinsplitc` | default | `unknown` (55 s) | no |
| `capstate-leaf-free` | `CapState.leaf <-- …` (`circuits/v4/lib/cap.circom`) | `capstate` | default | `unknown` (11 s) | no |
| `stleaf-out-free` | `StateLeaf.out <-- …` (`circuits/v4/lib/state_v4.circom`) | `stleaf` | default | `unknown` (11 s) | no |
| `lockv4-null-free` | `LockV4.N <-- …` (`circuits/v4/lib/lock_v4.circom`) | `lockv4` | default | `unknown` (10 s) | no |
| `dep-hctx-free` | `hCtx <-- hc.out` (`circuits/v3/deposit/deposit.circom`) | `deposit` (whole) | default | `timeout` (3,600 s, 2,450 MB) | no |
| `js4-hout-free` | `hOut <-- ho.out` (`circuits/v3/joinsplit/js4.circom`) | `js4` (whole) | default | `timeout` (3,600 s, 4,533 MB) | no |
| `mem-commit-secret-free` | `commit.inputs[1] <-- secret` (`circuits/v4/membership/membership_v4.circom`) | `membership_v4` (whole) | strong | `timeout` (3,600 s, 2,662 MB) | no |
| `mem-tag-check-off` | delete `tag === t.out` (`membership_v4.circom`) | `membership_v4` (whole) | strong | `timeout` (3,600 s, 3,528 MB) | no |
| not run | the other per-output `<--` faults on deposit, js4, js4c, loan_action; `fr-note-amount-free` | whole circuits | | the queue was stopped after the whole-circuit runs above all timed out and the piece runs showed why (below) | |
| `mem-keeper-in-free` | `domainIsKeeper.in <-- domain - 3` (`membership_v4.circom`) | `mem_domset` (R2) | default | **`unsafe`** (cvc5 5 s, < 10 s); `domain = 1`, `keeperOut` 0 vs 1 | **yes** |
| `mem-gap-free` | `domainGap <-- (domain - 1) * (domain - 2)` | `mem_domset` (R2) | default | **`unsafe`** (cvc5 5 s, < 10 s); `domain = 3`, `domainGapOut` 0 vs 1 | **yes** |
| `fr-zero-in-free` | `zero.in <-- amount` (`funds_read.circom`) | `fr_nonzero` (R2) | default | **`unsafe`** (cvc5 5 s, < 10 s); `amount = 0`, `zeroOut` 0 vs 1 | **yes** |
| `fr-bindlo-free` | `signal bindLoSq <-- bindLo * bindLo` | `fr_bind` (R2) | default | **`unsafe`** (cvc5 5 s, < 10 s); `bindLo = 0`, `loSq` 0 vs 1 | **yes** |
| `fr-floor-in-free` | `atFloor.in[1] <-- amount` | `fr_floor` (R2) | default | `unknown` (cvc5 5 s, 384 s), `timeout` (cvc5 60 s, 1,800 s cap), z3 `safe` (12 s): a **false z3 `safe`** on a free signal, not accepted (R1) | no |
| `mem-tag-nonce-free` | `t.inputs[4] <-- nonce` | `mem_tag` (R2) | default | `timeout` at all three rungs (cvc5 5 s, cvc5 60 s, z3 5 s; 1,800 s cap each) | no |
| `mem-commit-secret-free` | as above | `mem_cred` (R2) | default | `timeout` at all three rungs (cvc5 5 s, cvc5 60 s, z3 5 s; 1,800 s cap each; `/root/p5/logs/splitA.out:27`) | no |
| `fr-note-amount-free` | `note.amount <-- amount` (`funds_read.circom`) | `fr_owner` (R2) | default | `timeout` at all three rungs (cvc5 5 s, cvc5 60 s, z3 5 s; 1,800 s cap each). `/root/p5/logs/splitA.out:28` shows only the cvc5 5 s rung; the other two come from `vs/fault-fr_owner-fr-note-amount-free.default.{cvc5.60000,z3.5000}.json`. The cvc5 60 s rung ran to the wall cap (`exit=timeout`, wall 1,801 s; `run-picus-new.sh:30`); inside it, cvc5 query processes reached the 4 GiB container cap and were OOM-killed (`oom=true` is Docker's flag for any OOM kill in the container, `run-picus-new.sh:34`; peak 4294967296 bytes = limit; `/root/p5/vs/fault-fr_owner-fr-note-amount-free.default.cvc5.60000.log:1`; the run ended 04:59Z Dec 15, before the kernel log's 07:01Z start), so its queries did not get their 60 s | no |

## Per circuit

| Circuit | A planted under-constraint Picus catches as `unsafe` |
|---|---|
| deposit | `mux2safe-sel-free`, in `Mux2Safe`, which deposit reaches through `FeeLane` → `EcdhBlind` → `EscalarMulSafe` → `SegmentMulSafe` → `Mux2Safe` (`circuits/v3/lib/fee_lane.circom:118`, `ecdh_blind.circom:80`, `escalarmul_safe.circom:149`, `:121` and, inside `BitMulSafe`, `:62`) |
| js4 | same piece, through `FeeLane` (`circuits/v3/joinsplit/js4.circom:86`) |
| js4c | same piece, through `FeeLane` (`circuits/v4/joinsplit/js4c.circom:174`) |
| loan_action | same piece, through `EcdhBlind` ×3 and `FeeFlat` |
| membership_v4 | `mem-keeper-in-free` and `mem-gap-free`, in the R2 piece `mem_domset` (GLUE.md §8), edits in `membership_v4.circom` itself |
| funds_read | `fr-zero-in-free` and `fr-bindlo-free`, in the R2 pieces `fr_nonzero`, `fr_bind` (GLUE.md §8), edits in `funds_read.circom` itself |

`range-bind-free` (strong, z3 rung) is a second catch in a piece the same four circuits use (`Range(64)`: deposit
`vR`, js4 `rf`, js4c ×3, loan_action ×14; `circuits/v3/deposit/deposit.circom:37`). It counts because its z3
counterexample was **replayed as two field witnesses** (Dec 15, `replay-cex.py`, `logs/step5/replay/range-bind-free.out`):
on the mutated `range64` r1cs (sha256 `89b6a724cace8e997fc5220afaa43d6002d78bba133f49b1c41f893786476bd0`, 65 constraints) both assignments, `in = 0` with different
`b.in` and bits, satisfy all 65 constraints; on the honest `range64` r1cs both violate constraint 0. A z3 `unsafe` is
used only after such a replay; a z3 `safe` is never used (R1).

**Count, as the review put it (Dec 15).** Of the first pass's 18 fault runs, 2 were caught (`mux2safe-sel-free`,
`range-bind-free`). The second pass adds 4 catches, all in the R2 pieces (`mem_domset` ×2, `fr_nonzero`, `fr_bind`), and
4 more not caught (`fr-floor-in-free`, `mem-tag-nonce-free`, `mem-commit-secret-free`, `fr-note-amount-free`). The
catches are all in cones of a few constraints.

**`mem-commit-secret-free` and `fr-note-amount-free`: not caught by Picus within the caps.** What the record has for the
two lines they edit: the honest pieces `mem_cred` and `fr_owner` are cvc5 `safe` in both modes (GLUE.md §8 table), so in
the honest circuit `commit.inputs[1]` and `note.amount` are fixed by the inputs. No mutant in `R3-MAP.md` frees either
line (membership_v4 has no mutant list, `R3-MAP.md:10-11`; the six funds_read rows `R3-MAP.md:68-73` edit other lines).
`circuits/v3/funds_read/mutants.mjs:45` (`note-amount-unbound`) rewires the same funds_read line to `0`, a different
edit; its kill is not in this record. A test that would detect these two faults is UNVERIFIED.
Still open: a witness test (or mutant) that kills `mem-commit-secret-free` and `fr-note-amount-free`.

## Measured limit, and what carries fault detection (rule, Dec 15)

Picus v1.0.3 on these circuits has **low power against planted faults**: every output-freeing fault whose cone holds
Poseidon or a bit decomposition wider than a few bits came back `unknown` or `timeout` (table above), and z3 returned
one more false `safe` on a free signal (`fr-floor-in-free`). Rule from Dec 15: a cvc5 `safe` stands as evidence; Picus
not catching a fault is a measured limit, recorded here and in `../TRUST-LEDGER.md`; **fault detection for the six
circuits is carried by the witness mutants and KATs** (`R3-MAP.md`: all 43 constraint-deleting mutants killed) and the
Move agreement (`../FORMAL-REPORT.md` item 4). The free-signal catches above show only that the tool sees a free signal
in a small cone (R2 pieces), not that the per-circuit gate rests on Picus.

## What the measurements show about the tool

1. **Picus finds counterexamples only where a satisfying assignment is cheap for the solver.** Every planted fault in a
   piece with Poseidon in the cone (`note`, `merkle20`, `joinsplit2`, `joinsplitc`, `capstate`, `stleaf`, `lockv4`) or
   with a wide bit decomposition (`min184` 184 bits, `capstep` 64/65 bits, `ratesum` 14/15 bits, `range64`) came back
   `unknown` or `timeout`, even for a free boolean selector on the output. A minimal reproduction
   (`logs/step5/z3dbg/t1.circom`, `t2.circom`): `out <== sel·a` with a free bit `sel` is `unsafe` with cvc5 in seconds;
   adding one `Num2Bits(8)` on an input turns cvc5 5 s into `unknown` (cvc5 60 s and z3 then find it).
2. **An output set with `<--` and in no constraint is reported `unknown`, not `unsafe`** (`note-out-free`,
   `merkle-root-free`, …). It is never reported `safe`, so it is not a false pass, but it is not a catch either.
3. **Deleting a check (`flag · (a - b) === 0`) leaves Det intact**, so most of the 27 constraint-deleting js4c mutants
   (`JS4C_MUTANTS`) are invisible to Picus by construction (GLUE.md §6). They were not run through Picus for that reason;
   P4.2.4 item 3 as worded ("every constraint-deleting case ... yields unsafe") cannot be met with Picus. Ruling R3
   (Dec 15): free-signal faults must be caught by Picus; each deleted check is mapped to the witness/KAT check
   that kills it in `R3-MAP.md`.
4. **z3 returns false `safe`.** See `GLUE.md` §4a. A fault "not caught" because z3 said `safe` would be a false pass;
   no fault above was cleared that way (every z3 row is `unknown`).
