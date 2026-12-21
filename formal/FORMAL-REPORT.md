# P4 formal report

Base `main` `3e196e06e827e5c794df7180c23606a1b698a71a`. Toolchain and evidence: `TOOLCHAIN.md`, logs `logs/step0/`.

## Step 0 smoke checks (P4.1.0)

| # | Gate | Status | One line |
|---|---|---|---|
| U-1 | Lean project builds, theorem proved, no `sorry` | FAIL (tool) | generated lakefile `lean_lib seal where`: `seal` is a Lean keyword (Seal dep of `essey_v4`); Boogie proves the same spec |
| U-3 | `pool_specs` and `loan_specs` build | pool PASS (Boogie), loan FAIL (tool) | loan: Boogie `undeclared function: $2_address_to_u256$pure`; Lean `seal`; Pyth/Seal resolve with warnings only |
| U-4 | Table, dynamic_field, Balance translate | Table PASS, Balance PASS, dynamic_field BLOCKED | `mark_spent`, `pay` translate to Lean and verify in Boogie; `state_book::apply` waits on `loan_specs` |
| U-5 | `act` / `fault_liquidate` wrappers translate | BLOCKED | `loan_specs`; `fault_liquidate` is a bare abort at this commit |
| U-6 | loops translate with invariants, Lean time | Boogie PASS, Lean BLOCKED | `heartbeat_floor` (seal), `insert_pair` (`sui::poseidon::poseidon_bn254` has no Lean model in 3.1.1) |
| U-T | pool Move tests agree with the Lean model | FAIL (tool) | no Lean model for `groth16::{bn254, prepare_verifying_key, public_proof_inputs_from_bytes, proof_points_from_bytes, verify_groth16_proof}`, `poseidon::poseidon_bn254` |

Seeded mutants of the smoke specs (each rejected by Boogie): `asserts(k == 1 || k == 4)`, `ensures(n0 == n1)`,
`pay` balance `- amount - 1`, `insert_pair` `next_index + 1` (`logs/step0/U6-mutant-smoke-boogie.log`,
`U4-mutant-pool-boogie.log`).

## Lean track checkpoint (P4-LEAN, 2026-12-15)

Prover: the Essey fork of sui-prover (`tools/README.md`): upstream d4a6a9ed + patches 0001 (keyword package roots and
`seal` identifiers), 0002 (Groth16 wrappers, verification opaque, one axiom), 0003 (executable Poseidon BN254),
0004 (container lengths without the false length axioms), 0005 (hash natives as `Prelude.HashImpl`, stork-fixture
exception kept), 0006 (`g2_from_bytes` opaque), 0007 (BLS verifies and G1 helpers opaque), 0008 (the other 34 `sui::bls12381`
natives opaque), 0009 (`std::vector::flatten` opaque) (`tools/README.md`, patch table). The latest fork built from
0001–0009 and its `formal/run.sh` result, which now audits `fault_specs` too: `TRUST-LEDGER.md`, "Rebuilt 2026-12-18".
Every result below is `--backend lean --audit-proofs` with the fork's own bundle (the audit refuses any other bundle).

| Smoke | Step 0 | Now (fork) | Evidence (server logs) |
|---|---|---|---|
| U-1 smoke Lean project builds, theorem proved | FAIL (`lean_lib seal where`) | **PASS**: 550-module project builds; `heartbeat_floor_asserts_correct` proven, 0 sorry (but see the axiom note below) | `u1-audit3.log`: `1 proven, 0 sorry` |
| U-3 pool Lean render | FAIL (`Unknown identifier _root_.Poseidon.poseidon_bn254`) | **PASS**, Merkle code renders against the real Poseidon model; `--audit-proofs` accepts the bundle | `pool-audit.log`: `3 proven, 0 sorry, 0 suspicious` |

| Property | Spec (file) | Lean theorem (proof file) | Status | Footprint | Mutant (rejected by Lean, not a timeout) |
|---|---|---|---|---|---|
| L1.8 (part): after `mark_spent` both nullifiers are spent and `n0 != n1` | `specs/pool_specs/sources/nullifiers.move` | `mark_spent_correct` (`specs/pool_specs/lean/essey_v4_pool_specs/Nullifiers_Proofs/mark_spent_correct.lean`) | **proved** | propext, Classical.choice, Quot.sound | `mutants/pool/mark_spent-n0-eq-n1.patch`: `unsolved goals` at line 24, rc 1 |
| L1.5 (part): `pay` lowers `balance` by exactly `amount` (u64 → Int) | `specs/pool_specs/sources/conservation.move` | `pay_correct` (`…/Conservation_Proofs/pay_correct.lean`) | **proved** | propext, Classical.choice, Quot.sound | `mutants/pool/pay-off-by-one.patch`: type mismatch at line 63, rc 1 |
| L1.23 (part): `insert_pair` returns the old `next_index` and advances it by exactly 2 (loop proved by induction on `levels − i`) | `specs/pool_specs/sources/capacity.move` | `insert_pair_correct` (`…/Capacity_Proofs/insert_pair_correct.lean`) | **proved** | propext, Classical.choice, Quot.sound | `mutants/pool/insert_pair-advance-3.patch`: `unsolved goals` at line 15, rc 1 |
| L2.10 (abort half): `heartbeat_floor` aborts iff `k ∉ {1,4,8}` (both loops) | `specs/smoke/sources/floor_smoke.move` | `heartbeat_floor_asserts_correct` (`specs/smoke/lean/…/Floor_smoke_Proofs/heartbeat_floor_asserts_correct.lean`) | **proved** with the fork (patch 0004 removed `MoveVector.list_length_bounded_pred`; footprint check rc 0 on 2026-12-16, `TRUST-LEDGER.md`) | propext, Classical.choice, Quot.sound, `essey_v4.Floor.large_uint_u128_10000_val._native.native_decide.ax_1_1` | `mutants/smoke/heartbeat_floor-drop-step-8.patch`: `unsolved goals` at line 191, rc 1 |

Mutants are run by applying the patch to a copy of the spec package and auditing it with the unchanged proof file. A
mutant counts as rejected only when Lean fails in a proof file that closes on the unpatched package; `run.sh` audits each
unpatched package first and labels a mutant that fails only in an already-open proof "not tested (true spec open)".
On 2026-12-16 the four rows above were rejected that way (no timeout). `formal/run.sh` also applies the review probes in
`formal/probes/` (forged `native_decide` literals, `native_decide` on Groth16, a forged soundness axiom, a `_root_`
declaration of a false `mark_spent` spec, a proof declared under its bare name without the shard namespace); each is
refused by the audit or by `tools/check-footprints.sh`. The footprint script resolves every obligation in that shard's
own environment (`Name.mkStr`) and requires the qualified name `<module>_Proofs.<decl>` declared in that shard; a
proof that resolves only under its bare name is refused (`status=BARE`, stricter than the audit's fallback). It checks
every constant declared in a proof-source module, rejects a missing declaration and an empty axiom footprint, decides
every axiom by the module that declares it, and counts a `native_decide` synthetic only when the decided statement is
true of the alias's own literal value (`TRUST-LEDGER.md`). `tools/check-footprints-tests.sh` (Lean 4.32.2, no fork
binary) passed 41 of 41 on 2026-12-17, including the build-time attacks the script now refuses before any `lake`
call (effect tokens, lakefile shape, symlinks; `TRUST-LEDGER.md`). `run.sh` with a fork built from patches 0001–0009 exited 0 on 2026-12-18,
with `fault_specs` in its clean-room loop (`TRUST-LEDGER.md`). U-T: the pool test suite renders and runs in Lean; with the
`noncomputable` Groth16 opaques 107 of 367 agree with the Move VM and 248 cannot compile because they reach `verify`
(`TOOLCHAIN.md`).

T1–T4 (`mark_spent`, `pay`, `insert_pair`, `heartbeat_floor`) are the proof files under `specs/pool_specs/lean` and
`specs/smoke/lean`; the scratch copies differed only by the prover's namespace wrapper. T5 (`set_mode`, `take_faucet`)
is `specs/pool_specs/sources/admin.move` plus `Admin_Proofs/{set_mode,take_faucet}_correct.lean`, with `#[test_only]`
`mode_for_spec` and `faucet_value_for_spec` on `Pool`. Both are counted in the pool clean-room audit (`5 proven`) and
the footprint check (`propext`, `Quot.sound`). `take_faucet_correct` calls `nat_blt_eq_false`, the bundle lemma in
`Prelude/BoundedNat.lean` (`notes/v4-p4/LEAN-2.md`).

All other L1.x, L2.x, L4.x: **open**. F2 (loan): `formal/wip-scratch/f2/RESULT.txt` says the pre-#540 snapshot
`877a2b5c0` is byte-identical to chain loan v3 (11/11 modules); `notes/v4-p4/LEAN-2.md` re-ran that comparison
(11/11 match). The loan specs in `specs/loan_specs` render, but `apply_correct` and `act_correct` are open (unsolved
goals on the unpatched package). The two `formal/mutants/loan/` controls run in `run.sh` and are reported "not tested
(true spec open)": they fail only in those open proofs. Both proofs are closed since an internal development branch f42df2f98
(Integration checkpoint below).

## Pool entries checkpoint (LEANPOOL, 2026-12-17)

Target: `move/v4/pool/sources/pool.move` as on an internal development branch 2c35bd0c8, unchanged by this work. Prover: the fork
binary sha256 `c4fcc614630dc8a59b3a5163ab7a33eacac71975e22d31cedc909bcfe9b53567` (`/home/prover/lean3-fix2/forkF` on the
build server). Every spec below is `ignore_abort`: each `ensures` holds whenever the entry returns, so a clause over
the old state reads "the entry aborts unless it holds". The exact abort set (L1.7, L1.26) is open: stating it needs
every abort of `leaves_ok`, `insert_leaves`, `fee_config::acceptable` and `verify` as a boolean.

| Property | Spec | Lean theorem (proof file under `specs/pool_specs/lean/essey_v4_pool_specs/`) | Proved | Open inside the property |
|---|---|---|---|---|
| L1.4 `withdraw` (`pool.move:460`) | `specs/pool_specs/sources/withdraw.move:47-57` | `withdraw_correct` (`Withdraw_Proofs/withdraw_correct.lean:69`) | `balance' = balance − amount − p.relayer_fee` over the integers; `faucet' = faucet`; returns only if `amount ∈ denominations(p)`, `relayer_fee == p.relayer_fee`, `relayer != @0x0 \|\| relayer_fee == 0` and `mode != 2` | payees: the transfer model keeps one ghost address, the last one written. Proved: it is `relayer` when the fee is non-zero, and `recipient` when the fee is zero and the amount is non-zero. The coin value each payee receives has no model |
| L1.1 `deposit` (`pool.move:335`) | `specs/pool_specs/sources/deposit.move:41-46` | `deposit_correct` (`Deposit_Proofs/deposit_correct.lean:94`) | `balance' = balance + coin.value()`; `faucet' = faucet`; returns only if the value is in `denominations(p)` and `mode == 0`; `tree_no' = tree_no` and `next_index' = next_index + 2` over the integers, both read before the call | which leaves sit at the two new positions: the model stores no leaf (tree checkpoint below) |
| L1.2 `faucet_grant` (`pool.move:370`) | `specs/pool_specs/sources/deposit.move:72-76` | `faucet_grant_correct` (`Deposit_Proofs/faucet_grant_correct.lean:97`) | with `value = faucet_grant_value(p)` read before the call: `balance' = balance + value` and `faucet' = faucet − value`; returns only if `mode == 0`; `tree_no' = tree_no` and `next_index' = next_index + 2` | as for `deposit` |
| L1.3 `transfer` (`pool.move:404`) | `specs/pool_specs/sources/transfer.move:50-61` | `transfer_correct` (`Transfer_Proofs/transfer_correct.lean:57`) | `balance' = balance − p.relayer_fee`; `faucet' = faucet`; returns only if `mode == 0`, `relayer_fee == p.relayer_fee`, `relayer != @0x0 \|\| relayer_fee == 0` and `outs.length() == 4`; the ghost payee is `relayer` when the fee is non-zero; `tree_no' = tree_no` and `next_index' = next_index + 4` over the integers, both read before the call | which leaves sit at the four new positions (tree checkpoint below) |
| L1.3, L1.27, L1.30 `transfer2` (`pool.move:431`, `joinsplit2` `:867`) | `specs/pool_specs/sources/transfer.move:95-110` | `transfer2_correct` (`Transfer_Proofs/transfer2_correct.lean:61`) | the `transfer` clauses, `tree_no' = tree_no` and `next_index' = next_index + 4` among them, and: `cap_ct.length() == 2`, both `cap_ct` entries below `domains::r()`, `now_s % 15 == 0 && now_s <= clock_s && clock_s − now_s <= 120`, both nullifiers unspent before the call and spent after it | which leaves sit at the four new positions; the abort codes (`E_CAP_CT`, `E_VK_UNPINNED`) |
| L1.13 `withdraw`, `transfer` | Lean statement (below) | `withdraw_proof_gate` (`Withdraw_Proofs/withdraw_correct.lean:45`), `transfer_proof_gate` (`Transfer_Proofs/transfer_correct.lean:34`) | if the entry returns and `p.stub == false`: `prepared(p, kind_js4)` did not abort and `pool_vk::verify(prepared(p, kind_js4), js4_pubs, proof) == true`, where `js4_pubs` (`Proofs/PoolFrame.lean:148`) is `pack([root, n0, n1, h_out_js(outs[0..3]), h_ctx_js(public_amount, ext_hash(relayer_fee, recipient, relayer, 0, kind), commit, eph_x, eph_y, fee_ct, version, relayer_fee)])` and `(commit, version) = accept_fee(p, cfg, fee_commit, clock)` | as a prover obligation (below) |
| L1.13 `deposit`, `faucet_grant` | Lean statement | `deposit_proof_gate` (`Deposit_Proofs/deposit_correct.lean:74`), `faucet_grant_proof_gate` (`Deposit_Proofs/faucet_grant_correct.lean:78`) | the same for `kind_dep` and `dep_pubs` (`Proofs/PoolFrame.lean:385`) = `pack([note, fee_note, h_ctx_dep(value, dep_fee_base(is_faucet, value), commit, eph_x, eph_y, fee_ct, version)])` | as a prover obligation |
| L1.13, L1.28, L1.29 `transfer2` | Lean statement | `transfer2_proof_gate` (`Transfer_Proofs/transfer2_correct.lean:34`) | if `transfer2` returns and `p.stub == false`: the `CapsPinKey` field exists, the key `prepared(p, kind_js4c)` selects is that field's `pvk`, and `pool_vk::verify` returned true under it over `js4c_pubs` (`Proofs/PoolFrame.lean:461`) = `pack([root, n0, n1, h_out_js(outs[0..3]), h_ctx_js2(0, ext_hash(relayer_fee, @0x0, relayer, 0, 1), commit, eph_x, eph_y, fee_ct, version, relayer_fee, now_s, cap_ct[0], cap_ct[1])])` | "`CapsPinKey` changes only in `pin_vk`" (the second half of L1.28); "changing a bound field changes a public input" (L1.29, a hash hypothesis) |

Shared lemmas: `specs/pool_specs/lean/Proofs/PoolFrame.lean`. It proves that `joinsplit`, `joinsplit2`, `mark_spent`
and the `insert_leaves` loop write neither `balance` nor `faucet` (`joinsplit_money` `:284`, `joinsplit2_frame` `:551`,
`insert_loop_money` `:28`, by induction on the leaves left to insert), what a `pay` that returns does (`pay_money`
`:325`), and what each returning check implies (`joinsplit_noabort` `:205`, `joinsplit2_noabort` `:479`,
`check_spend_noabort` `:407`, `assert_now_noabort` `:441`, `verify_noabort` `:367`, `prepared_js4c` `:585`).

**"Before any write" in L1.13.** The Lean model maps the old state to the new one and gives the abort result apart; it
has no order of statements. The statement proved is "the entry returns only if `verify` returned true". A Move
transaction that aborts commits no write, so this is the same property.

**Why L1.13 is a Lean theorem and not a prover obligation.** The Move spec language cannot write the clause, for two
reasons measured on the build server: (1) a spec cannot call `pool::pack` (`error: Spec function is calling a function
that uses mutable references`, at `pool::pack(&vector[…])`; `pack` appends in a loop, `pool.move:1076-1080`); (2) the
clause holds only when `p.stub == false` (`verify` returns at once when the stub is set, `pool.move:927`) and `stub` is
a private field with no accessor (`error: restricted visibility`, `Invalid access of field 'stub'`). The five gate
theorems are therefore stated over the generated model in the proof files. Lake checks them and
`tools/check-footprints.sh` sweeps their footprints with every other constant of a proof-source module. They are
absent from `obligations.toml`, so `--audit-proofs` compares none of their statements with a spec. Making them
obligations needs a `#[test_only] #[ext(pure)]` accessor `stub_for_spec` in `pool.move` with the published-bytes
check, and a spec-callable form of `pack`: both need a ruling. That `stub == false` holds in every reachable state of
a published pool is open (`new_pool` sets it false at `pool.move:225`; its writers are the two `#[test_only]`
functions at `:1110` and `:1113`).

**Groth16.** No theorem above names `Groth16.verify_groth16_proof_internal_sound`; each stops at "`verify` returned
true". What acceptance implies about the notes is the job of the circuit hypotheses (H-JS4, H-DEP, H-CAP).

**Checked on the build server (`/home/prover/leanpool`, 2026-12-17; the proof line numbers from here to the end of
this section are those of commit 788f7c3a3).** `FORK=/home/prover/lean3-fix2/forkF bash
formal/run.sh` exited 0 after 7,541 s at 06:25:24Z (`run1.out`). Pool clean-room audit: `10 proven, 0 conditional,
0 declared, 5 trusted, 0 smt_trusted, 0 sorry, 0 suspicious, 0 missing, 0 statement_mismatch`; footprint check:
`10 proofs, 11 proof modules, every axiom counted by the ledger`. The fifth trusted entry is the framework spec of
`verify_groth16_proof_internal`, now reachable from the entries; no proof here names its axiom. `#print axioms` on
each of `withdraw_correct`, `deposit_correct`, `faucet_grant_correct`, `transfer_correct`, `transfer2_correct` and the
five `*_proof_gate` theorems prints `[propext, Classical.choice, Quot.sound]`. `TRUST-LEDGER.md` records their footprints
since the integration run (Integration checkpoint below).

| False spec (`formal/mutants/pool/`) | Rejected at (Lean error in the unchanged proof, `run-logs/<name>.audit.log`) |
|---|---|
| `withdraw-balance-forgets-fee.patch`: `balance' = balance − amount` | `Withdraw_Proofs/withdraw_correct.lean:109`, `omega could not prove the goal` |
| `deposit-balance-off-by-one.patch`: `balance' = balance + value + 1` | `Deposit_Proofs/deposit_correct.lean:98`, `Type mismatch` |
| `faucet_grant-faucet-unchanged.patch`: `faucet' = faucet` | `Deposit_Proofs/faucet_grant_correct.lean:109`, `Type mismatch` |
| `transfer-fee-taken-twice.patch`: `balance' = balance − 2·fee` | `Transfer_Proofs/transfer_correct.lean:93`, `omega could not prove the goal` |
| `transfer2-cap_ct-length-3.patch`: `cap_ct.length() == 3` | `Transfer_Proofs/transfer2_correct.lean:111`, `Type mismatch` |

`run.sh` reported all 11 mutants rejected and all 6 probes refused. The two loan mutants count as rejected only because
the loan proofs are still open.

A false spec cannot test the gate theorems, whose statements no spec carries. They were tested with a wrong
`pool.move` instead, in a copy, by `/home/prover/leanpool/modelmut.sh` (outside `run.sh`, whose patches reach the spec
package only):

| Wrong `pool.move` (copy) | Lean errors in the unchanged proofs |
|---|---|
| A: `joinsplit` without its `verify` call; `joinsplit2` verifying with `kind_js4()` | `Proofs/PoolFrame.lean:209,213` (`joinsplit_noabort`) and `:536` (`joinsplit2_noabort`); every entry proof imports that file |
| B: `withdraw` without the relayer `pay`; `deposit` without its `verify` call; `faucet_grant` with `live` for `live_new`; `transfer` paying `0` | `Withdraw_Proofs/withdraw_correct.lean:37,109`, `Deposit_Proofs/deposit_correct.lean:27,44`, `Deposit_Proofs/faucet_grant_correct.lean:53`, `Transfer_Proofs/transfer_correct.lean:28,93`; `transfer2_correct.lean` stays green, as it should |

## Pool sequences checkpoint (LCONS, 2026-12-17)

Target: `move/v4/pool/sources/pool.move`, unchanged. Base: an internal development branch 14c5554b0, whose `Step` relation
(`specs/pool_specs/lean/Proofs/PoolSpend.lean:647`, 23 constructors, one per non-test function taking `&mut Pool`) and
`Steps` (`:814`) are reused; no second step relation is defined. Three Lean files are new, all under
`specs/pool_specs/lean/Proofs/`: `PoolConserve.lean`, `PoolReserve.lean`, `PoolNotes.lean`. Every statement is for calls
that return (an aborting Move call commits nothing).

| Property | Lean theorem | Statement proved | Status |
|---|---|---|---|
| L1.6, coin conservation over call sequences | `conservation` (`PoolConserve.lean:976`), `conservation_int` (`:990`), `conservation_whole` (`:1001`) | for any `Trace a fs b`: `balance(b) + Σwithdrawn + ΣrelayerPaid = balance(a) + Σdeposited + Σgranted` and `faucet(b) + Σgranted + ΣfaucetTaken = faucet(a) + Σfunded`; over the integers, `balance(b) − balance(a) = (Σdeposited + Σgranted) − (Σwithdrawn + ΣrelayerPaid)` and `faucet(b) − faucet(a) = Σfunded − (Σgranted + ΣfaucetTaken)`; the two buckets together change only by deposits and funding in, withdrawals, relayer fees and `take_faucet` out | **PROVEN** |
| L1.6, one call | `moved_settles` (`:916`) from the per-entry ledgers `fund_faucet_ledger` (`:365`), `take_faucet_ledger` (`:389`), `deposit_ledger` (`:409`), `faucet_grant_ledger` (`:443`), `transfer_ledger` (`:481`), `transfer2_ledger` (`:506`), `withdraw_ledger` (`:532`), `room_pay_relayer_ledger` (`:564`) and 15 frame lemmas (`*_same`, `*_held`) | each of the 23 functions changes `balance` and `faucet` by exactly its flow; 15 of them by nothing | **PROVEN** |
| L1.6 as Dec 2 wrote it: sum of live-note values = `balance` | none | needs a ghost note set and the circuit hypotheses H-JS4, H-DEP, H-ROOM; the pool never sees a note value | **NOT REACHED** (outside this item's stated goal) |
| L1.12, a note is spent at most once | `note_spent_once` (`PoolNotes.lean:22`), `call_spends_two_notes` (`:14`) | for any function `nul` from notes to nullifiers: a note whose nullifier one returning spending call presented is the note of no nullifier a later returning spending call presents, whatever calls run between; the two nullifiers of one call belong to different notes | **PROVEN**, given that a nullifier is a function of the note and key (the `nul` argument). That the nullifiers a call presents are those of the notes its proof consumed is H-JS4, not proved here |
| L1.24, `reserved_pairs` = ghost sum of `room_reserved` | `steps_balanced` (`PoolReserve.lean:493`), `step_balanced` (`:465`), base `balanced_empty` (`:500`), corollary `room_le_total` (`:507`) | `Balanced p` (`:145`): no room has two entries in `room_reserved` and the sum of the entries is `reserved_pairs`. Every step keeps it, so it holds after any call sequence from a pool with `reserved_pairs = 0` and an empty table; then `room_reserved(p, room) ≤ reserved_pairs` | **PROVEN** |
| L1.24, `room_for` computed in u128 without overflow | `room_for_iff` (`:523`) | with `reserved_after < 2^65` and `insert_pairs < 2^64`, `room_for` is true exactly when `next_index + 2·reserved_after + 2·insert_pairs + keep ≤ 1048576` over the naturals, `keep` = 64 for new business and 0 otherwise | **PROVEN** |
| L1.23, the check ran before the insertion | `deposit_admitted` (`:572`), `faucet_grant_admitted` (`:585`), `joinsplit_admitted` (`:599`, `transfer` and `withdraw`), `joinsplit2_admitted` (`:613`, `transfer2`) | the entry returns only if `next_index + 2·reserved_pairs + 2·pairs + keep ≤ 1048576` held in the state it was called in | **PROVEN** for these four; the five `room_*` inserters and `room_reserve` **NOT REACHED** |
| L1.23–L1.24, `next_index + 2·reserved_pairs ≤ CAP_LEAVES` after every insertion, over call sequences | none | **BLOCKED** twice: (1) it needs "`insert_leaves` advances `next_index` by the number of leaves", the note-tree lemma another stream is proving (`/srv/essey/wt/LEANTREE`); (2) `Step` relates pool values only, and each constructor takes an arbitrary `world`, while the active tree of a rolled pool and `tree_no` live in dynamic fields of the world (`pool.move:659-661`, `:1028-1035`), so no statement about `next_index` survives from one step to the next until the relation threads the world | **BLOCKED** |

**The ghost accounting.** `Flow` (`PoolConserve.lean:333`) has six counters. `Moved a f b` (`:728`) is `Step` with a
flow: the same 23 constructors with the same arguments, each naming its flow. `step_moved` (`:862`) and `moved_step`
(`:889`) prove `Step a b ↔ ∃ f, Moved a f b`, and `Trace` (`:943`) is `Steps` carrying the list of flows
(`trace_steps` `:948`, `steps_trace` `:953`). `tools/check-flow-complete.sh` (run by `run.sh`) fails unless `Moved`,
with its flows removed, is textually `Step`.

Statement against `pool.move`, line by line. The only writes to `balance` and `faucet` in the file are `:277`, `:284`,
`:364`, `:398` and `:1073`; the only writes to `reserved_pairs` and `room_reserved` are `:1055-1060` and `:1065-1067`
(`grep` in the worktree).

| Counter | Constructor(s) | Flow in `Moved` | `pool.move` |
|---|---|---|---|
| `deposited` | `deposit` | `coin.balance.value` | `:364` `p.balance.join(coin::into_balance(coin))` |
| `granted` | `faucet_grant` | `faucet_grant_value(p)` read in the call's world | `:386` reads it, `:398` `p.balance.join(balance::split(&mut p.faucet, value))` |
| `funded` | `fund_faucet` | `c.balance.value` | `:277` `p.faucet.join(coin::into_balance(c))` |
| `withdrawn` | `withdraw` | `amount` | `:487` `pay(p, amount, recipient, ctx)` |
| `relayerPaid` | `transfer`, `transfer2`, `withdraw`, `room_pay_relayer` | the `relayer_fee` (or `fee`) argument | `:426`, `:455`, `:488`, `:630`, each `pay(…)`; `pay` is `:1070-1074`, `balance::split(&mut p.balance, amount)` |
| `faucetTaken` | `take_faucet` | the whole `faucet` value before the call | `:284` `p.faucet.withdraw_all()` |
| none (`Flow.quiet`) | the other 15 | — | no line of theirs writes either bucket |

| Book change | Function | `pool.move` | Lean |
|---|---|---|---|
| `+pairs` to the room's entry and the total | `credit_reserved` | `:1053-1061` | `credit_reserved_balanced` (`PoolReserve.lean:176`), `credit_reserved_total` (`:274`) |
| `−pairs` from both; no-op for 0 | `debit_reserved` | `:1063-1068` | `debit_reserved_balanced` (`:231`), `debit_reserved_total` (`:298`) |
| credit 1 | `room_lock_spend` | `:513` | `room_lock_spend_balanced` (`:393`) |
| debit `from_reserved` | `room_insert` | `:578` | `room_insert_balanced` (`:416`) |
| debit 1, then credit 1 | `room_heartbeat` | `:596`, `:598` | `room_heartbeat_balanced` (`:440`) |
| credit `pairs` | `room_reserve` | `:613` | `room_reserve_balanced` (`:360`), `room_reserve_total` (`:323`) |
| debit `pairs`, nothing for 0 | `room_release` | `:620-621` | `room_release_balanced` (`:376`), `room_release_total` (`:340`) |
| `room_for` | — | `:992-996` | `room_for_iff` (`:523`): the same sum, `2 * reserved_after`, `2 * insert_pairs`, `HEARTBEAT_RESERVE` 64 or 0, `CAP_LEAVES` 1048576 |

**Why these are Lean theorems and not prover obligations.** The Move spec language states one call; it has no
quantifier over call sequences, no sum over a `Table`, and no ghost flow. The sequence theorems are therefore stated
over the generated model in `Proofs/`, built by Lake with the audit and swept by the footprint check with every other
constant of a proof-source module; `--audit-proofs` compares none of their statements with a spec. Four one-call
instances are prover obligations, in `specs/pool_specs/sources/ledger.move`, each proved from the Lean ledger so that a
false `ensures` is refused there:

| Spec (`ledger.move`) | Lean proof (`…/Ledger_Proofs/`) | Proved from | False spec (`mutants/pool/`) |
|---|---|---|---|
| `fund_faucet_ledger` `:15-21`: `faucet' = faucet + c.value()`, `balance' = balance` | `fund_faucet_ledger_correct.lean` | `moved_settles` on `Moved.fund_faucet` | `fund_faucet_ledger-faucet-unchanged.patch` |
| `room_pay_relayer_ledger` `:24-31`: `balance' = balance − fee`, `faucet' = faucet` | `room_pay_relayer_ledger_correct.lean` | `moved_settles` on `Moved.room_pay_relayer` | `room_pay_relayer-fee-taken-twice.patch` |
| `room_reserve_book` `:34-38`: `reserved_pairs' = reserved_pairs + pairs` | `room_reserve_book_correct.lean` | `room_reserve_total` | `room_reserve-total-unchanged.patch` |
| `room_release_book` `:41-45`: `reserved_pairs' = reserved_pairs − pairs` | `room_release_book_correct.lean` | `room_release_total` | `room_release-total-rises.patch` |

The other coin-moving entries already had specs and false-spec mutants (`deposit`, `faucet_grant`, `transfer`,
`transfer2`, `withdraw`, `pay`, `take_faucet`; table above); `PoolConserve.lean` imports their proof files for the
`*_noabort` lemmas, so those mutants stop it from building too.

**Not covered.** The base case is read from source, not from a model: `create` writes `balance: balance::zero()`,
`faucet: balance::zero()`, `reserved_pairs: 0`, `room_reserved: table::new(ctx)` (`pool.move:211-214`), and the
generated project renders no `new_pool` or `create` (UNVERIFIED in Lean). Where a paid coin goes is the transfer
model's one ghost address (the entries checkpoint above); the flows count what leaves `balance`, not who receives it.
`#[test_only]` functions are outside `Step` by the completeness gate's rule. A function added to `pool.move` later
reopens every theorem here until `Step` and `Moved` name it.

A false spec cannot test the sequence theorems. They were tested with a wrong `pool.move`, in a copy, by
`/home/prover/lcons/modelmut.sh` on the build server (outside `run.sh`; logs `/home/prover/lcons/modelmut<X>.log`):

| Wrong `pool.move` (copy) | Claim under test | Lean errors in the unchanged proofs |
|---|---|---|
| A: `take_faucet` empties `balance` instead of `faucet` (`:284`) | L1.6 | `Proofs/PoolConserve.lean:399,402` (`take_faucet_ledger`), `Admin_Proofs/take_faucet_correct.lean:30` |
| B2: `room_pay_relayer` pays `0` (`:630`) | L1.6 | `Proofs/PoolConserve.lean:578` (`room_pay_relayer_ledger`) and nothing else |
| B: `room_pay_relayer` pays twice | L1.6 | stops earlier, at `Proofs/PoolSpend.lean:272` (`room_pay_relayer_nul`); `PoolConserve.lean` imports that file and was not reached, so B says nothing about the ledger by itself |
| C: `credit_reserved` without `p.reserved_pairs = p.reserved_pairs + pairs` (`:1060`) | L1.24 book | `Proofs/PoolReserve.lean:188,199,200,206,226,228` (`credit_reserved_balanced`), `:284,287,293,296` (`credit_reserved_total`); `PoolConserve.lean` stays green, as it should |
| D: `room_for` adds `reserved_after` once, not twice (`:993`) | L1.24 arithmetic | `Proofs/PoolReserve.lean:557` (`room_for_iff`) and nothing else |
| E: `check_spend` without `assert!(n0 != n1, E_DUP_NULLIFIER)` (`:1002`) | L1.12 | `Proofs/PoolFrame.lean:418,419,423` (`check_spend_noabort`), `Nullifiers_Proofs/mark_spent_correct.lean:12`; `PoolSpend.lean` and `PoolNotes.lean` import that file and were not reached |

**Footprints** (`#print axioms` on the build server, `/home/prover/lcons/ax.out`). `conservation`, `conservation_int`,
`conservation_whole`, `moved_settles`, `step_moved`, `moved_step`, `steps_trace`, `trace_steps`, `steps_balanced`,
`step_balanced`, `room_reserve_total`, `room_release_total`, `note_spent_once`, `call_spends_two_notes`:
`[propext, Classical.choice, Quot.sound]`. `room_le_total`: `[propext, Quot.sound]`. `room_for_iff`:
`[propext, Quot.sound, essey_v4_pool.Pool.large_uint_u64_1048576_val._native.native_decide.ax_1_1]`, and the four
`*_admitted` theorems the same with `Classical.choice`. That last name is the generated numeral fact
`large_uint_u64_1048576.val = 1048576` (`CAP_LEAVES`, declared in the generated module `essey_v4_pool.Pool`); the
proofs cite `large_uint_u64_1048576_val` and write no `native_decide`. No theorem here names the Groth16 axiom.

**Checked on the build server (`/home/prover/lcons`, 2026-12-17).** `FORK=/home/prover/lean3-fix2/forkF bash
formal/run.sh` exited 0 after 12,822 s at 15:12:20Z (`run1.out`; the box was shared and CPU-capped). Pool clean-room
audit: `37 proven, 0 conditional, 0 declared, 5 trusted, 0 smt_trusted, 0 sorry, 0 suspicious, 0 missing,
0 statement_mismatch`; footprint check: `37 proofs, 42 proof modules, every axiom counted by the ledger`, and the same
line from the e211169e1 copy of `check-footprints.sh` with `FOOTPRINT_SHARE` set (`fp3-final.log`, rc 0). All 25
mutants rejected and all 6 probes refused. The four new false specs, each a Lean error in its unchanged proof
(`run-logs/<name>.audit.log`): `fund_faucet_ledger-faucet-unchanged` at `Ledger_Proofs/fund_faucet_ledger_correct.lean:30`,
`room_pay_relayer-fee-taken-twice` at `room_pay_relayer_ledger_correct.lean:39`, `room_reserve-total-unchanged` at
`room_reserve_book_correct.lean:24`, `room_release-total-rises` at `room_release_book_correct.lean:27`, all
`Type mismatch`. The `TRUST-LEDGER.md` rows for these theorems are for the ledger's owner to add.

## Note tree checkpoint (LEANTREE, 2026-12-17)

What `insert_leaves` (`pool.move:1014-1026`) does to the active note tree, proved over the generated model in
`specs/pool_specs/lean/Proofs/PoolTree.lean`. The loop writes the tree back two ways: into `Pool.tree` while the tree
number is 0, and under `ActiveTreeKey` after a roll (`active_mut`, `pool.move:1032-1034`); both are covered.

| Statement | Theorem (`Proofs/PoolTree.lean`) |
|---|---|
| An `insert_leaves` that returns, over an even leaf vector: `tree_no` is as it was; the active tree's `next_index` grew by exactly `leaves.length()` over the naturals; the active tree equals `insert_pair` folded over `(leaves[0], leaves[1])`, `(leaves[2], leaves[3])`, … in that order (`foldPairs` `:181`) | `insert_leaves_tree` `:505`, from the loop invariant `insert_loop_tree` `:369` (induction on the leaves left) |
| An `insert_pair` that returns gives back the old `next_index`, keeps the borrow it was handed and adds exactly 2 | `insert_pair_ok` `:217`; `insert_pair_correct` (`Capacity_Proofs/insert_pair_correct.lean:14`) now cites it |
| `insert_pair` computes its tree from the tree's value, not from where the tree is borrowed | `insert_pair_val` `:170` |
| A write under `ActiveTreeKey` leaves the `TreeNoKey` presence check and read as they were | `has_set_other_type` `:42`, `borrow_set_other_type` `:56` |
| `joinsplit`, `joinsplit2`: `tree_no` kept, `next_index + 4`; `pay` writes neither `id`, `tree` nor a dynamic field | `joinsplit_tree` `:584`, `joinsplit2_tree` `:616`, `pay_same` `:565` |

**Roll-over.** `insert_leaves` never starts a new tree: its body has no call to `roll_tree` and the first clause above
proves the tree number unchanged. When the active tree has no room the callers' `room_for` test aborts `E_CAPACITY`
first (`pool.move:360`, `:394`, `:853`, `:898`), and a full tree makes `insert_pair` abort `E_TREE_FULL`
(`merkle_tree.move:54`). `roll_tree` (`pool.move:636-648`) is a separate entry that returns only when that `room_for`
test fails; it has no tree theorem here (since 2026-12-20: `Proofs/RollTree.lean`, section "Wave 2 P0-P1").

**Positions.** The model stores no leaf: `Tree` keeps `filled`, `zeros`, `root`, `roots` (`merkle_tree.move:15-24`) and
`event::emit` only counts events, so "leaf `j` sits at position `next_index + j`" has no statement. What stands in
for it is the fold above together with `insert_pair`'s own contract (it returns the position it wrote its pair at).

**Still open.** The room-gate capacity clause (`next_index + 2·reserved_pairs ≤ cap_leaves` kept by the inserting room
entries) lives with `Proofs/RoomGate.lean` on an internal development branch; it needs `insert_leaves_tree` from this branch and
is not proved on either. `tree_no` and `next_index` after `withdraw` and the room entries carry no clause yet.
(Since then: the capacity clause is `sources/room_capacity.move`; `withdraw`'s clauses and `roll_tree`'s are in section
"Wave 2 P0-P1".)

**Checked on the build server (`/home/prover/leantree`).** `FORK=/home/prover/lean3-fix2/forkF bash formal/run.sh`
exited 0 after 12,575 s at 2026-12-17T15:21:07Z (`run3.out`): pool clean-room audit `33 proven, 0 conditional,
0 declared, 5 trusted, 0 smt_trusted, 0 sorry, 0 suspicious, 0 missing, 0 statement_mismatch`; footprint check
`33 proofs, 36 proof modules, every axiom counted by the ledger`; 29 mutants rejected, 6 probes refused.

| False spec (`formal/mutants/pool/`) | Rejected at (`run-logs/<name>.audit.log`, `/home/prover/leantree`) |
|---|---|
| `deposit-three-leaves.patch`: `next_index + 3` | `Deposit_Proofs/deposit_correct.lean:130`, `unsolved goals` |
| `deposit-tree-changes.patch`: `tree_no' != tree_no` | `Deposit_Proofs/deposit_correct.lean:129`, `unsolved goals` |
| `faucet_grant-one-leaf.patch`: `next_index + 1` | `Deposit_Proofs/faucet_grant_correct.lean:136`, `unsolved goals` |
| `faucet_grant-tree-changes.patch` | `Deposit_Proofs/faucet_grant_correct.lean:135`, `unsolved goals` |
| `transfer-five-leaves.patch`: `next_index + 5` | `Transfer_Proofs/transfer_correct.lean:118`, `unsolved goals` |
| `transfer-tree-changes.patch` | `Transfer_Proofs/transfer_correct.lean:116`, `unsolved goals` |
| `transfer2-two-leaves.patch`: `next_index + 2` | `Transfer_Proofs/transfer2_correct.lean:123`, `unsolved goals` |
| `transfer2-tree-changes.patch` | `Transfer_Proofs/transfer2_correct.lean:121`, `unsolved goals` |

Wrong `pool.move` or `merkle_tree.move`, in a copy (`/home/prover/leantree/modelmut.sh`): `insert_pair` setting
`next_index = index + 4` fails `Proofs/PoolTree.lean:84,118`; `active_mut` returning `&mut p.tree` after a roll fails
`Proofs/PoolTree.lean:276,468`. A loop bound `i + 2 < n` and a step `i = i + 4` already fail the older
`Proofs/PoolFrame.lean:38,61,69` and `:62`, so the build stops before it reaches the tree proofs.

`run.sh` aborts when a patch no longer applies (`patch` under `set -e`): two older `n0 == n1` patches for
`transfer.move` had to be regenerated after the new clauses moved their context.

## Pool admin and key-pin authority (LEANADMIN, 2026-12-17)

Paths are under `specs/pool_specs/`; `PoolAdmin.lean` and `PoolSpend.lean` are in `lean/Proofs/`; `pool.move` is
`move/v4/pool/sources/pool.move`. Every theorem is over the generated model, for a call that returns.

| Statement | Where |
|---|---|
| A step either is a `pin_vk` call or leaves the key fields (`vkOf`, `PoolAdmin.lean:133`) and every `CapsPinKey` entry as they were | `step_keys`, `PoolAdmin.lean:859` |
| Over steps whose outside changes satisfy `Frame`: keys as they were, or the sequence holds a `pin_vk` call | `keys_change_needs_pin`, `PoolAdmin.lean:916` |
| With no `pin_vk` call the pool's keys stay, and `verify` accepts and refuses the same proofs of every kind | `unpinned_keys`, `unpinned_verify`, `PoolAdmin.lean:946`, `:1052` |
| `pin_vk` returns only at version 2 or below with kind 10, 11 or 12 (`pool.move:307-309`) | `pin_vk_guards`, `PoolAdmin.lean:1187` |
| Kind 10 and kind 11: exactly that kind's three fields are written, world as it was | `pin_vk_js`, `pin_vk_dep`, `PoolAdmin.lean:1200`, `:1214` |
| Kind 12: `Pool` value as it was; the `CapsPinKey` field then holds the key object's key, version and hash | `pin_vk_caps`, `PoolAdmin.lean:1229` |
| Kind 12: the world changes by that one `Dynamic_field.set` under `CapsPinKey` and nothing else | `pin_vk_caps_world`, `PoolAdmin.lean:1252` |
| Kinds 10 and 11: a second pin returns whatever key was pinned before | `pin_vk_returns`, `PoolAdmin.lean:1274` |
| `allow_room`, `deny_room` write `allowed_rooms` only; `migrate` writes `version := 2` only; `set_mode` writes `mode` only | `PoolAdmin.lean:1060`, `:1068`, `:1076`, `:1086` |
| `fund_faucet` raises `faucet` by the coin's value, world as it was; `take_faucet` writes `faucet` only | `PoolAdmin.lean:1106`, `:1113`, `:1132` |
| `set_faucet_grant`, `set_edge_fee_cfg`: `Pool` value as it was, one write under `GrantKey` / `EdgeFeeKey` | `PoolAdmin.lean:1145`, `:1160` |
| Eight `<fn>_admin_frame` specs and `pin_vk_pins`: balance, faucet, mode and the getters `vk_version`, `vk_hash` for kinds 10, 11, 12 | `sources/admin.move:39-190` |

**Mode transitions.** `set_mode` returns exactly when the pool is at version 2 or below and the new mode is 0, 1 or 2;
it does not read the mode the pool is in (`pool.move:269-273`; `set_mode_returns_iff`, `PoolAdmin.lean:1097`). So
closed to live is allowed. `take_faucet` runs only in mode 2 and leaves the faucet reserve at 0 (`pool.move:281-285`;
`take_faucet_spec`, `sources/admin.move:28-33`), so after `take_faucet` and a reopen with `set_mode` the pool is live
with an empty faucet.

**Sequences and the one assumption.** `Steps` (`PoolSpend.lean:839`) allows any change to the world between two pool
calls (`outside`, `:842`), and `spent_stays_spent` (`:845`) and `no_second_spend` (`:979`) hold over it with no
assumption. The key theorems are over `FramedSteps` (`PoolAdmin.lean:903`) and `Unpinned` (`:938`), whose outside
changes satisfy `Frame` (`PoolAdmin.lean:894`): a change made by code outside `pool.move` leaves the pool's own
`CapsPinKey` dynamic-field entries as they were, and may change everything else in the world. `Frame` is a statement
about Move, taken as a hypothesis: a dynamic field under a pool's id is written through `&mut UID`, the `Pool` fields
are private to `pool.move` (`pool.move:87-108`), and `tools/check-step-complete.sh:121` refuses an open pool function that
returns `&mut`. `TRUST-LEDGER.md` records `Frame` as an assumption of
`keys_change_needs_pin`, `unpinned_keys` and `unpinned_verify` (section "Assumptions about Move").

| False spec (`formal/mutants/pool/`) | Rejected at (`lean/essey_v4_pool_specs/Admin_Proofs/`) |
|---|---|
| `fund_faucet-faucet-unchanged.patch` | `fund_faucet_admin_frame_correct.lean:12` |
| `migrate-changes-mode.patch` | `migrate_admin_frame_correct.lean:12` |
| `set_faucet_grant-repins-kind-12.patch` | `set_faucet_grant_admin_frame_correct.lean:12` |
| `take_faucet-rewrites-hash-10.patch` | `take_faucet_admin_frame_correct.lean:12` |
| `set_mode-rewrites-version-11.patch` | `set_mode_admin_frame_correct.lean:12` |
| `set_mode-refuses-mode-2.patch` | `set_mode_correct.lean:10` |
| `pin_vk-accepts-kind-13.patch`, `pin_vk-version-not-stored.patch`, `pin_vk-rewrites-another-kind.patch` | `pin_vk_pins_correct.lean:12` |

| Wrong `pool.move`, in a copy | First failing proof |
|---|---|
| A: `migrate` also writes `vk_js_hash` | `PoolAdmin.lean:447` (`migrate_vk`), `:1078` |
| B: `roll_tree` rewrites the `CapsPinKey` value | `PoolAdmin.lean:518` (`roll_tree_vk`) |
| C: `pin_vk` without the `known_kind` assert | `PoolSpend.lean:181` (`pin_vk_nul`); the build stops there, before `pin_vk_guards` |
| D: `deposit` writes `vk_dep_hash` | `PoolAdmin.lean:802` (`deposit_vk`) |
| E: `set_edge_fee_cfg` adds under `CapsPinKey` | `PoolAdmin.lean:493` (`set_edge_fee_cfg_vk`), `:1166` |
| F: `fund_faucet` joins into `balance` | `PoolAdmin.lean:1108`, `:1124`, `:1128` |
| G: `pin_caps_vk` rewrites `GrantKey` when it exists | `PoolAdmin.lean:1237` (`pin_vk_caps`), `:1260` (`pin_vk_caps_world`) |
| H: `pin_caps_vk` rewrites `GrantKey` unconditionally | `PoolAdmin.lean:1237`, `:1260` |

## Groth16 full Lean verifier: measured scope (not built)

Sui's path, read from source: `sui-move-natives/src/crypto/groth16.rs:104,248,251` → fastcrypto `076bf5ad`
`bn254/api.rs:25-63`, `bn254/verifier.rs:88-123` → ark-groth16 0.4.0 `verifier.rs:25-35,49,62` (3-pair multi-Miller loop +
final exponentiation), arkworks validated compressed decoding (`ark-ec short_weierstrass/mod.rs:69,146`). Rust behind it:
ark-ff 4,582, ark-ec 2,146, ark-bn254 473, ark-groth16 192, ark-serialize flags 58, fastcrypto bn254 974 lines (`wc -l`,
tests excluded). Mathlib has the elliptic-curve group law (non-executable) and no pairing; no Lean 4 BN254 or pairing
implementation was found. Spike on the build server (core Lean, compiled): BN254 Fp multiply-reduce 0.43 µs, Fp inverse
0.18 ms, full-width G1 scalar multiplication 66 ms affine; extrapolated 0.1–1 s per verification compiled, far beyond
kernel `decide` (a concrete check would need `native_decide`).

| Scope | Lean LOC | Hours |
|---|---|---|
| (a) executable verifier byte-for-byte with Sui (fields and towers, G1/G2, decoding and subgroup checks, Miller loop, final exponentiation, Groth16 prepare/verify, vectors against the native) | 1,850–2,700 | 70–130 |
| (b1) proof that the fast verifier equals a plain reference one | — | 150–300 |
| (b2) curve formulas against Mathlib's group law and a real pairing (Mathlib has none) | — | 600–2,000+ |

Even with (a)+(b), `Groth16.verify_groth16_proof_internal_sound` stays: knowledge soundness is computational. The estimates
are extrapolations from the counts and the spike, not measurements of a build (per-pairing operation counts UNVERIFIED).

## Room gate checkpoint (LEANROOM, 2026-12-17)

Target: `move/v4/pool/sources/pool.move` as on an internal development branch 2c35bd0c8, unchanged by this work. Prover: the fork
binary sha256 `c4fcc614630dc8a59b3a5163ab7a33eacac71975e22d31cedc909bcfe9b53567` (`/home/prover/lean3-fix2/forkF` on
the build server). Property ids (R1 to R6, X1) are those of the 2026-12-17 scope additions, sections 3 and 4. Spec:
`specs/pool_specs/sources/room.move`, eleven obligations. Proofs:
`specs/pool_specs/lean/essey_v4_pool_specs/Room_Proofs/`. Shared lemmas: `specs/pool_specs/lean/Proofs/RoomGate.lean`.
Every spec is `ignore_abort`: each `ensures` holds whenever the entry returns, so a clause over the old state reads
"the entry aborts unless it holds".

The pool has public getters for the fields the room gate reads (`reserved_pairs` `pool.move:667`, `room_reserved`
`:669`, `mode` `:673`, `version` `:675`, `room_allowed<T, W>` `:715`, `cap_leaves` `:727`, `heartbeat_reserve`
`:729`), so most of the gate is stated in Move and checked as prover obligations. Three kinds of statement are Lean
theorems over the generated model, because the spec language has no form for them: an abort code, a clause over every
room or every nullifier, and the sum over the reservation table. Lake checks them and `tools/check-footprints.sh`
sweeps their footprints with every other constant of a proof-source module. They are absent from `obligations.toml`,
so `--audit-proofs` compares none of their statements with a spec.

| Property | Prover obligations (spec, theorem `<entry>_correct`) | Lean theorems over the model | Open inside the property |
|---|---|---|---|
| R1 witness gate | each of the eight room entries returns only if `room_allowed<T, W>(old)`, and `W` is still allowed after it: `room.move:87-117`, `room.move:59-84`, `room.move:24-56`, `room.move:120-144`, `room.move:147-170`, `room.move:173-186`, `room.move:189-201`, `room.move:204-217`. `allow_room` leaves `W` allowed (`room.move:220-228`) | the abort code: when the entry's version and mode check passes and `W` is not allowed, the entry aborts with the generated constant for 41_008, whatever its other arguments: `room_lock_spend_gate` (`Room_Proofs/room_lock_spend_correct.lean:12`), `room_spend_gate` (`Room_Proofs/room_spend_correct.lean:12`), `room_apply_gate` (`Room_Proofs/room_apply_correct.lean:12`), `room_insert_gate` (`Room_Proofs/room_insert_correct.lean:12`), `room_heartbeat_gate` (`Room_Proofs/room_heartbeat_correct.lean:12`), `room_reserve_gate` (`Room_Proofs/room_reserve_correct.lean:12`), `room_release_gate` (`Room_Proofs/room_release_correct.lean:12`), `room_pay_relayer_gate` (`Room_Proofs/room_pay_relayer_correct.lean:12`). No room entry writes `allowed_rooms`: `room_lock_spend_allow_list` (`Proofs/RoomGate.lean:1340`), `room_spend_allow_list` (`Proofs/RoomGate.lean:1336`), `room_insert_allow_list` (`Proofs/RoomGate.lean:1346`), `room_heartbeat_allow_list` (`Proofs/RoomGate.lean:1352`), `room_reserve_allow_list` (`Proofs/RoomGate.lean:1356`), `room_release_allow_list` (`Proofs/RoomGate.lean:1360`), `room_pay_relayer_allow_list` (`Proofs/RoomGate.lean:1365`), and `room_apply_keeps_reservation`. `allow_room` and `deny_room` write no other field: `allow_room_effect` (`Room_Proofs/allow_room_correct.lean:12`), `deny_room_effect` (`Room_Proofs/deny_room_correct.lean:13`). `assert_new_business_room` returns the world it was given: `assert_room_world` (`Proofs/RoomGate.lean:1033`) | "`allowed_rooms` is written only by `create`, `allow_room`, `deny_room`" is proved for the eight room entries; the thirteen other public functions that take `&mut Pool` (`migrate` `pool.move:246`, `set_faucet_grant`, `set_edge_fee_cfg`, `set_mode`, `fund_faucet`, `take_faucet`, `pin_vk`, `deposit`, `faucet_grant`, `transfer`, `transfer2`, `withdraw`, `roll_tree` `:636`) carry no such theorem here. `create` (`pool.move:205-230`) is not rendered: the empty list at `:215` is read, not proved. That only `W`'s module can pack `W` is Move's rule, a ledger entry for the ledger's owner |
| R2 reservation accounting | the per-function table: `room_lock_spend` `+1, +1`; `room_reserve` `+pairs, +pairs`; `room_release` `−pairs, −pairs` and `held ≥ pairs`; `room_insert` `−from_reserved` both, `from_reserved ≤ held` and `≤ leaves/2`; `room_heartbeat` `0, 0` and `held ≥ 1`; `room_apply`, `room_spend`, `room_pay_relayer` leave `reserved_pairs` as it was. The capacity test of each row, over `next_index` read before the call: `room.move:87-117` and the specs above. `room_reserve` leaves `next_index + 2·reserved_pairs + 64 ≤ cap_leaves` in the state it returns (`room.move:173-186`) | I-RES first clause, `reserved_pairs = Σ room_reserved` with no room listed twice (`resInv`, `Proofs/RoomGate.lean:1169`): kept by every room entry, `allow_room` and `deny_room` (`room_lock_spend_keeps_sum` (`Room_Proofs/room_lock_spend_correct.lean:26`), `room_spend_keeps_sum` (`Room_Proofs/room_spend_correct.lean:24`), `room_apply_keeps_sum` (`Room_Proofs/room_apply_correct.lean:47`), `room_insert_keeps_sum` (`Room_Proofs/room_insert_correct.lean:24`), `room_heartbeat_keeps_sum` (`Room_Proofs/room_heartbeat_correct.lean:25`), `room_reserve_keeps_sum` (`Room_Proofs/room_reserve_correct.lean:23`), `room_release_keeps_sum` (`Room_Proofs/room_release_correct.lean:23`), `room_pay_relayer_keeps_sum` (`Room_Proofs/room_pay_relayer_correct.lean:24`), `allow_room_effect`, `deny_room_effect`); it holds for an empty table with `reserved_pairs = 0` (`resInv_base` (`Proofs/RoomGate.lean:1473`)). Under it no room holds more than the total, so `:575` and `:1067` cannot underflow once the `held` test passed: `held_le_total` (`Proofs/RoomGate.lean:1302`). Rooms other than `room` keep their reservation: `held_credited_ne` (`Proofs/RoomGate.lean:313`), `held_debited_ne` (`Proofs/RoomGate.lean:326`) | I-RES second clause (`next_index + 2·reserved_pairs ≤ 2^20` in every reachable state) is open for the five inserting entries: each one's test is proved, the step "the active tree's `next_index` grew by the leaves inserted" is not (below). `roll_tree` (`pool.move:636-648`) is not rendered. The sum is not proved kept by the pool entries outside the room gate |
| R3 `room_apply` | returns only if: `mode != 2`, `version == 2`, `W` allowed, `nulls.length() == 2`, `leaves.length() == 4`, `encs.length() == 4`, all four leaves below `domains::r()`, all four ciphertexts 128 bytes, `next_index + 2·reserved_pairs + 4 ≤ cap_leaves`, both nullifiers below `r`, `root` known, `nulls[0] != nulls[1]`, neither spent before. Effect: both spent after; `balance`, `faucet_balance`, `mode`, `reserved_pairs` as before (`room.move:24-56`, sixteen clauses plus the two of R1) | the spent set after is the old one plus `nulls[0]` and `nulls[1]`; `room_reserved` (the whole table) and `allowed_rooms` are as before; every field outside `tree` equals the old pool's with the two nullifiers added: `room_apply_keeps_reservation` (`Room_Proofs/room_apply_correct.lean:26`) | the converse (every condition holds, so the call returns) is open: it needs `insert_pair` and the dynamic-field reads not to abort, which is a statement about the tree's shape. "Four leaves are appended in order" is open (below). Abort codes other than 41_008 are not stated |
| R5 witness confinement | a check, not a theorem (below) | | |
| R6 `deny_room` | after `deny_room<T, W>`, `room_allowed<T, W>` is false, and `balance`, `faucet_balance`, `mode`, `reserved_pairs` are as before (`room.move:231-239`). With R1 every room entry called with `W` on that pool aborts | the call writes no field but `allowed_rooms`, and keeps the sum: `deny_room_effect` (`Room_Proofs/deny_room_correct.lean:13`). Another witness type keeps its answer: `deny_room_other` (`Proofs/RoomGate.lean:949`) | the code of that abort is 41_008 when the version and mode checks pass; when one of them fails first, the entry aborts with that check's code |
| X1 the loan package holds no reservation | `room_apply` leaves `reserved_pairs` as it was (`room.move:24-56`); `assert_new_business_room` returns only if `next_index + 2·reserved_pairs + 2·pairs + 64 ≤ cap_leaves` and takes `&Pool` (`room.move:244-250`) | `room_apply` leaves every room's reservation as it was: `room_apply_keeps_reservation` (`Room_Proofs/room_apply_correct.lean:26`). `assert_new_business_room` returns the world unchanged: `assert_room_world` (`Proofs/RoomGate.lean:1033`) | that the loan package calls no other pool function that takes `&mut Pool` is the R5 check, not a theorem. "`reserved_pairs = 0` in every reachable state of a pool whose allow list is `{LoanW4}`" also needs the frame of the pool's own entries, which is not proved here |

**R5, checked 2026-12-17.** `git grep -n LoanW4 2c35bd0c8 -- move/v4/loan/sources` prints `action.move:72` (the
declaration, `has drop`), `:457` and `:458` (the two `room_apply` calls). A word-bounded `git grep` at 2c35bd0c8 over
`move/v4/loan/sources` for the name of every function that takes `&mut Pool` (the eight room entries, `roll_tree`,
`allow_room`, `deny_room`, `migrate`, `set_faucet_grant`, `set_edge_fee_cfg`, `set_mode`, `fund_faucet`,
`take_faucet`, `pin_vk`, `deposit`, `faucet_grant`, `transfer`, `transfer2`, `withdraw`), comment lines removed,
prints four lines: the two `pool::room_apply` calls at `action.move:457` and `:458`, and `state_book.move:59` and
`:60`, which call the framework module `sui::transfer` (`transfer::share_object`, `transfer::public_transfer`) and no
pool function. The search is by name, so a method-style call would show too. Read of
`https://graphql.testnet.sui.io/graphql` at 2026-12-17T07:07Z: pools `0x9fa2…b647` and `0x637f…cca3`
(`deployments/essey-v4.testnet.json`) each show `allowed_rooms` =
`[848ead553223013ebe04b07c15731a5f49a20c0b64c4225458ff2abca3b40f0a::action::LoanW4]`, `reserved_pairs` 0,
`room_reserved` size 0, `version` 2, `mode` 0.

**"Before any write".** The Lean model maps the old state to the new one and gives the abort result apart; it has no
order of statements. The statement proved is "the entry returns only if `W` is allowed". A Move transaction that
aborts commits no write, so this is the same property.

**Abort code.** The generator keeps 41008 behind an opaque constant, `essey_v4_pool.Pool.large_uint_u64_41008`, and
proves its value with `native_decide`. The gate theorems name the constant and do not use that value fact, so their
footprints stay at Lean's three axioms. `cap_leaves` is the same kind of constant (`large_uint_u64_1048576`): the
capacity clauses compare against `pool::cap_leaves()`, never against the literal.

**Model.** `Table` is a list of key-value pairs and `VecSet` a list (`output/Sui/TableNatives.lean`,
`Vec_setNatives.lean`); `type_name::with_defining_ids<W>` is modeled by the type's code
(`output/MoveStdlib/Type_nameNatives.lean:76`). The gate theorems hold for any `W`: none depends on what the name is.
`old.next_index()` written after the call is evaluated in the world the call left, so each capacity clause reads
`next_index` before the call (`room.move:5-6`).

**The open step.** `insert_leaves` writes the active tree through the generated path tests `Mutation.isParent` and
`Mutation.isParentHyper` and, once a tree has rolled, through `Dynamic_field.set` under `ActiveTreeKey` (generated
`output/essey_v4_pool/Pool.lean`, `insert_leaves.while_0`). `insert_leaves_frame` (`Proofs/RoomGate.lean:228`) proves
that loop writes nothing of the pool outside `tree`. What it does to `tree` and to that dynamic field is not proved:
no theorem here relates `next_index` after the loop to `next_index` before it. `insert_pair_correct` (one pair, `+2`)
is the only step in place. This one gap holds back "four leaves appended", I-RES's second clause for the inserting
entries, and the converse of R3.

**Checked on the build server (`/home/prover/leanroom`, 2026-12-17).** `FORK=/home/prover/lean3-fix2/forkF bash
formal/run.sh` exited 0 after 6,792 s at 09:54:28Z (`run1.out`), on a shared server under load. Pool clean-room audit:
`16 proven, 0 conditional, 0 declared, 4 trusted, 0 smt_trusted, 0 sorry, 0 suspicious, 0 missing, 0
statement_mismatch, 0 statement_unverified, 0 spec_no_obligation`; footprint check: `16 proofs, 17 proof modules,
every axiom counted by the ledger`. `#print axioms` on each of the eleven `_correct` theorems, the eight `_gate` and
eight `_keeps_sum` theorems, `allow_room_effect`, `deny_room_effect` and `room_apply_keeps_reservation` prints
`[propext, Classical.choice, Quot.sound]` or a subset (`assert_new_business_room_correct`, `held_le_total`,
`assert_room_world`: `[propext, Quot.sound]`; `resInv_base`: none). The stricter `tools/check-footprints.sh` in the
index of the internal development branch worktree (sha256 `340452fa68c51347…`), run on the same output with `FOOTPRINT_SHARE` set
to that fork's `share/sui-lean`, prints the same line and exits 0 (`fp3.log`). `TRUST-LEDGER.md` records their footprints
since the integration run (Integration checkpoint below).

| False clause (`formal/mutants/pool/`) | Property | Rejected at (Lean error in the unchanged proof) |
|---|---|---|
| `room_apply-witness-not-allowed.patch`: `room_allowed<T, W>(old)` negated | R1 | `Room_Proofs/room_apply_correct.lean:118`, `Type mismatch` |
| `room_apply_gate-returns-when-not-allowed.patch`: `room_apply_gate` concluding `allowed = false` (Lean statement) | R1 | `Room_Proofs/room_apply_correct.lean:21`, `Type mismatch` |
| `room_reserve-total-off-by-one.patch`: `reserved_pairs' = reserved_pairs + pairs + 1` | R2 | `Room_Proofs/room_reserve_correct.lean:57`, `unsolved goals` |
| `room_insert-room-keeps-reservation.patch`: `room_reserved(room)` unchanged by `room_insert` | R2 | `Room_Proofs/room_insert_correct.lean:80`, `Type mismatch` |
| `room_heartbeat-drops-a-pair.patch`: `room_reserved(room)' = room_reserved(room) − 1` | R2 | `Room_Proofs/room_heartbeat_correct.lean:73`, `unsolved goals` |
| `assert_new_business_room-reserve-65.patch`: a heartbeat reserve of 65 | R2, X1 | `Room_Proofs/assert_new_business_room_correct.lean:31`, `omega could not prove the goal` |
| `room_apply-nullifier-spent-before.patch`: `old.is_spent(nulls[0])` | R3 | `Room_Proofs/room_apply_correct.lean:94`, `Tactic rfl failed` |
| `room_apply-capacity-five-leaves.patch`: exit room for five leaves | R3 | `Room_Proofs/room_apply_correct.lean:112`, `omega could not prove the goal` |
| `deny_room-still-allowed.patch`: `room_allowed<T, W>(p)` after `deny_room` | R6 | `Room_Proofs/deny_room_correct.lean:41`, `unsolved goals` |
| `deny_room-changes-mode.patch`: `p.mode() != old.mode()` | R6 | `Room_Proofs/deny_room_correct.lean:39`, `unsolved goals` |
| `deny_room_effect-still-allowed.patch`: `deny_room_effect` concluding `allowed = true` (Lean statement) | R6 | `Room_Proofs/deny_room_correct.lean:20`, `Application type mismatch` |
| `room_apply-reserves-a-pair.patch`: `reserved_pairs' = reserved_pairs + 1` after `room_apply` | X1 | `Room_Proofs/room_apply_correct.lean:104`, `unsolved goals` |
| `room_apply_keeps_reservation-table-credited.patch`: the table after `room_apply` credited by one pair (Lean statement) | X1 | `Room_Proofs/room_apply_correct.lean:45`, `Application type mismatch` |

Three of these change a Lean statement in a proof file and leave its proof alone, because no spec clause carries that
statement. `run.sh` reported all 19 mutants rejected (these 13, the 3 earlier pool mutants, 1 smoke, 2 loan) and all 6
probes refused. The two loan mutants count as rejected only because the loan proofs are still open.

A wrong `pool.move` was audited against the unchanged specs and proofs, in a copy, by
`/home/prover/leanroom/modelmut.sh` (outside `run.sh`, whose patches reach the spec package only):

| Wrong `pool.move` (copy) | Lean errors in the unchanged proofs |
|---|---|
| A: `room_apply` without its `witness` call | `Proofs/RoomGate.lean:520` (`room_apply_noabort`) and `:820` (`room_apply_refuses`); every room proof imports that file |
| B: `credit_reserved` without `p.reserved_pairs = p.reserved_pairs + pairs` | `Proofs/RoomGate.lean:296` (`credit_val`), `:341` and `:352` (`credit_noabort`) |
| C: `deny_room` inserting `W` when absent, removing nothing | `Proofs/RoomGate.lean:921` (`deny_room_val`) |
| D: `room_apply` testing exit room for one pair, not two | `Proofs/RoomGate.lean:530` (`room_apply_noabort`) and `:542` (`room_apply_effect`) |

**For the merge.** `Proofs/RoomGate.lean` carries its own copies of `ar_bind`, `ar_if`, `ar_unless`, `tree_no_world`,
`active_world`, `room_for_world`, `known_root_world`, `live_mode`, `live_new_mode` and `check_spend_noabort`, which
an internal development branch states in `Proofs/PoolFrame.lean`. The namespaces differ (`Proofs.RoomGate`,
`Proofs.PoolFrame`); the two files were not built in one package here (the
integration run below builds them together). The getters listed above, present in
`pool.move` at 2c35bd0c8, cover what the scope's blocker B7 planned accessors for.

## Integration checkpoint (LEANINT, 2026-12-17)

an internal development branch merges four reviewed branches into an internal development branch e211169e1 (the hardened footprint
checker, patch 0007): an internal development branch d5ce2bf7a, an internal development branch f42df2f98, an internal development branch
14c5554b0 (which contains an internal development branch) and an internal development branch 0b77416a9. Git merged them with no conflict.
One line was changed by hand: the clean-room loop of `run.sh` runs `smoke pool_specs loan_specs digest_specs`
(`run.sh:53` at the time, `run.sh:61` after the second integration, `run.sh:78` after the final one), so the loan proofs are audited in the clean room too (REV-LEANLOAN-r1 LOW). `Proofs/PoolFrame.lean`,
`Proofs/PoolSpend.lean` and `Proofs/RoomGate.lean` build in one package: their duplicate lemma names sit in different
namespaces and no proof file imports both `RoomGate` and `PoolFrame`.

What the merged branches prove, beyond the pool and room checkpoints above:

- Loan (`specs/loan_specs`): `act_correct` (`Action_Proofs/act_correct.lean:132`), where `act` leaves both pools'
  `balance` as it was (`sources/action.move:54-55`), and `apply_correct` (`Book_Proofs/apply_correct.lean`), where
  `state_book::apply` returns only with the nullifier spent and the leaf present (`sources/book.move:22-23`).
- Spend once (`specs/pool_specs`): `spent_frame.move` holds 23 obligations, one per public `&mut Pool` function, that
  no entry un-marks a nullifier. `Proofs/PoolSpend.lean` defines `Step`, with one constructor per such function
  (`:647`), and proves `spent_stays_spent` over any call sequence (`:819`). It proves `spends_once` for the six
  note-consuming entries (`:895`: the two nullifiers differ, neither was spent before, both are spent after) and
  `no_second_spend` (`:950`). `tools/check-step-complete.sh` fails `run.sh` when the public `&mut Pool` functions of
  `pool.move`, the `Step` constructors and the `_keeps_spent` specs are not the same names.
- Digests (`specs/digest_specs`): the 13 V4 loan tags and 40 V3 config tags form a strictly increasing chain below
  `r` (`Tags_Proofs/tag_chain_correct.lean`). Each of the 8 Poseidon builders of `move/v4/loan/sources/digests.move` hashes
  exactly its input vector (`specs/digest_specs/sources/builders.move`; the keccak `ext` at `digests.move:118` is not covered), and same-length builders differ. Equal inputs force equal arguments, and `venue` binds ids
  mod `r` for the four deployed ids. `public_inputs_bytes` is seven 32-byte little-endian words. Every statement is
  about the vector before hashing; no collision resistance is assumed.

**Checked on the build server (`/home/prover/leanint`, 2026-12-17).** `formal/run.sh` exited 0 after 18,664 s at
16:12:56Z on a shared server under load (`runA.out`). Clean-room audits: smoke 1, pool 44, loan 2, digest 20 proven,
each with 0 sorry, 0 suspicious, 0 missing and 0 statement_mismatch. Every footprint check exited 0
(`TRUST-LEDGER.md`, combined run). The four unpatched packages audit with no open proof. All 39 mutants (pool 31,
digest 5, loan 2, smoke 1) were rejected by Lean in a proof that closes on the true spec, none by timeout, and all 6
probes were refused.

Open items carried from the reviews (each LOW, none blocks the run):

- REV-LEANLOAN-r1: `act_correct` and `apply_correct` are toolchain probes, not security properties: `act_correct`
  holds without `verify`. Its non-vacuity is argued and shown by a live `act` transaction, not inside the model.
- REV-LEANPOOL-r1: the `*_proof_gate` theorems assume `stub == false` (live pools read false on chain). Their statements
  are compared by hand, not by the audit. Payee coin values and the leaf-count clauses are open.
- Step-complete gate (`formal/tools/check-step-complete.sh:3`, `:12`, `:21`): it parses `pool.move` only, not its sibling modules, and it is a source
  regex. A compiled-view gate (the pattern of an internal development branch's `check-book-step-complete.sh`) is queued to
  replace it.
- REV-LEANROOM-r1: the insert-loop frame covers struct fields, not other dynamic fields. The 41_008 code value rests on
  the generator's `native_decide` constant.
- REV-LEANDIG-r1: the pool, membership and outer builders and `DOM_MCTX`, `DOM_JS2` are not covered (all 55 tag values
  were checked distinct separately). `same_length_spec` is stated on the diagonal. The model mutants fail by heartbeat
  timeout, not by an explicit mismatch.
- Queued, not in this merge: an internal development branch retypes `Step` to carry the world. In this tree only the
  `lean-spend` proofs use `Step` and `Steps`.

## Loan arithmetic: items 16 and 18 of the scope ranking (2026-12-17)

Package `specs/loan_math_specs` with its proof library `specs/loan_math_specs/lean/Proofs/`. Where the spec language
cannot state a property (a private function, an abort set that depends on a dynamic field, a statement about every
input) the property is a theorem over the generated model in that library. Paths in the table are under
`specs/loan_math_specs/`.

| Id | Statement | Where | Form |
|---|---|---|---|
| L2.10, L2.11 | For `k` in {1, 4, 8} and every u64 `low`, `heartbeat_floor(low, k)` does not abort and equals `floor(rung(low) · (10000 − 500·k) / 10000)`; for any other `k` it aborts 47020. | `Proofs/FloorMath.lean` `heartbeat_floor_value` :213, `heartbeat_floor_no_abort` :411, `heartbeat_floor_abort` :423 | Lean over the model |
| L2.12 | `FLOOR_RUNGS` is strictly increasing with 40 entries from 100 to 950; under 100 a value is its own rung; from 100 up a value lies in exactly one band (one decade, one rung). A theorem for every natural number, so no sweep is needed. | `Proofs/FloorSpec.lean` `rungs_increasing` :67, `rungs_range` :71, `rung_small` :182, `rung_band` :196, `band_unique` :215, `decade_unique` :153 | Lean, no model |
| L2.13 | `rung` and the floor are monotone in `low`; the floor is at most `low · (10000 − 500·k) / 10000`. | `Proofs/FloorSpec.lean` `rung_mono` :290, `floorSpec_mono` :294, `floorSpec_le` :298 | Lean, no model |
| A1 | `floors(r)` is `[f(low, 1), f(low, 4), f(low, 8)]` with `low = min(spot, ema)`; it never aborts. | `sources/floor_math.move:17` `floors_spec`; `Proofs/FloorMath.lean` `floors_eq` :448, `floors_no_abort` :488 | spec and Lean |
| L2.8 | `hb_gap_s` is 120 on a market whose oracle type is `StandinOracle` and 3,000 otherwise, and never aborts; `gap_in_range` aborts 47021 from 2^32 up. | `sources/floor_math.move:28` `hb_gap_s_spec`; `Proofs/FloorMath.lean` `hb_gap_s_value` :523, `hb_gap_s_no_abort` :537, `gap_in_range_eq` :503 | spec and Lean |
| A2 | `grid_start_s` never aborts and returns `⌈s / 300⌉ · 300` for the clock second `s`: a multiple of 300 in `[s, s + 300)`. | `sources/time_grid.move:19` `grid_start_s_spec`; `Proofs/TimeGrid.lean` `grid_start_s_value` :106, `grid_start_s_bounds` :132 | spec and Lean |
| L2.26 | `assert_now` returns exactly when `now_s` is a multiple of 15, not ahead of the clock second and at most 120 s behind it; it aborts 47053 off the grid and 47054 outside the window. A returning `act` passed it. | `Proofs/TimeGrid.lean` `assert_now_returns_iff` :46, `assert_now_abort_code` :63, `act_checks_now` :187; `sources/time_grid.move:28` `act_now_spec` | Lean over the model; `act` also as a spec |
| A4 | `room_for` computes `next + 2·reserved + 2·pairs + keep ≤ 2^20` in u128 with no overflow for u64-sized inputs. With the active tree readable, `assert_new_business_room` returns exactly when the pairs and the 64-leaf reserve fit, else aborts 41007. `in_reserve` is the negation of that `room_for`. | `Proofs/Capacity.lean` `room_for_value` :140, `room_for_aborts_eq` :157, `assert_new_business_room_aborts_eq` :178, `assert_new_business_room_returns_iff` :205, `in_reserve_value` :230, `in_reserve_eq_not_room_for` :264, `in_reserve_iff_priced_refused` :275; `sources/capacity.move:14` `assert_new_business_room_spec`, `sources/capacity.move:21` `in_reserve_spec` | Lean over the model; the returning halves also as specs |
| A6 | With the active tree readable, `assert_open` returns exactly when the feed is down or the pool is in its reserve, else aborts 47081. | `Proofs/Capacity.lean` `assert_open_aborts_eq` :284, `assert_open_returns_iff` :304; `sources/capacity.move:29` `assert_open_spec` | Lean over the model; the returning half also as a spec |
| V1 | `acceptable` is true exactly for a non-zero claim that is the current commit, or the previous commit at or before `prev_valid_until_ms`; `accept` returns the claim exactly then; `update` returns exactly on a non-zero field commit with a grace of at most 3,600,000 ms, ends the grace `grace_ms` after the clock and raises the version by one. Under the invariant `Inv` a claim accepted on the grace branch finds a version of at least 2. | `sources/fee_cfg.move:15` `acceptable_spec`, `sources/fee_cfg.move:25` `accept_spec`, `sources/fee_cfg.move:33` `update_spec`; `Proofs/FeeCfg.lean` `acceptable_iff` :17, `accept_returns_iff` :36, `update_returns_iff` :59, `update_effect` :89, `update_keeps_inv` :117, `grace_branch_version` :128 | specs and Lean |
| A7 | Reference model of the circuit arithmetic. For each of `Interest`, `FeeFlat`, `ValueAt`, `CollFor`, `OverLine` and the seizure block: a satisfying assignment has exactly the reference outputs (no product or sum wraps in the field), and every in-range input has one. For the seizure block "in range" includes a seize target `floor(owed · (10000 + bonus_bps) / 10000)` under 2^64; a priced seizure with a larger target has no assignment. Interest is the ceiling and is monotone; the fee is at most a tenth of the base; the value is under 2^188; the seize quotient equals the single ratio of the Move reference; the three seizure outputs add up to the collateral. | `Proofs/LoanArith.lean` `interest_sound` :123, `interest_complete` :145, `interest_ceil` :173, `owed_mono` :191, `feeFlat_sound` :235, `feeFlat_complete` :270, `valueAt_sound` :361, `valueAt_complete` :371, `valueAt_lt` :428, `collFor_sound` :484, `collFor_complete` :513, `collFor_ratio` :563, `overLine_sound` :606, `seizure_priced_sound` :699, `seizure_fault_sound` :728, `seizure_priced_complete` :794, `seizure_fault_complete` :822, `seizure_priced_needs_target` :780, `seizeSplit_conserves` :760 | Lean, no model |

Limits. `fee_config::create` has no proof: that it writes version 1 and previous commit 0 is read from
`move/v3/config/sources/fee_config.move:38-44`, so "the version is at least 1 in every reachable config" rests on that
reading plus `update_keeps_inv`. `tools/check-feecfg-step-complete.sh` fails `run.sh` when `fee_config.move` gains a
function that can change or build a `FeeConfig` without a `_keeps_inv` theorem. The abort statements of A4 and A6
carry the hypothesis that the pool's active tree reads without abort (`move/v4/pool/sources/pool.move:1028-1030`). A7
models each `Num2Bits(n)` as `x < 2^n` and each comparator as the comparison of its ranged operands; it is not
connected to the compiled circuit by any tool.

The seizure corner. `CollFor` ranges its value input to 64 bits (`circuits/v3/lib/value.circom:195-196`) and the
seizure block feeds it the target (`circuits/v4/loan_action/loan_action.circom:711`). With a 64-bit debt and a bonus
of up to 10000 bps the target can exceed 2^64, so LIQUIDATE and DEFAULT have no proof for a debt whose target is 2^64
or more (`seizure_priced_needs_target`); FAULT is not affected (`seizure_fault_complete`).

C3. `vectors/loan-arith.json` is the output of `lean/loan/GenVectors.lean` on the A7 functions (`lean/loan/gen-vectors.sh`),
and `vectors/loan-arith.test.mjs` holds sdk-v4's witness arithmetic equal to it. `run.sh` runs both and prints the
seizure row counts. The test reads the SDK from `packages/sdk-v4/src/witness` when that directory is on disk; without
it (a sparse checkout) it reads the three files of `origin/main` with `git show`, so it then checks that revision and
not the checkout. Every seizure row must equal, and the check fails if the vectors hold no denominator-arm row. The
check first found that sdk-v4 `seizure` had only the numerator arm of `CollFor` and threw `RangeError` on a market with
`l_dec > c_dec + expo`, where the circuit (`circuits/v3/lib/value.circom:180-207`) has a witness; that was fixed in
PR #552 (`origin/main` `fb72879c8`, `packages/sdk-v4/src/witness/loan.ts:246-261`). The completeness theorems are about
the seizure block alone: a whole LIQUIDATE, DEFAULT or FAULT proof also needs `fee_bps + keeper_bps <= bonus_bps`
(`circuits/v4/loan_action/loan_action.circom:696-700`), `owed < 2^64` (`:673`), `bonus_bps <= 10000` (`:317-318`), and
for LIQUIDATE both over-line bits (`:676-677`), for DEFAULT the deadline passed (`:691`).

## Loan: `act` and the state book (L2.30, L2.31 with R4 and X2), 2026-12-17

Stated for calls that return (`ignore_abort`); "obligation" is a Move spec the audit counts, "Lean" a theorem over the
generated model in `specs/loan_specs/lean/Proofs/`, built by the same audit but not an obligation.

| Property | Where | Kind |
|---|---|---|
| `act` returns only if `loan_action_vk::verify` returned true on the bytes `checked_publics` builds from the call's own arguments, slot 0 and `keeper_key::point()` | `specs/loan_specs/sources/action.move:55-60,66`; `Proofs/LoanAct.lean:396` (`verified`), `:400` (`refused`) | obligation `act_correct` + Lean |
| after `act`: `st_null` spent, `st_leaf` stored with `{delivery, h1, outer, ext, faulted: false}`; both nullifiers of each pool spent; both balances unchanged | `action.move:67-75`; `Proofs/LoanAct.lean:409`, `:433` | obligation `act_correct` + Lean |
| the pools `act` returns are the results of `room_apply` under `LoanW4`, each call returned | `Proofs/LoanAct.lean:433` (`pools_effect`) | Lean |
| `apply` returns only if the book was not retired, the root known, the nullifier unspent, the leaf new | `specs/loan_specs/sources/book.move:27-30`; `Proofs/BookSpend.lean:244` | obligation `apply_correct` + Lean |
| `apply` stores the record exactly as passed, not faulted | `book.move:31-35`; `Proofs/BookSpend.lean:475` | obligation `apply_correct` + Lean |
| each of `set_retired`, `roll`, `apply`, `mark_faulted` keeps a spent nullifier spent | `specs/loan_specs/sources/book_frame.move` | 4 obligations `*_keeps_spent_correct` |
| over any sequence of those four and of changes outside the book, a spent nullifier stays spent and a stored leaf stays stored; no later `apply` or `act` that returns presents the same nullifier or leaf | `Proofs/BookSpend.lean:409` (`Step`), `:468`, `:506`; `Proofs/LoanAct.lean:457`, `:475` | Lean |

`Step.outside` (`Proofs/BookSpend.lean:409-422`) is any world change that leaves the `NullKey`- and `LeafKey`-keyed
dynamic fields as they were (`SameBook`, `:128`). That other modules can make no other change is Move's rule that only
`state_book.move` packs those keys and reads the book's `UID`; it is not proven. `tools/check-book-step-complete.sh` is a
drift check on the compiled package, not a defence against proof files edited to deceive it: it holds the four
constructors and the four frame specs to the non-private `state_book` functions that take a `StateBook` other than as
`&StateBook`, and refuses the signature and bytecode shapes listed in `tools/README.md`. The room calls inside `act` are
proven to be such changes (`Proofs/LoanAct.lean:160`). Each sequence theorem is about one book: a nullifier spent in one `StateBook` says nothing of
another. That the package has a single book rests on `init` being the only place that packs one
(`move/v4/loan/sources/state_book.move:59`); it is not proven, and the same script refuses bytecode that packs a
`StateBook` anywhere but in `init`, branches in `init`, unpacks a book, or gives it an ability other than `key`.

Not covered here (a section below has the other entries): `outer::prove_fault`; the tree index `apply` returns
and the event `act` emits; pool fields other than `balance` and the nullifier table (stated for `room_apply` in the pool
package, which this package cannot import). What a true `verify` implies about the loan is H-LOAN (`TRUST-LEDGER.md`);
no proof here uses the Groth16 axiom. "A leaf is stored only after a verified proof" (proven over call sequences since 2026-12-20,
`state_leaf_requires_groth16_proof`, section "Wave 2 P0-P1") and "a leaf is faulted only through
`prove_fault`" rest on today's callers, `apply` at `move/v4/loan/sources/action.move:456` inside `apply_by!` and
`mark_faulted` at `move/v4/loan/sources/outer.move:76`; since 2026-12-18 the book gate refuses any other caller (section
below). `prove_fault` is proven in `fault_specs` (b4d4ba45b, on main through PR #568, 63fe71d56): a call that returns had, at the world it was called with, a record for the leaf that was not marked, an opened text that does not match the stored `h1`, and a book that is not retired (`prove_fault_checked`, `formal/specs/fault_specs/lean/Proofs/FaultProve.lean:168`); the marked leaf is a member under the new fault root, given a 30-slot ring (`prove_fault_member`, `FaultProve.lean:191`).

Measured on the build server, fork binary sha256 `c4fcc614…`, 2026-12-17: cached audit `6 proven, 0 sorry, 3 trusted`;
`#print axioms` of the six obligations and of `verified`, `refused`, `book_effect`, `pools_effect`, `steps`,
`no_second_act`, `apply_noabort`, `apply_once`, `step_kept`, `spent_stays_spent`, `no_second_apply`: `propext`,
`Classical.choice`, `Quot.sound` each. The 17 patches in `mutants/loan/` were each rejected at a proof line in a warm
audit. Nine edits of a copy of `move/v4/loan/sources` (verify negated to `assert!(!$verify(publics, proof), E_BAD_PROOF)`,
slot 1, wrong nullifiers to the second room call, `apply` without each of its four checks, record fields swapped, `roll`
removing a nullifier) each failed the audit in `Proofs/`: eight on an unsolved goal (the negated verify at
`Proofs/LoanAct.lean:347`), slot 1 on a rewrite that no longer applies.
With `apply`'s `E_SPENT` assert alone removed the nullifier `df::add` still aborts on a duplicate, so that edit also
made the write conditional.
`formal/run.sh` with `loan_specs` in its clean-room list exited 0 (2026-12-17T14:08:58Z, 10,227 s): clean-room
`1 proven` (smoke), `5 proven, 4 trusted` (pool), `6 proven, 3 trusted` (loan), `0 sorry` each; footprint rc 0 for the
three; 21 mutants rejected at a proof line (17 loan, 3 pool, 1 smoke); 6 probes refused. The footprint check of commit
`e211169e1` on the loan output: `6 proofs, 8 proof modules`, rc 0.
Rerun on the final staged files with the compiled-view book gate (`SUI_BIN` set, `MemoryMax=12G`, `CPUQuota=300%`),
2026-12-17T15:43:41Z to 17:42:49Z: `run.sh exit=0 secs=7148`; the same clean-room counts, footprint rc 0 for the three,
21 mutants rejected at a proof line, 6 probes refused.

## Membership package (an internal development branch, 2026-12-17)

Scope item 15 (M1–M6, M8, M9 of the scope additions). Spec package `specs/membership_specs`; Lean-only theorems in
`specs/membership_specs/lean/Proofs/`; gate `tools/check-step-complete-membership.sh`. `membership.move` is unchanged.
The package renders in Lean with the fork (first render 2026-12-17, rc 0).

`PassKey` and `Membership` have private fields (`move/v4/membership/sources/membership.move:68-75`, `:80-88`) and the
package has no spec accessor, so the spec language can state only what a function's arguments show. Everything about
a field is a Lean theorem over the rendered functions, written `L` below; `S` is a prover spec with a Lean proof of its
obligation. The gate script ties the Lean theorems to the package. It reads the compiled package (a non-test build of
a copy; `sui move summary --bytecode` for resolved signatures and abilities, `sui move disassemble` for the bytecode),
not the source text. It fails when an open function that can change a `PassKey` has no `Step` constructor or no
`PassAdminCap` parameter, when a `PassKey` field is written anywhere else, when `Membership`, `PassKey` or
`PassAdminCap` is packed or unpacked anywhere new, when a `Membership` is returned or taken outside the two mint and
six consume functions or taken other than by value, when any struct or enum of the package has a field whose type
mentions `Membership`, when a field of `Membership` is borrowed mutably anywhere or borrowed at all outside those eight
functions, when `assert_proved` is called from anywhere but the two mint functions, when an ability changes, or when
the constant `assert_proved` loads differs from the `VK` bytes in Lean. A module of the package other than
`membership` may still take a `Membership` by value and pass it on to a consume function.

| Item | Status | What is proved | Where |
|---|---|---|---|
| M1 `from_proof` | PROVEN (stops at "the verifier returned true") | a call that returns had `tag < R`, `nonce < R`, domain 1, 2 or 3, `n0` present exactly in domain 2 and below `R`, key role 1 in domain 3; the verifier returned true for the near or the far horizon, on lanes holding the key's own epoch and issuer point, for the context of that domain, room and binding; the pass holds the caller's fields, the key's role and no seal context | L `MembershipMint.lean:163` (`assert_proved_verified`), `:244` (`from_proof_checks`), `:324` (`from_proof_val`); S `sources/mint.move:16` |
| M2 `from_proof_seal` | PROVEN (same stop) | as M1 for the seal lane (circuit domain 1, the seal's room and `bind`); `bind` is 32 bytes long; the pass has domain 4, no `n0`, the seal context | L `MembershipMint.lean:357`, `:403`; S `sources/mint.move:36` |
| M3 value invariant and constructor closure | PROVEN (invariant); closure checked on the compiled package | every pass either function returns satisfies `Minted`: `n0` present iff domain 2, seal context present iff domain 4, domain 3 implies role 1, `tag < R`, `nonce < R`. In the compiled package only the two functions pack or return a `Membership` (gate) | L `MembershipMint.lean:219`, `:343`, `:417`; gate `tools/check-step-complete-membership.sh` |
| M4 consume partition | PROVEN | each of the six variants returns exactly on its class and then returns the pass's tag and room; `consume`'s class is inside `consume_for_deposit`'s (the one overlap, a stated fact); a pass from `from_proof_seal` is in no class but the seal one, a pass from `from_proof` is never in the seal class | L `MembershipPass.lean:48-123`, `:125`; `MembershipFlow.lean:58`, `:69`; S `sources/consume.move` (12 specs) |
| M5 `rotate` | PROVEN (its two sub-procedures in the next two rows, 3c22b2f6d) | returns iff the point is below `R`, is not (0, 1), passes `on_curve`, the version is below the u64 maximum, the curve test runs to its end, and `claim_issuer_key` returns; then the key holds the new point, version + 1, and no other field changed. `claim_issuer_key` returns iff no field is filed for the canonical key or the field read as `u8` equals the role | L `MembershipKey.lean:42`, `:86`, `:106`, `:123`, `:149`; S `sources/key.move:15` |
| M5 arithmetic meaning of `on_curve` (`mulmod`, `addmod` equal arithmetic mod `R`) | PROVEN (3c22b2f6d, on main through PR #568) | `on_curve x y` is true exactly when `168700·x² + y² ≡ 1 + 168696·x²·y² (mod R)`, for every pair of `u256` values; the point a returning `rotate` stores is on the curve | L `MembershipCurve.lean:182` (`on_curve_iff`), `:206` (`rotate_on_curve`) |
| M5 issuer map is write-once (what the dynamic field holds after a claim) | PROVEN (3c22b2f6d, on main through PR #568), one stated assumption | over any sequence of calls on one cap, an issuer key that had a role under the cap keeps that role and the cap keeps its id; outside changes between calls are assumed to leave the cap's issuer map alone (`IssuerFrame`, resting on Move privacy of the cap's `id`, not on a Lean proof) | L `MembershipIssuer.lean:141` (`issuer_write_once`), `:117` (`IssuerFrame`), `:19` (`claim_effect`) |
| M5 `input_lanes` is injective | PROVEN (3c22b2f6d, on main through PR #568) | equal lanes come from equal arguments, for every value of every `u256`/`u64` argument; the lanes are 224 bytes | L `MembershipLanes.lean:80` (`input_lanes_injective`), `:74` (`input_lanes_length`) |
| M6 epoch | PROVEN | `bump_epoch` returns iff the epoch is below the u64 maximum, raises it by one and writes nothing else; `new_pass_key` shares a key at epoch 0, version 0; along every sequence of `Step`s the epoch and the version never fall and the id and role never change; a bump anywhere leaves the epoch strictly higher, a rotation the version | L `MembershipKey.lean:14-36`, `:241`, `:261-325` |
| M8 admin authority | PROVEN as a frame over `Step` plus checks of the compiled package | the three `Step` constructors (`rotate`, `bump_epoch`, `migrate`) carry a `PassAdminCap`; the gate requires the parameter on every open function that can change a `PassKey` and on `new_pass_key`, `PassAdminCap` packed in `init` only and never unpacked, abilities `key` and `store` (since #576, `membership.move:68`: `store` lets the cap be wrapped or sent with `public_transfer`; neither reaches its `UID` or the issuer fields under it, so `CapStep` and `IssuerFrame` stand; who holds the cap is a custody question, PRE-LAUNCH-CHECKLIST §3) | L `MembershipKey.lean:302`; gate; S `sources/key.move:35` |
| M9 horizons | PROVEN | `horizons` returns iff `(now / 3_600_000 + 2) * 3_600_000 < 2^64`; then near is later than the clock by at most one hour, a whole number of hours, and far is near plus one hour; both verifications ran to their end whichever passed | L `MembershipHorizon.lean:68`, `:103`; `MembershipMint.lean:158`, `:163`; S `sources/horizon.move:10` |

Stated facts, not theorems. (1) "A pass is consumed at most once" is Move's type rule: `Membership` declares no ability
(`membership.move:80`), so a pass cannot be copied, dropped or stored, and every consume variant takes it by value. The
gate fails if an ability is added; Lean proves nothing about it. (2) `consume` and `consume_for_deposit` accept the
same member pass (domain not 4, no `n0`, nonce 0): `consume_class_in_deposit_class`, `MembershipPass.lean:125`.
(3) A new `PassKey` starts at point (0, 0), version 0 (`freshKey`, `MembershipKey.lean:222`) and `assert_proved` has no
`version > 0` test, so an unrotated key puts (0, 0) in lanes 5 and 6; that no proof verifies for that issuer is a
property of the circuit, outside this package. The `PassKey` that `init` creates (`membership.move:92-99`) is not
rendered and nothing is proved about it in Lean: `freshKey` covers `new_pass_key` only; the gate checks that `init`
is one of the two functions that pack a `PassKey`. (4) The seal lane reuses circuit domain 1 (`membership.move:317`).
(5) What a true verification means is the Groth16 axiom plus a circuit hypothesis; no theorem here uses either.

Measured 2026-12-17 on the build server, fork binary sha256 `c4fcc614…`, stream directory `/home/prover/lmem`:
clean-room audit of `membership_specs` `18 proven, 4 trusted, 0 sorry, 0 suspicious`; footprint check `18 proofs, 24 proof
modules, every axiom counted by the ledger`. The 18 obligations and the 70 Lean-only theorems rest on `propext`,
`Classical.choice`, `Quot.sound` and generated numeral constants only: `large_uint_u256_<R>_val` and
`large_uint_u64_3600000_val` of `essey_v4_membership.Membership`, and the spec modules' own copies,
`large_uint_u256_<R>_val` of `essey_v4_membership_specs.Mint` and `essey_v4_membership_specs.Key` and
`large_uint_u64_3600000_val` of `essey_v4_membership_specs.Horizon`; none names the Groth16 axiom (`#print axioms`, logs
`axioms-obligations.log`, `axioms-theorems.log` in the stream directory). The four trusted obligations are the prover's
own summaries of `prepare_verifying_key_internal`, `verify_groth16_proof_internal`, `poseidon_bn254_internal` and
`fresh_object_address`.

Mutants. `mutants/membership/` holds 19: nine false `ensures` in the spec sources and ten false statements of Lean-only
theorems (names `lean-*`). `run.sh` now also counts a Lean error at a line of `lean/Proofs/*.lean`, because a false
Lean-only statement fails there and not in an obligation's proof file. Model mutants run by hand (a changed copy of
`membership.move`, the true specs and proofs): `bump_epoch` adds 2; `rotate` leaves the version; `rotate` writes the
epoch; `assert_proved` drops its final check; `assert_proved` passes epoch 0 to the verifier; `consume` drops the nonce
check; `from_proof` drops the keeper role check. Each made the audit fail with a Lean error in the theorem about that
function. The gate's own tests (`tools/check-step-complete-membership-tests.sh`, 40 cases from
`tools/fixtures/membership-step/mutate.py`, each a real build of an edited copy) cover the package-level claims: a new
function that can change a key under twelve spellings of its type or attribute, a missing cap parameter, a third pass
constructor, a seventh consume, a pass written after the mint or parked in a struct, a verification with no pass,
an added ability, a changed `VK` byte, a package that does not build.

Limits. A changed statement can also fail because the proof script no longer fits, so a rejection shows the proof does
not prove the mutant, not that the mutant is false. `rotate_then_bump_epoch` (`sources/key.move:26`) exists so that the
prover renders `bump_epoch`; its clauses are about the rotation. The model's `MoveOption` is a list with no length
bound, so "`n0` present" is "the list is not empty". The Lean theorems are about the prover's rendering of the
functions, including its models of `dynamic_field`, `groth16`, `clock` and `address`.

`formal/run.sh` with this branch's files, the compiled-view gate included (`SUI_BIN` set), exited 0 on the build
server (one instance, 2026-12-17T17:12:28Z to 18:48:40Z, `run.sh rc=0`):
`mutants: 23 rejected by Lean, 2 not tested (true spec open)` (the two loan mutants, as before), all six probes
refused, `true spec membership_specs: audit rc 0, open proofs: none`.
## Integration checkpoint 2 (LEANINT2, 2026-12-17)

an internal development branch merges an internal development branch d326ee6c5, an internal development branch 84b09cf06,
an internal development branch fc002dc09, an internal development branch 5fceea677 and an internal development branch 0f42ff5b0 into
an internal development branch cf4c00fab. Resolved by hand:

- `run.sh`: the clean-room loop runs `smoke pool_specs loan_specs digest_specs seal_specs loan_math_specs`
  (`run.sh:61` in that tree), each after deleting its `output/` (cleanup); the feecfg gate and the loan-arith vector check of
  loanmath are kept, and `proof_error_files` counts a Lean error in a package's `lean/Proofs/` library as well as in
  an obligation shard (loanmath's widening, on lean-3's sorted-file oracle).
- `Proofs/PoolConserve.lean`: tree gives `joinsplit_noabort`, `joinsplit2_noabort`, `deposit_noabort` and
  `faucet_grant_noabort` one trailing conjunct each, so the four `obtain` patterns at `:292`, `:313`, `:421` and `:455`
  take one more `_`. No statement changed.
- This report: the conservation and tree sections are both kept, and the status table is last.

**Checked on the build server (`/home/prover/leanint2`).** `run.sh` exited 0 after 29007 s at 2026-12-18T01:08:53Z
(`TRUST-LEDGER.md`, second combined run): clean-room smoke 1, pool 48, loan 2, digest 20, seal 29, loan_math 16
proven, 0 sorry; every footprint check rc 0; 82 of 82 mutants rejected by Lean, none by timeout; 6 of 6 probes
refused.

Open items carried from the reviews of these branches (each LOW): REV-LCLEAN-r1 LOW-3, the "Latest measured run" label
in `TRUST-LEDGER.md` still names the 12-16 run. REV-LCONS-r1: the flow gate is blank-line sensitive (fails closed);
the six counters are labels and only the net per bucket is proven; the fresh-pool base case is read, not proved.
REV-LSEAL-r1: the keeper read is gated per leaf, not per loan (INFERRED, not tested); D4 injectivity is on preimages;
"every action entry passes slot 0" is by reading. REV-LEANTREE-r1: the fold conjunct is not carried to the entries,
the report omits the length bound, and the fold is relative to the model's `insert_pair`. REV-LMATH-r1/r2: the
Capacity hypothesis is discharged by reading; L2.26 is at the entry for `act` only; A7 is read from circom text, not
the R1CS.

## Loan: `act_pair`, `act_unpriced`, `act_unpriced_standin` (L2.26, L2.30, L2.31 with R4 and X2), 2026-12-18

The live V4 run sends every loan action through `act_pair`. Same reading as the section above: obligations are the
specs in `specs/loan_specs/sources/action_pair.move` and `action_unpriced.move`; Lean is
`specs/loan_specs/lean/Proofs/LoanEntries.lean`.

| Property | Where | Kind |
|---|---|---|
| `act_pair` returns only if `verify` returned true on the bytes `publics_of` builds (`move/v4/loan/sources/action.move:408-411`) from both markets' `priced_dir` digests (`:406-407`), the call's own arguments with pool A in slot 2 and pool B in slot 3, slot 0, `keeper_key::point()` and the call's `fault_root`; and `fault_root` was a known fault root | `action_pair.move:57-66,72-73`; `Proofs/LoanEntries.lean:430` (`PairCall.ran`), `:502` (`verified`), `:506` (`refused`) | obligation `act_pair_correct` + Lean |
| `act_unpriced` / `act_unpriced_standin` return only if `verify` returned true on the bytes `publics_of` builds (`action.move:497-500`) from `NO_DIR`, `dir_of` over the zero price digest (`:496`), the call's own arguments with pool L in slot 2 and pool C in slot 3, slot 0, `keeper_key::point()` and `no_fault_root()` | `action_unpriced.move:58-64,72` and `:117-123,131`; `Proofs/LoanEntries.lean:626`, `:684`, `:687` (Pyth), `:739`, `:797`, `:800` (stand-in) | obligations `act_unpriced_correct`, `act_unpriced_standin_correct` + Lean |
| after each: `st_null` spent, `st_leaf` stored with `{delivery, h1, outer, ext, faulted: false}`; both nullifiers of each pool spent; both balances unchanged; the pools returned are `room_apply`'s results under `LoanW4` | `action_pair.move:74-82`, `action_unpriced.move:73-81,132-140`; `Proofs/LoanEntries.lean:217` (`Writes.Ran`), `:231` (`book_effect`), `:254` (`pools_effect`) | obligations + Lean |
| L2.26 at each: `now_s % 15 = 0`, `now_s` not after the clock's second, at most 120 s before it | `action_pair.move:83-84`, `action_unpriced.move:82-83,141-142`; `Proofs/LoanEntries.lean:48` (`assert_now_returns_iff`, copied from `loan_math_specs` `TimeGrid.lean` at 0f42ff5b0), `:513`, `:694`, `:807` | obligations + Lean |
| the unpriced door at each: `act_unpriced` returns only if `pyth_down(m, price, clock)` or `in_reserve(pool_c, 2)` held on the state it was called with (`action.move:53,221`; `unpriced.move:30-32`), and `act_unpriced_standin` likewise with `standin_down` (`action.move:259`) | `action_unpriced.move:66-67,84` and `:125-126,143`; `Proofs/LoanEntries.lean:157` (`assert_open_open`, the forward half of `assert_open_returns_iff` in `price_specs` `Proofs/DoorFacts.lean:306-319` at 4847d760d), `:702` (`pyth_open`), `:823` (`standin_open`) | obligations `act_unpriced_correct`, `act_unpriced_standin_correct` + Lean |
| spend once across all four entries: after any returning `act`, `act_pair`, `act_unpriced` or `act_unpriced_standin`, no later returning call of any of them presents the same `st_null` or `st_leaf`, whatever book steps run between | `Proofs/LoanEntries.lean:288` (`Spend`), `:301` (`no_second`), `:311` (`Writes.spend`), `:326` (`actSpend`) | Lean |
| the book's two writes are reached only through these entries and `prove_fault`: `state_book::apply` is called by exactly `act`, `act_pair`, `act_unpriced`, `act_unpriced_standin`; `mark_faulted` by exactly `outer::fault_inner`, which only `outer::prove_fault` calls; `apply` and `mark_faulted` stay `public(package)` | `tools/check-book-step-complete.sh` (compiled view); fixtures `new-apply-caller`, `private-apply-caller`, `new-mark-faulted-caller`, `private-mark-faulted-caller`, `new-fault-inner-caller`, `apply-made-public` in `tools/fixtures/book-step/mutate.py` | gate |

The door of the unpriced lane (`unpriced::assert_open` over `pyth_down` / `standin_down`, `action.move:221`, `:259`) is
proven to leave the world unchanged (`Proofs/LoanEntries.lean:135`) and to have been open on every returning call (the
table's door row). What the two feed tests mean is proven in `price_specs` at 4847d760d and not restated here:
`standin_down` is true exactly when the stand-in reader aborts (`Proofs/DoorFacts.lean:115-117`), and `pyth_down`
likewise on a forward Pyth market (`Proofs/PythFacts.lean:433-435`). What a true `verify` implies is still H-LOAN (`TRUST-LEDGER.md`), and no proof here uses the Groth16 axiom. The direction digests
are stated as the calls of `priced_dir` and `dir_of` the entries make; their contents (market checks, price windows) are
not stated. Not covered: `outer::prove_fault`, the events these entries emit, and the tree index.

## Final integration checkpoint (LEANINT4, 2026-12-18)

The branch for the PR to main: the second integration with an internal development branch, an internal development branch,
an internal development branch, an internal development branch (in place of an internal development branch), an internal development branch,
an internal development branch, then an internal development branch, an internal development branch, an internal development branch (which
contains an internal development branch), an internal development branch, an internal development branch,
an internal development branch, an internal development branch, and `origin/main` 034f7a841. Resolved by hand:

- `run.sh`: one clean-room loop over the nine packages (`run.sh:78`), every gate of every branch in order (pool step,
  flow, market, membership with its cap step, inserts, feecfg, book; `run.sh:9-46`), `pkg_dir_of` with the `price` and
  `membership` cases, pool-gate's usage line naming `SUI_BIN`, and one `proof_error_files` (admin-2's and membership's
  versions match the pattern already in place).
- Conservation on admin's world-threaded `Step` and `Steps`: the reviewer's port of REV-LCONS-r1 (`Moved` and `Trace`
  carry the worlds), the four destructuring fixes of the second integration, and the case for `Steps.outside`:
  `Trace.outside` and its cases in `trace_steps`, `steps_trace`, `conservation` and `steps_balanced`
  (`Proofs/PoolConserve.lean`, `Proofs/PoolReserve.lean`). No theorem statement changed.
- `origin/main` moves the testnet keeper point to the 2-of-3 DKG point K (`move/v4/loan/sources/keeper_key.move`, equal
  to `keys.keeperPoint` in `deployments/essey-v4.testnet.json`). The keeper-point spec and its proofs
  (`specs/seal_specs/sources/keeper.move`, `lean/Proofs/KeeperPoint.lean`, `lean/Proofs/Policy.lean`,
  `Keeper_Proofs/point_correct.lean`) state the new X and Y, and `mutants/seal_specs/point-x-plus-one.patch` adds one to
  the new X. The same theorems (field, curve, not the identity, `l·K = 0`, `8·K ≠ 0`) close by `decide` on the new point.
- `tools/README.md` describes the compiled pool gate in place of the source-regex one; `TRUST-LEDGER.md` keeps main's
  Step 5 section and appends the branches' assumptions section after it.

**Checked on the build server (`/home/prover/leanint4`).** On 2026-12-18 (`/home/prover/leanint4`, scopes `MemoryMax=12G CPUQuota=300%`): every gate matched; clean-room audits, each `0 sorry` with footprint rc 0: smoke 1, pool 69, loan 9, digest 42, seal 29, loan_math 16, fault 11, price 24, membership 18 proven (`runF.out`); every unpatched package audits with no open proof; the loan-arith vectors matched (1264 rows) and sdk-v4 reproduced them; the empty-query check was refused. All 219 mutants were rejected by Lean in a proof that closes on the true spec, none by timeout: the first 20 by `run.sh` itself, the rest by five parallel shards that run the mutant check of `run.sh` (its functions read from the file at run time) on the same copy (`shardF-*.out`, `/home/prover/leanint4/shard.sh`). The six probes were refused by the same method (`probesF.out`). `run.sh` itself was still going through the mutants one at a time when this was written; it is not claimed to have exited.

Open items carried from the reviews of these branches (each LOW or NOT PINNED, none blocks the run):
REV-LDIG2: some Poseidon mismatches are rejected by heartbeat limits, not false goals; keccak and blake2b prefixes are
not covered; 13 earlier base proofs have no rejecting spec mutant. Loan: "a leaf is stored only after a verified proof"
holds for today's callers, not by the proofs or the gate (closed 2026-12-20 by `state_leaf_requires_groth16_proof`
over `LoanBookStep`, which the book gate ties to `apply`'s callers; section "Wave 2 P0-P1"). Membership: the `init`-created `PassKey` (the prover does not render `init`, 3c22b2f6d); the meaning of
`on_curve`, write-once of the issuer map and `input_lanes` injectivity are proven (3c22b2f6d; section "Membership package", M5 rows). Fault/BLS: "leaf unmarked at entry" for
`prove_fault` is proven (`prove_fault_checked`, `fault_specs/lean/Proofs/FaultProve.lean:168`), the 30-slot ring for marks after the first is a hypothesis of `prove_fault_member` (b4d4ba45b; discharged 2026-12-20 on every reachable book, `prove_fault_member_reachable`, `prove_fault_member_of_reach`, section "Wave 2 P0-P1"); `pinned_public_keys_aborts` is a model fact only; the 3 v1 Seal keys as valid G2 points. Price: the
inverse Pyth lane's inversion, exponent bound and confidence are proven (`p_invert_floor`, `p_conf_ceil`, `u_conf_ceil`, `price_specs/lean/Proofs/InverseFacts.lean:216,473,575`; 3152e8acf); a quote for which `read_inverse` returns is not exhibited (3152e8acf; closed 2026-12-20 by `read_inverse_nonvacuous`, `InverseFacts.lean:1236`); `pyth_oracle.move:134-135` still returns the stored quote uninverted when the EMA exponent is ≥ 0 or < -18 (`read_inverse_concrete`, `InverseFacts.lean:1002`), fixed on an internal development branch 99e8d60ee, held for the mainnet bundle (closed in the bundle by 99e8d60ee and 452e2f224; section "Combined bundle rerun"). Admin: kind-12
re-pin non-abort, `stub == false` at creation, the `issue_vk` / `replace_vk` frames; `Frame` is a hypothesis
(`TRUST-LEDGER.md`, assumptions). Integration: two mutants shared the file name
`assert_new_business_room-reserve-65.patch` (`mutants/pool/`, `mutants/loan_math_specs/`), so `run.sh` wrote both audit
logs to one path; it runs them one after the other, so each verdict is read before the second overwrites the log
(closed 2026-12-20: the loan_math copy is `mutants/loan_math_specs/loan_math-assert_new_business_room-reserve-65.patch`,
and `tools/patchrun.sh`, which `run.sh --parallel N` runs, names logs `<pkg_dir>-<patch name>`; measured on the build server 2026-12-20, `tools/patchrun.sh` with 16 jobs on smoke, circuit_glue_specs, loan_math_specs,
the pool reserve-65 mutant and the two smoke probes: 36 mutants rejected, 2 probes refused, each verdict identical to
the combined run on 73a57ed2a except one: the loan_math reserve-65 verdict there named
`Room_Proofs/assert_new_business_room_correct.lean`, a pool file, because it was read from the pool mutant's log; under
its own log it is rejected in `essey_v4_loan_math_specs/Capacity_Proofs/assert_new_business_room_correct.lean`
(`recorded evidence/parallel/`)).

## Keeper read: the spent IMT (an internal development branch, 2026-12-20)

Against `move/v4/loan` at 9d7a46ff9 (an internal development branch: #576 + #582): `spent_imt.move` and the IMT
lines of `state_book.move` (`:117-145`). Obligations are the specs in `specs/loan_specs/sources/imt.move`,
`book.move:27,38-40` and `book_frame.move` `imt_hint_keeps_spent`; Lean is `specs/loan_specs/lean/Proofs/ImtFrame.lean`
(the model of one `insert`), `Proofs/Imt.lean` (states and call sequences) and the `apply` lemmas in `Proofs/BookSpend.lean`.

| Property | Where | Kind |
|---|---|---|
| a returning `insert` found the hint's leaf with `x` strictly inside its gap (`low.value < x < low.next_value`, or `next_value` 0) and relinked it: `low` now `(value, size, x)`, the new leaf `(x, old next_index, old next_value)` at index `size`, size + 1 | `sources/imt.move:15-26`; `Proofs/Imt.lean:283` (`insert_hint_valid`); `Proofs/ImtFrame.lean:121` (`cont_noabort`), `:340` (`insert_eq`) | obligation `insert_correct` + Lean |
| a stale or wrong hint is refused: on a book with an IMT and room, a missing leaf or a gap that misses `x` makes `insert` abort with 47_016 (`E_LOW`), and the model's world is the one it was called with | `Proofs/Imt.lean:228` (`insert_wrong_hint`) | Lean |
| the list stays a sorted linked list: leaves are exactly `0 .. size-1`; each ends the list or links to the leaf holding its `next_value`, which is larger than its value; it holds after `start` on a fresh book and after every returning `insert` | `Proofs/Imt.lean:55` (`Listed`), `:86`, `:160`, `:214` (`sorted_insert`) | Lean |
| the ring keeps exactly the last 8 roots: `pushed` writes the new root one slot on (`spent_imt.move:43-45`), `RingOf` holds after `start` and each `insert`, and a nonzero root is in the ring exactly when it is one of the 8 newest of the history | `Proofs/Imt.lean:292` (`RingOf`), `:296`, `:308` (`ring_push`), `:373` (`ring_known`) | Lean |
| `is_known_root` accepts exactly those: over any `Run` from a book with no IMT field, `empty_root` alone before the first insert, then exactly the nonzero roots among the 8 newest (`start`'s root, then each root `insert` returned) | `Proofs/Imt.lean:454` (`Run`), `:471`, `:482` (`known_exactly`); `sources/imt.move:23-24` | Lean + obligation `insert_correct` |
| `apply` needs the hint: with the book at its version, live, root known, nullifier unspent, leaf new and no hint, it aborts with 47_017 (`E_NO_IMT_HINT`); a returning `apply` found the hint and leaves none | `Proofs/Imt.lean:573` (`apply_no_hint`), `:592` (`apply_inserts_once`) | Lean |
| `apply` inserts its nullifier once: one `insert` of the nullifier at the hint, the IMT one leaf larger with the nullifier at the old size; a later returning `apply` never presents it again | `sources/book.move:27,38-40`; `Proofs/BookSpend.lean:321` (`apply_effect`), `:403` (`apply_imt`); `Proofs/Imt.lean:551` (`apply_run`); `no_second_apply` | obligation `apply_correct` + Lean |
| frame: `insert` changes no field outside the IMT's three key types and hands back its `UID`; `imt_hint` writes the hint field only and keeps size and root; `roll`, `mark_faulted`, `imt_hint` leave the IMT fields as they were; the hint and the IMT leave nullifiers and records as they were | `Proofs/ImtFrame.lean:604` (`insert_frame`); `sources/imt.move:28-33`; `Proofs/Imt.lean:514-549`; `Proofs/BookSpend.lean:216`, `:562`; `book_frame.move` `imt_hint_keeps_spent` | obligations `imt_hint_correct`, `imt_hint_keeps_spent_correct` + Lean |

`Step` in `Proofs/BookSpend.lean:541` gains `migrate` (`:544`) and `imt_hint` (`:556`), so the book gate names six functions.
`tools/check-book-step-complete.sh` also refuses an IMT write outside `apply` (`tools/README.md`, four new fixtures).
`Run.same` for code outside the book is the assumption in `TRUST-LEDGER.md` (row "Spent IMT `Run.same`"); no new axiom.
`#print axioms` of the 29 IMT theorems on 9d7a46ff9: `propext`, `Classical.choice`, `Quot.sound` at most
(`recorded evidence/axioms-imt-9d7a46ff9.out`). Results of the combined run: next section.

Prover change: fork patch 0010 (`tools/README.md`). Without it the loan render stops at `spent_imt::insert`
(`stage 5 (SSA) skipping fn 774: UnboundReference`): two `borrow_mut`s of one `UID` were written back under the last key.

Not covered: the empty tree's root `start` writes equals `empty_root` (true only when the book's `UID` has no
`NodeKey` field before the first insert; Move test `the_empty_tree_is_the_zero_leaf_alone`); the root values themselves
(Poseidon, the bundle's model) and their agreement with the circuit's IMT; that no value is in the list twice; the
`KEEPER_READ` circuit's use of a known root, and `seal_policy`'s `is_known_imt_root` check (on the integrated branch:
`seal_specs`); `E_FULL` (47_018).

## Combined bundle rerun on an internal development branch 9d7a46ff9 (2026-12-20)

The tree is #576 (inverse-Pyth fix, `PassAdminCap` with `store`, strict version gates and `migrate`) plus #582 (spent IMT,
eight publics, keeper-read `imt_root`). `formal/` had no change between 8b38c4c5a and 9d7a46ff9
(`git diff --stat 8b38c4c5a 9d7a46ff9 -- formal` is empty). What each package needed:

- loan: spec calls pass `imt_root` 0 (`sources/action.move:58`, `action_pair.move:62`, `action_unpriced.move:62,121`);
  `apply`'s proofs read its version gate first (`Proofs/BookSpend.lean` `apply_noabort`, `apply_effect`); `Step` gains
  `migrate` with spec `book_frame.move` `migrate_keeps_spent`; `apply_no_hint` takes the version premise.
- seal: both keeper-read specs take `imt_root` and ensure `book.is_known_imt_root(imt_root)`
  (`sources/keeper_read.move`); `Proofs/Policy.lean` `ReadHead` adds the version gate and the IMT-root check
  (`seal_policy.move:252-254`), `RequestApproves` the version gate (`:71`); publics fold `imt_root`. Mutants
  `keeper_read-imt-root-unknown`, `keeper_read-imt-root-zero`; `keeper_read-slot-zero` regenerated.
- digest: `public_inputs_bytes` is exactly eight words, 256 bytes, `imtRoot` last (`sources/layout.move:11-32`;
  `Layout_Proofs/public_inputs_bytes_correct.lean:21,62`, `layout_bound_correct.lean:73`); mutants `eight_words-*`,
  `public_inputs_bytes-seven-words`.
- fault: `mark_faulted`'s version gate (`Proofs/FaultBook.lean:147`, `FaultRing.lean:192-195`);
  `fault_inner_returns_ok` (`FaultRing.lean:550-553`) takes the version premise, its witness book is at version 1.
- price: `abort_uninverted` never returns (`Proofs/InverseFacts.lean:650`, replacing `abort_uninverted_returns_iff`
  and `abort_uninverted_value`); `from_prices_inverse` returns only on the inverted quote (`:872`), and any
  `rejected_forward` leg aborts it (`:909`); `read_inverse_concrete` (`:935`) and `priced_dir_on_pyth_inverse_reading`
  (`PricedAction.lean:134`) keep the inverted reading only; `u_uninverted` (`:979`), `inverse_mirror` (`:1041`). The
  open LOW item `pyth_oracle.move:134-135` (uninverted quote returned) is closed by the code and by these theorems.
- membership: the version gate (`MembershipKey.lean:17` `check_version_iff`, `:29`, `:122`, `:173`), `migrate`
  (`:286`, `:293`, `Step` `:302-309`, `step_effect` `:317`), `assert_proved_verified` reads the gate
  (`MembershipMint.lean:167-172`); new specs `sources/key.move:43,52`; gate accepts `PassAdminCap` with `store`
  (M8 row above).
- loan_math: `publics_of_checks_now` and `checked_publics_checks_now` take `imt_root` (`Proofs/TimeGrid.lean:138-187`).
- pool, smoke: unchanged; both audit clean as they are.

`formal/run.sh` on the build server with `FORK` = forkB (patches 0001-0010, binary sha256 `81edb85d…7ce9`,
`TOOLCHAIN.md`) and `SUI_BIN` = sui 1.86.1, started 04:43Z: every gate matched (pool step 23, flow 23, market 3,
membership 3 + 1 cap function and 488 VK bytes, inserts 10, feecfg 1, book 6), each gate's own test suite passed;
clean-room audits, each `0 sorry` and footprint rc 0: smoke 1, pool 69, loan 13, digest 42, seal 29, loan_math 16,
fault 11, price 24, membership 20 proven (`recorded evidence/run/run.out`); loan-arith vectors match the
Lean model (1264 rows) and sdk-v4 reproduces them; the empty-query footprint fixture is refused.
`run.sh` was stopped at 06:47Z after its first two mutants, both rejected. Serial, the 259 mutants would have taken
about 20 h at 4-5 min each. The mutants and probes were judged by `recorded evidence/run/patchrun.sh`,
which copies `run.sh`'s `audit_copy` and `proof_error_files` and its verdict rules, 16 at a time with the same fork.
Results: the nine true specs audited rc 0 with no open proof. All 259 mutants were rejected by Lean at a proof line:
digest 25, fault 16, loan 58, loan_math 21, membership 30, pool 69, price 27, seal 12, smoke 1. All 9 probes were
refused, 3 of them new for the IMT (`probes/loan/`). Logs: `evidence/run/patchrun-p.out` and `ev-final.tgz`.

## Wave 2 P0-P1 (an internal development branch, 2026-12-20)

Branch base: bundle head 79cd7e588 (an internal development branch with the combined Lean rerun 452e2f224). The inverse
Pyth fix 99e8d60ee is already in that tree (`git merge-base --is-ancestor 99e8d60ee 79cd7e588`: rc 0), so it was not
picked again. The wave file's line numbers predate 452e2f224 and #582; what each target found and did:

**P0-1, inverse Pyth reader.** Premise check: 452e2f224 already removed the uninverted branch.
`read_inverse_concrete` (`specs/price_specs/lean/Proofs/InverseFacts.lean:935`) concludes `StoredAccepts`,
`InverseAccepts` and `InverseReading` with no `Or.inr`, from `abort_uninverted_aborts` (`:650`) and
`uninverted_path_aborts` (`:909`); the existing mutant `mutants/price/lean-abort_uninverted-returns.patch` states the
false `= .NoAbort` and is rejected. What was missing is the non-vacuity witness, now proven:

| Statement | Theorem (`Proofs/InverseFacts.lean`) |
|---|---|
| a Pyth object storing spot = EMA = 200_000_000 at exponent -8, conf 100_000, published 1_700_000_000 s, and a clock at 1_700_000_000_000 ms (`witnessPrice` `:1205`, `witnessObj` `:1209`, `witnessClock` `:1213`) | definitions |
| both legs pass `rejected_forward`; the inverted quote passes the acceptance rule | `witness_rejected` `:1215`, `witness_rejected_ema` `:1221`, `witness_accepts` `:1227` |
| `read_inverse` returns on them, its reading is `InverseReading` of the stored fields, spot and EMA 50_000_000 at exponent 8 (0.5) | `read_inverse_nonvacuous` `:1236` |

Mutants (`mutants/price/`): `p01-nonvacuous-spot-off-by-one`, `p01-nonvacuous-expo-nine`, `p01-witness-clock-stale`
(clock 400 s past the publish time), each rejected by Lean in `Proofs/InverseFacts.lean`. The wave's step 5 is a Move
edit; formal mutants patch `formal/specs/` only, and its Lean form is the existing `lean-abort_uninverted-returns`.

**P0-2, a state leaf is stored only after a verified proof.** Premise check: per-entry gates were already proven
(`Proofs/LoanAct.lean:396` `verified` for `act`; `Proofs/LoanEntries.lean:502`, `:684`, `:806` for `act_pair`,
`act_unpriced`, `act_unpriced_standin`), and `tools/check-book-step-complete.sh` already refused any caller of
`state_book::apply` other than those four (the `WRITES` table, `:169-174` at 79cd7e588). What was missing is a
statement over call sequences, and a gate that ties that statement to the compiled callers. New file
`specs/loan_specs/lean/Proofs/LoanBook.lean`:

| Statement | Where |
|---|---|
| `LoanBookStep`: every way the package changes a book state, `Step` of `Proofs/BookSpend.lean:541` less `apply`, plus a returning call of `act`, `act_pair`, `act_unpriced`, `act_unpriced_standin`; `LoanBookSteps` its sequences | `:45`, `:79` |
| `ProvedInsert a b l`: the step is a returning entry call whose `loan_action_vk::verify` accepted its proof on the public inputs built from the call's own arguments, and `l` is its `st_leaf` | `:85` |
| a returning `apply` adds a record for its own leaf and no other; the writes of `apply_by!`, `act`, and a returning `mark_faulted` add none other | `apply_leaf_new` `:26`, `writes_leaf_new` `:109`, `act_leaf_new` `:125`, `mark_faulted_leaf_back` `:142` |
| one package step adds a leaf record only as a `ProvedInsert` | `step_leaf_back` `:166` |
| over any package sequence, a leaf with a record at the end had one at the start or was stored by a `ProvedInsert` inside the sequence; from a book with no records, every record came from one | `state_leaf_requires_groth16_proof` `:205`, `fresh_book_leaf_proved` `:218` |
| a `ProvedInsert`'s leaf had no record before and has one after | `ProvedInsert.fresh` `:223` |
| every package step is a sequence of book `Step`s, so the spend-once theorems of `Proofs/BookSpend.lean` cover package sequences | `LoanBookStep.steps` `:242`, `LoanBookSteps.steps` `:261` |

The statements stop at `loan_action_vk::verify` returning true (`move/v4/loan/sources/loan_action_vk.move:24-34`, the
pinned `VK_LOAN_ACTION`); none uses `Groth16.verify_groth16_proof_internal_sound`. Mutants (`mutants/loan/`):
`p02-apply-leaf-new-old-only`, `p02-loanbookstep-raw-apply` (an unguarded `apply` constructor),
`p02-proved-insert-verify-false`, `p02-state-leaf-not-kept-from-start`, `p02-step-leaf-back-no-proved-insert`, each
rejected by Lean in `Proofs/LoanBook.lean`. The wave's Move mutant (step 4: `act_unpriced` skips the proof check,
`|_publics, _proof| true` at `move/v4/loan/sources/action.move:227`) cannot be a `formal/mutants` patch; run once on a
copy, the loan audit failed at `Proofs/LoanEntries.lean:630` (`pyth_ran` no longer matches the model:
`Unknown constant essey_v4.Action.act_unpriced.aborts.cont_0`), rc 1
(`recorded evidence/move-mutant/`). The book gate passes that edit, by design: callers are unchanged.

Gate: `tools/check-book-step-complete.sh` (the script that gates `apply`'s callers; `check-step-complete.sh` reads the
pool package only) now also requires `inductive LoanBookStep`'s constructors to be exactly `Step`'s less `apply` plus
one per compiled caller of `apply`, and refuses a mutable borrow of any `StateBook` field (was: `id` only) outside the
Step functions, so a helper appending to `book.tree` is refused. Six new fixtures (`tools/README.md`); the fixture
`deception-left-to-review` now edits `LoanBook.lean` too and still passes.

**P1-1, pool leaf counts and `roll_tree`.** Premise check: `deposit`/`faucet_grant` (+2, tree number kept) and
`transfer`/`transfer2` (+4) were already spec clauses (`specs/pool_specs/sources/deposit.move:45-46,75-76`,
`transfer.move:60-61,109-110`); the room-gate capacity clause (`next_index + 2·reserved_pairs ≤ cap`) is proven in
`sources/room_capacity.move` with `Room_capacity_Proofs` (the "Still open" paragraph of the note-tree checkpoint
predates it); `next_index' = 0` after `roll_tree` was proven as `roll_tree_cap` (`Proofs/PoolInv.lean:1848`, from
`merkle_new_next` `:1760`). `roll_tree` is at `move/v4/pool/sources/pool.move:636-648`. Added:

| Statement | Where |
|---|---|
| a returning `withdraw` keeps `tree_no` and adds exactly 4 to `next_index` | `sources/withdraw.move:63-64`; `Withdraw_Proofs/withdraw_correct.lean` (from `joinsplit_tree`, `pay_same`) |
| a returning `roll_tree` gives `tree_no' = tree_no + 1` | `Proofs/RollTree.lean:270` (`roll_tree_tree_no`) |
| every root `known_root` accepted before a returning `roll_tree` is accepted after: tree 0's ring stays in `Pool.tree`; a later tree's nonzero roots are filed under `OldRootKey` by `keep_roots`, and earlier `OldRootKey` fields stay | `Proofs/RollTree.lean:316` (`roll_tree_known_root`), with `keep_loop` `:101`, `known_slot` `:80`, `known_root_of_old` `:238` |

`roll_tree_known_root` takes `hlen : (active t p.val world).1.roots.length < 2^64` (`RollTree.lean:317`): the model's
list has no length bound and `keep_roots` reads the length as a u64. A tree `merkle_tree::new` builds has 30 roots; that
every active tree is such a tree is not proven here. Mutants (`mutants/pool/`): `p11-withdraw-next-index-plus-3`,
`p11-withdraw-tree-no-bumped` (rejected in `Withdraw_Proofs/withdraw_correct.lean`), `p11-roll_tree-known-root-lost`,
`p11-roll_tree-tree_no-plus-2`, `p11-keep_roots-slot-before-start` (rejected in `Proofs/RollTree.lean`). A Move edit
dropping `keep_roots(p, &old)` cannot be a `formal/mutants` patch; `p11-roll_tree-known-root-lost` is its Lean form.

**P1-2, the fault ring and `pinned_public_keys_aborts`.** Premise check: `prove_fault_member` carried
`hring : (treeBefore book.val leaf w).roots.length = 30` (`specs/fault_specs/lean/Proofs/FaultProve.lean:191` at
79cd7e588); `state_tree::new` builds 30 roots (`move/v4/loan/sources/state_tree.move:9,21-28,71-74`), `append` only
overwrites one slot (`:53`), and only `mark_faulted` writes the fault tree (`state_book.move:160-168`). Added:

| Statement | Where (`Proofs/FaultRing.lean` unless noted) |
|---|---|
| `FaultRingValid b w`: if the book has a fault tree, its ring has 30 roots | `:691` |
| a new tree has 30 roots; a book with no fault tree is valid; `treeBefore` then has 30 roots | `new_roots_length` `:696`, `no_fault_tree_valid` `:714`, `treeBefore_ring` `:723` |
| a returning `mark_faulted`, `fault_inner` or `prove_fault` keeps it | `mark_faulted_ring_valid` `:735`, `fault_inner_ring_valid` `:747`, `FaultProve.lean:216` (`prove_fault_ring_valid`) |
| a change keeping the book's id and its fault-tree field keeps it (frame, an assumption: TRUST-LEDGER row "Fault-tree frame") | `ring_valid_of_frame` `:776` |
| every state reachable from a book with no fault tree by those steps is valid | `FaultReach` `:789`, `FaultReach.valid` `:806`, `FaultProve.lean:227` (`prove_fault_reach`) |
| F1 without `hring`: the fault root after a returning `prove_fault` is the marked leaf's path root, on a valid or reachable book | `FaultProve.lean:239` (`prove_fault_member_reachable`), `:250` (`prove_fault_member_of_reach`) |

`fault_inner_mark` (`:283`) rewrites the proof of `fault_inner_member` (`:427`, statement unchanged) so it and
`prove_fault_member` no longer use the two `Domains` generator literals: `propext`, `Classical.choice`, `Quot.sound`.
`tools/check-book-step-complete.sh` now refuses a `FaultTreeKey` packed outside `mark_faulted`, `fault_root` and
`is_known_fault_root`, or named outside `state_book` (fixtures `fault-key-in-roll`, `fault-key-elsewhere`).
`pinned_public_keys_aborts` (`FaultSets.lean:664`) is already a theorem over the generated
`essey_v4.Outer.pinned_public_keys.aborts`; the generated `seal_.Bf_hmac_encryption.new_public_key.aborts` is
`NoAbort` for every input (patch 0006: `g2_from_bytes` opaque), so what stays open is the VM's G2 decode of the pinned
keys, TRUST-LEDGER row "The eight pinned Seal public keys are valid G2 encodings". Nothing in Lean closes it without a G2
decoder model; the per-set key list is `pinned_public_keys_eq` (`FaultSets.lean:593`). Mutants
(`mutants/fault_specs/`, 14): `p12-new-roots-29`, `p12-ring-valid-29`, `p12-treebefore-29` (the ring truncated to 29),
`p12-no-tree-has-tree`, `p12-mark-faulted-retired`, `p12-mark-faulted-no-hv`, `p12-fault-inner-no-hv`,
`p12-fault-inner-mark-no-event`, `p12-frame-no-borrow`, `p12-reach-start-has` (rejected in `Proofs/FaultRing.lean`),
`p12-prove-fault-no-hv`, `p12-prove-fault-reach-no-hr`, `p12-member-reachable-no-hv`, `p12-member-of-reach-no-hr`
(rejected in `Proofs/FaultProve.lean`).

**P1-3** (`ARG-GLUE-2`, `circuit_glue_specs`) was done in a parallel verification run and is not in this branch.

**Checked on the build server** (shared with a parallel verification run; fork
`/root/fork` built by `tools/sui-prover/build-fork.sh` with patches 0001-0010, `build-fork rc=0`, binary sha256
`cbf341efd62e4ae3663b7f03742bc9cf76fa468958df86f808af3ccb6e7c6d7e`, which differs from forkB's `81edb85d…` of the
previous run; `SUI_BIN` = sui 1.86.1). `formal/run.sh` on this tree, started 10:20Z: every gate matched (pool step 23,
flow 23, market 3, membership 3 + 1 cap function and 488 VK bytes, inserts 10, feecfg 1, book 6 with `LoanBookStep` 10)
and each gate's own test suite passed; clean-room audits, each `0 sorry` and footprint rc 0: smoke 1, pool 69, loan 13,
digest 42, seal 29, loan_math 16, fault 11, price 24, membership 20 proven (footprint: pool 81 proof modules, loan 19,
fault 19, price 31); the loan-arith vectors match (1264 rows) and sdk-v4 reproduces them; the empty-query fixture is
refused. `run.sh` was stopped at 12:11Z in its serial mutant phase. The mutants and probes were judged by
`recorded evidence/run/patchrun.sh` (a copy of `run.sh`'s `audit_copy`, `proof_error_files` and
verdict rules, paths changed), 16 at a time on a second copy of the same tree: the nine true specs audit rc 0 with no
open proof; all 286 mutants are rejected by Lean at a proof line, none by timeout (digest 25, fault 30, loan 63,
loan_math 21, membership 30, pool 74, price 30, seal 12, smoke 1); all 9 probes are refused. One existing mutant,
`mutants/pool/withdraw-n0-eq-n1.patch`, no longer applied after the new `withdraw` clauses (`PATCH-FAILED`); it was
regenerated against the new `sources/withdraw.move` and is rejected in `Withdraw_Proofs/withdraw_correct.lean`.
`#print axioms` of the new loan theorems: `propext`, `Classical.choice`, `Quot.sound` at most. Of the new price
theorems, `witness_*` use at most `propext`, `Quot.sound`; `read_inverse_nonvacuous` has the footprint of
`read_inverse_concrete` it is built on: the three standard axioms plus the generator literals
`essey_v3_market.Price.large_uint_u64_10000_val` and `essey_v3_oracle_pyth.Pyth_oracle.large_uint_u{64,256}_18446744073709551615_val`
(`._native.native_decide.ax_1_1`), which the generator emits because it renders those constants `opaque`; they are the
ledger's "generator literal" class (Sound table) and no proof file here writes `native_decide`. Logs:
`recorded evidence/run/` (`final-run.tgz`, `patchrun-final.out`, `axioms-final-*.out`), `evidence/p11/`,
`evidence/p12/`, `evidence/move-mutant/`.

## Circuit glue: ARG-GLUE-2 in Lean (P1-3, an internal development branch, 2026-12-20)

Package `specs/circuit_glue_specs` (no Move dependency; its one Move obligation, `glue::loan_action_public_inputs`,
gives the audit and the footprint check a theorem obligation). The circuit enters Lean two ways:

- **Cuts, generated.** `circuits/glue-lean.py` reads `LoanAction` (`circuits/v4/loan_action/loan_action.circom`), `JS4C`
  (`circuits/v4/joinsplit/js4c.circom`) and `FeeLane` (`circuits/v3/lib/fee_lane.circom`) and writes
  `Proofs/GlueGen{LoanAction,Js4c,FeeLane}.lean`: main inputs, one node per component instance and per template-level
  `<==` signal, each node's declared input ports (read from the template, circomlib 2.0.5 included) and the wires its
  wiring reads, `var`s expanded (G3), a template-level `<--` refused (G1). `run.sh` runs it with `--check`. Sizes:
  loan_action 129 inputs, 242 nodes; js4c 56 inputs, 34 nodes; FeeLane 13 inputs, 42 nodes (counted in the generated files).
- **Pieces, hand models cited to file:line.** `BabyAdd` (`babyjub.circom:40-49`), `MontgomeryDouble`
  (`montgomery.circom:135-141`), `IsZero` (`comparators.circom:30-33`), `MontgomeryAddSafe`/`Mux2Safe`/`BitMulSafe`
  and the `bits[]` chain (EMS:20-41, 49-50, 60-78, 92-106), `Num2Bits` (`bitify.circom:25-39`), `LessThan`
  (`comparators.circom:93-98`), `DivRem` (`divrem.circom:20-35`). The field is `Fp = Fin bn254`.

Theorems (all `0 sorry`, footprint inside `propext`, `Classical.choice`, `Quot.sound`):

| Theorem | File:line | Statement |
|---|---|---|
| `compose_piece_safe` | `GluePiece.lean:49` | a well-formed cut (`CutOk`: every declared port wired, reads only earlier wires) of `PieceSafe` nodes: two assignments agreeing on main inputs agree on every wire (GLUE.md §2) |
| `det_of_cut`, `det_outputs` | `GlueInstances.lean:25`, `:48` | the same with `<==` nodes discharged (`let_safe`, `GluePiece.lean:69`); only component instances stay as `TemplatesSafe` |
| `LoanAction.cut`, `.outputs_covered`, `.public_signals`, `.imtRoot_bound`, `.divrem_sites`, `.loan_action_det` | `GlueInstances.lean:63-84` | the loan_action cut is well formed (kernel `decide`); 6 outputs + `stRoot`, `imtRoot` = 8 publics; `imtRoot` (wire 123) is read by exactly one node, `gap` (`SpentGap`) port `root`; `divT`, `divK` are the two `DivRem` sites; the six outputs are Det |
| `Js4c.cut`, `.pieces`, `.js4c_det` | `GlueInstances.lean:96-106` | same for js4c; `js` (JoinSplitC: conservation, nullifiers), `lim`, `step`, `old`, `next`, `oldNul`, `cap` (cap check), `lane` are nodes; 5 outputs Det |
| `FeeLane.cut`, `.fee_lane_unique` | `GlueInstances.lean:118-125` | `fee`, `fee_note`, `ephX`, `ephY`, `fee_ct` Det given `PieceSafe` instances (ARG §6.6) |
| `complete_of`, `add_denoms_ne_zero` | `GlueEdwards.lean:13`, `:52` | twisted-Edwards completeness (BBJLP 2008 Thm 3.3, cited and not derived in ARG §2 L2): on two curve points `1 ± d·τ ≠ 0` |
| `baby_add_safe`, `baby_add_total` | `GlueEdwards.lean:81`, `:92` | on curve points every `BabyAdd` signal is unique (DetS) and a witness exists |
| `d_nonsquare`, `sqrtA_sq` | `GlueField.lean:103`, `:117` | `d` is not a square (Euler's criterion, `d^((p-1)/2) = -1` by kernel computation); `a = s²` with an explicit `s` |
| `dbl_det` | `GlueMont.lean:30` | `MontgomeryDouble` unique when `v ≠ 0` |
| `isZero_zero`, `isZero_ne` | `GlueMont.lean:43`, `:46` | `IsZero.out` is fixed for every input |
| `add_lam_det`, `add_out` | `GlueMont.lean:79`, `:91` | `MontgomeryAddSafe.lamda` unique for every input (EMS:30-31); with `u1 ≠ u2` the output is the chord sum |
| `no_collision` | `GlueMont.lean:154` | the gap3 bound: `c·x ≢ 0, c·y, -c·y (mod l)` for `0 < y < x`, `x + y < 2^148`, `c = 2^t` (uses only `l` odd and `2^148 < l`) |
| `bit_step`, `bit_mul_safe`, `bit_mul_det` | `GlueMont.lean:185`, `:231`, `:252` | every satisfying `bits[]` chain of a segment of `n ≤ 148` bits on base `2^t·M` outputs `2^(i+1)` and `acc_{i+1}` times the base, so it is Det; segment 0 (`t = 0`) and segment 1 (`t = 148`, exponents to 252) |
| `num2bits_sound`, `num2bits_det` | `GlueBits.lean:71`, `:82` | `Num2Bits(n)` input is a natural `< 2^n`; bits unique for `n ≤ 253` |
| `lessThan_det`, `lessThan_sound` | `GlueBits.lean:96`, `:106` | `LessThan(n)` output unique; `out = 1` gives `a < b` for ranged inputs |
| `divrem_unique` | `GlueBits.lean:145` | `DivRem(nb)`, `nb ≤ 96`: `q`, `r` are fixed by `num`, `den` (natural quotient and remainder) |

**Premises, not axioms** (TRUST-LEDGER.md, "P1-3 circuit glue"): `Fermat` (`GlueField.lean:24`, Fermat's little theorem
in `Fp`, i.e. `bn254` prime) on every theorem that cancels; `MontModel` (`GlueMont.lean:117`, the subgroup `L` as
`k ↦ k·M` with the tangent/chord formulas as its law) on the BitMulSafe theorems; `TemplatesSafe` on the instance
theorems.

**Open (not mechanized; ARG-GLUE-2-SIX prose and Picus verdicts still carry them):**
1. `bn254` and `l` primality: no Lean certificate checker in core; `Fermat` stays a premise and `l` prime is used
   nowhere (only `l` odd and `2^148 < l`).
2. The group facts in `MontModel` (curve group law, `k·M` depends on `k mod l`, no 2-torsion in `L`, equal `u` only for
   `±`): would need the Edwards/Montgomery group law and its associativity in Lean.
3. `SegmentMulSafe`'s `e2m`, `m2e`, `eadder`, `lastSel` and the `EscalarMulSafe` join (EMS:88-90, 111-128, 144-183),
   `BabyPbk`/`EscalarMulFix` (ARG §5, the gap4 interval check) and `EcdhBlind`'s own composition (ARG §6): not modelled,
   so `EcdhBlind`'s `PieceSafe` is a `TemplatesSafe` premise.
4. `TemplatesSafe` is not discharged from the field lemmas: the cut theorems are over an abstract value type, the
   piece lemmas over `Fp`; linking them needs each template's constraint model. Poseidon and the Essey sub-templates
   (StateLeaf, CapStep, …) rest on Picus default `safe` (GLUE.md §4).
5. A partially wired array port (one index of `inputs[k]` dropped) is not seen: ports are per name.

**Mutants** (`mutants/circuit_glue_specs/`, 13, each a false spec or a dropped constraint): `gap-root-wire-dropped`,
`imtRoot-not-public`, `js4c-lane-eph-dropped`, `feelane-ecdh-pubX-dropped`, `cut-forward-reads`,
`babyadd-xout-pin-dropped`, `d-nonsquare-is-a`, `mdouble-pin-dropped`, `maddsafe-samex-pin-dropped`,
`bitmul-mux-unselected`, `collision-bound-251`, `divrem-r-lt-den-dropped`, `num2bits-width-254`. All 13 rejected by Lean in a proof file that closes on the true spec, none by timeout (build
the build server, run.sh's own `audit_copy`/`proof_error_files`, 2026-12-20). True spec: clean-room audit 2 proven, 0 sorry; footprint rc 0 over 11 proof modules.

## Lean follow-ups (LF1, an internal development branch, 2026-12-20)

Base: an internal development branch 63ad84a24. Rulings: Q4 (queue `hlen` and the fault frame after Wave 3), Q5 (P1-3
order: TemplatesSafe link, EscalarMulSafe join, Pratt certificate). No change under `move/` or `circuits/`.

**A. `roll_tree_known_root`'s `hlen`, discharged.** New file `specs/pool_specs/lean/Proofs/RollRing.lean`:

| Statement | Where |
|---|---|
| the `insert_pair` loop keeps the ring's length; one `insert_pair` (`pairStep`) and any fold of them never lengthen it (a full tree gives the default tree, with no roots) | `insert_pair_loop_roots` `:16`, `pairStep_roots_le` `:53`, `foldPairs_roots_le` `:61` |
| `TreeLe a w b w'`: same tree number, active ring no longer; kept by the frame lemmas, `insert_leaves`, and each of the ten inserting entries | `:67`; `insert_leaves_le` `:82`, `joinsplit_le` `:93` … `room_heartbeat_le` `:378` |
| `merkle_tree::new(20)` has at most 30 roots | `merkle_new_roots` `:498` (loops `:408`, `:440`, `:467`) |
| `RingOk`: while the tree number is not 0 the active ring has at most 30 roots; `roll_tree` establishes it, every `Step` keeps it, so does every `TreeSteps` sequence; a fresh pool has it | `:511`; `roll_tree_ring` `:533`, `step_ring` `:548`, `steps_ring` `:576`, `ring_fresh` `:587` |
| L1.4 on reachable pools, no ring premise | `roll_tree_known_root_reach` `:598` |

`roll_tree_known_root` (`RollTree.lean:316`) now takes `hlen` only when the tree number is not 0, the one branch that reads
it. The outside changes of `TreeSteps` satisfy `TreeFrame` (`PoolInv.lean:1456`), the premise `steps_cap` already has.
TRUST-LEDGER row "A pool's active tree has fewer than 2^64 roots" is removed. Mutants (`mutants/pool/`):
`lf1-ring-ok-29`, `lf1-pairstep-roots-shrink`, `lf1-ring-fresh-has-tree`; `p11-roll_tree-known-root-lost` regenerated
for the new `hlen` line.

**B. The fault-tree frame, proven for the book's own steps.** The fault render did not contain `set_retired`, `migrate`,
`roll`, `apply` or `imt_hint`; the new spec file `specs/fault_specs/sources/book_frame.move` has the prover render them
(five `*_keeps_fault` specs, "the fault root is as it was", plus `reads_keep_fault` for the spent-IMT and record reads
the shared proofs use; 6 obligations, proven in `lean/essey_v4_fault_specs/Book_frame_Proofs/`). `Proofs/BookSpend.lean`
and `Proofs/ImtFrame.lean` in `fault_specs` are byte copies of `loan_specs`' (`run.sh` compares them). New file
`Proofs/FaultFrame.lean`: `SameFault` (`:13`, every `FaultTreeKey` field kept), `roll_fault` `:25`, `imt_hint_fault`
`:34`, `apply_fault` `:41` (id kept, `SameFault`), `fault_root_eq` `:64`. `FaultReach` (`FaultRing.lean:795`) now has a
constructor per `BookSpend.Step` function plus `fault_inner`, and an `outside` constructor narrowed to `SameFault`
changes; `FaultReach.valid` `:821` (via `ring_valid_of_same` `:786`). `tools/check-book-step-complete.sh` requires
`FaultReach`'s constructors to be `Step`'s plus `start` and `fault_inner` (fixtures `fault-reach-no-roll`,
`fault-reach-extra`). What stays assumed is that code outside `state_book.move` cannot write a `FaultTreeKey` field
(ledger row "Fault-tree frame, outside `state_book.move`"), the class of `SameBook`. Mutants (`mutants/fault_specs/`):
`lf1-reach-outside-unframed`, `lf1-same-fault-null-code`, `lf1-roll-keeps-fault-ne`, `lf1-apply-fault-root-moves`;
`p12-frame-no-borrow`, `p12-reach-start-has` regenerated.

**C. `TemplatesSafe` linked to the field models** (follow-up 4). `circuits/glue-lean.py` now also writes `args`, the
integer arguments of each component built once, as a scalar, from literals. `Proofs/GlueLink.lean`: a wire carries the
node's output signals as `List Fp`; `Piece` (`:23`) names the models `Num2Bits`, `LessThan`, `LessEqThan`, `IsZero`,
`IsEqual`, `ForceEqualIfEnabled`, `DivRem` with the width each uniqueness lemma needs (`Piece.ok` `:33`); `Piece.det`
`:83` and `piece_safe` `:110` make a linked node `PieceSafe`; `templates_safe_of_link` `:135` reduces `TemplatesSafe` to
`Link` (the node's constraints are its model on inputs that read only its wires, `:123`) and `RestSafe` (`:131`). Linked
instances (kernel `decide`, with the exact remaining list in the statement): loan_action 34 of 122, js4c 2 of 23,
FeeLane 19 of 24 (`linked` `:162`, `:194`, `:217`). Not linked: the curve pieces `BabyAdd`, `MontgomeryDouble`,
`MontgomeryAddSafe`, `BitMulSafe` are not nodes of these cuts (they sit inside `EcdhBlind`), and the `is[i]` `IsEqual`
array has no scalar arguments. Mutants (`mutants/circuit_glue_specs/`): `link-lessthan-width-253`,
`link-num2bits-width-254`, `link-iszero-pin-dropped`, `link-feelane-rest-drops-ecdh`, `link-args-num2bits-254`.

**D(3). The `EscalarMulSafe` join.** `Proofs/GlueJoin.lean`: field models of `Edwards2Montgomery`, `Montgomery2Edwards`
(`montgomery.circom:30-40`, `:49-58`) with uniqueness `e2m_det` `:31`, `m2e_det` `:37`; `SegC` (`:57`, EMS:80-128) and
`seg_det` `:66` (one segment on `2^t·P`: `out` a function of the bits and a curve point, `dbl = 2^(t+n-1)·M`); `JoinC`
(`:133`, EMS:131-183 at `n = 253`) and `escmul_join_det` `:144`: on `P ∈ L` two assignments with the same bits have the
same output. New premise `EdModel` (`:23`, the Edwards side of the curve facts; ledger row). Not modelled still:
`BabyPbk`/`EscalarMulFix` (the gap4 interval check) and `EcdhBlind`'s own composition. Mutants: `join-m2e-y-pin-dropped`,
`join-zeropoint-unpinned`, `join-e2m-y-ne-1-dropped`.

**D(1). `bn254` is prime, in core Lean.** `Proofs/GluePrime.lean`: Lucas's test `lucas` `:190` (an element of order
`n - 1` makes every non-zero residue a power of it, by `pow_distinct` and the counting lemmas `inj_le`, `hit`; the order
argument `no_small_order` uses `cover`, which needs each listed factor prime), its checker form `lucas_of_check` `:209`,
and 46 certificate theorems down to `prime_2`, each `decide +kernel` on a fuel-bounded binary `powMod`; `lucas_bn254`
`:455`, `fermat_bn254` `:468` proves `GlueField.Fermat`. `formal/circuits/pratt-cert.py` prints the tree; Lean re-checks
every number. The `_closed` theorems of `GlueLink.lean` (`:183`, `:206`, `:228`) and `escmul_join_det_closed`
(`GlueJoin.lean:189`) carry no `Fermat`. Mutants: `pratt-bn254-square-generator`, `pratt-bn254-factor-29-dropped`,
`pratt-order-bound-includes-n-1`, `pratt-composite-9-claimed-prime`.

**Still open after LF1** (from the "Circuit glue" list above): `l` primality (used nowhere; only `l` odd and
`2^148 < l`); the group facts behind `MontModel` and `EdModel`; `BabyPbk`/`EscalarMulFix` and `EcdhBlind`'s composition;
`RestSafe` for the instances listed in the `linked` theorems; partial array ports.

**Checked on the build server** (fork built by
`tools/sui-prover/build-fork.sh` with patches 0001-0010, `build-fork rc=0`, binary sha256
`79478139de38af32aceefb25e9c8c7ca6e24faf50fdedb310f297ca499943c0d`; `SUI_BIN` = sui 1.86.1). `formal/run.sh --parallel 16`
on the staged tree, 2026-12-20T22:57:39Z to 2026-12-21T03:33:33Z (wall clock 275m54s), rc 0: every gate matched (pool
step 23, flow 23, market 3, membership 3 + 1 cap function and 488 VK bytes, inserts 10, feecfg 1, book 6 with
"LoanBookStep: 10 constructors match; FaultReach: 9 match") and each gate's own test suite passed (book-step 68 cases);
clean-room audits, each `0 sorry` and footprint rc 0: smoke 1, pool 69 (82 proof modules), loan 13, digest 42, seal 29,
loan_math 16, fault 17 (28 proof modules), price 24, membership 20, circuit_glue 2 (14 proof modules); loan-arith 1264
rows and sdk-v4 reproduces them; glue-lean 3 of 3 modules current; the empty-query fixture is refused; 318 mutants
rejected by Lean at a proof line, none by timeout (circuit_glue 25, digest 25, fault 34, loan 63, loan_math 21,
membership 30, pool 77, price 30, seal 12, smoke 1); 9 of 9 probes refused. `#print axioms` of `roll_tree_known_root_reach`
and `steps_ring`: the three standard axioms and `essey_v4_pool.Pool.large_uint_u64_1048576_val` (generator literal,
already ledgered); of `FaultReach.valid`, `prove_fault_member_of_reach`, `fermat_bn254`, the three `_closed` glue
theorems and `escmul_join_det_closed`: `propext`, `Classical.choice`, `Quot.sound`. Evidence:
`recorded evidence/lf1-run-evidence.tgz` (run output, logs, axioms, audits).

## Properties (P4.1a–c), status

| Property | Status | Mutant(s) | Branch |
|---|---|---|---|
| L1.1 `deposit`, L1.2 `faucet_grant`, L1.3 `transfer`/`transfer2`, L1.4 `withdraw` (money) | proved; leaf counts proved on all five (`withdraw` since Wave 2 P0-P1) | `deposit-balance-off-by-one`, `faucet_grant-faucet-unchanged`, `transfer-fee-taken-twice`, `transfer2-cap_ct-length-3`, `withdraw-balance-forgets-fee` | an internal development branch |
| L1.5 (part) `pay`, L1.23 (part) `insert_pair`, L1.8 (part) `mark_spent` | proved | `pay-off-by-one`, `insert_pair-advance-3`, `mark_spent-n0-eq-n1` | an internal development branch |
| L1.8, L1.9, L1.10, L1.11 spend once, over any call sequence | proved (`PoolSpend.lean`, `spent_frame.move`) | the `*-n0-eq-n1`, `*-spent-before`, `*-unspent-after`, `*-unspends`, `room_spend-spends-nothing-new` mutants | an internal development branch |
| L1.13 proof before write (5 entries), L1.28 (part), L1.29 (part) | proved as Lean theorems, assuming `stub == false` | model mutants only (Pool entries checkpoint) | an internal development branch |
| R1, R2 (sum), R3, R6, X1 (pool side) room gate | proved; I-RES second clause and leaf appends open | the 13 room mutants | an internal development branch |
| L2.10 (abort half) `heartbeat_floor` | proved | `heartbeat_floor-drop-step-8` | an internal development branch |
| Loan `act` keeps pool balances, `state_book::apply` spends and records | proved | `act-balance-off-by-one`, `apply-not-spent` | an internal development branch |
| D1, D2, D3, D6 digest domain separation | proved for the 8 loan builders | the 5 `digest_specs` mutants | an internal development branch |
| L1.6 coin conservation over any call sequence; reservation book balanced | proved (`Proofs/PoolConserve.lean`, `PoolReserve.lean`) | the 4 `Ledger_Proofs` mutants | an internal development branch |
| Note tree: `insert_leaves` advances `next_index` by the leaves inserted; tree clauses on deposit, faucet_grant, transfer, transfer2 | proved (`Proofs/PoolTree.lean`) | the 8 tree mutants | an internal development branch |
| F6–F9, D4, D5 Seal key release and pinned constants | proved | the 10 `seal_specs` mutants | an internal development branch |
| Loan arithmetic (A7), heartbeat floor, time grid, capacity, fee config | proved; the A7 seizure block complete below a 2^64 target | the 21 `loan_math_specs` mutants | an internal development branch |
| L2.30, L2.31 with R4, X2: `act` and the state book; L2.26: `act_pair`, `act_unpriced`, `act_unpriced_standin` and the unpriced door | proved | the 34 `loan` mutants | an internal development branch, an internal development branch |
| M1–M6, M8, M9 membership package | proved | the 23 `membership` mutants | an internal development branch, an internal development branch |
| Fault path, `prove_fault` wrapper, Seal BLS natives opaque (patches 0008, 0009) | proved | the 16 `fault_specs` mutants | an internal development branch (contains an internal development branch) |
| Price windows, reading integrity, market parameters, the inverse Pyth lane | proved | the 22 `price` mutants | an internal development branch, an internal development branch |
| Digest domain separation over the tagged Poseidon inputs | proved | the 23 `digest_specs` mutants | an internal development branch, an internal development branch |
| Pool admin and key-pin authority; spend once over any interleaving; VK admin; capacity over every insertion | proved; the key theorems assume `Frame` | the admin, `vk_admin` and `Room_capacity` mutants in `mutants/pool` | an internal development branch, an internal development branch, an internal development branch |
| Keeper read spent IMT: insert gap and hint refusal, sorted list, ring of the last 8 roots, `apply` hint and single insert, frames; keeper read refuses an unknown IMT root | proved; `Run.same` assumed for outside code | the 23 `mutants/loan/*imt*`, `keeper_read-imt-root-*` | an internal development branch |
| P0-1 inverse Pyth reader returns on a concrete quote (`read_inverse_nonvacuous`) | proved | the 3 `p01-*` mutants | an internal development branch |
| P0-2 a state leaf is stored only by a returning entry whose loan-action proof verified, over any package sequence | proved over `LoanBookStep`; the book gate ties it to `apply`'s compiled callers | the 5 `p02-*` mutants | an internal development branch |
| P1-1 `roll_tree`: tree number + 1, known roots kept; `withdraw` leaf count | proved; `hlen` premise | the 5 `p11-*` mutants | an internal development branch |
| P1-2 fault ring 30 slots on every reachable book; F1 membership without `hring` | proved; fault-tree frame assumed (gate-checked) | the 14 `p12-*` mutants | an internal development branch |
| L1.7, L1.26 exact abort sets; other L1.x, L2.x, L4.x | open | — | — |

## Step 5: Picus on the six circuits (P4.2), first pass

Files: `circuits/INVENTORY.md`, `circuits/GLUE.md`, `circuits/UNDERCONSTRAINED.md`, `circuits/PLANTED-FAULTS.md`,
`circuits/RANGE-CHECKS.md`, `circuits/LINT.md`, `circuits/verdicts/` (one JSON per run and `SUMMARY.md`), logs
`logs/step5/`. Scripts: `circuits/build-r1cs.sh`, `run-picus.sh`, `run-tier.sh`, `plant-faults.mjs`, `range-table.py`.

| P4.2.4 item | Status | One line |
|---|---|---|
| 1. whole `safe`, or pieces `safe` + reviewed glue | **open** | membership_v4, funds_read: whole default vacuous, whole strong `timeout` / `unknown`; R2 pieces all `safe` in default mode (GLUE.md §8). deposit and js4 whole `timeout` at 21,600 s; js4c, loan_action whole still running (cap ends Dec 15 ~21:24Z); no whole run `unsafe`. The curve chain rests on the written argument (GLUE.md §5, §9.3) until the cvc5 60 s escalation decides; the review's 12 points answered in GLUE.md §9, his sign-off and the outside reviewer's still pending |
| 2. `--strong` on every piece, intermediates listed | done for the run; list partial | 85 pieces run in both modes; `unsafe` intermediates listed with reasons; 20+ pieces `unknown`/`timeout` in strong, so Picus gives no list for them |
| 3. planted faults caught | detection carried by witness mutants + KATs (rule of Dec 15): `circuits/R3-MAP.md`, 43/43 constraint-deleting mutants killed | Picus has low power here (measured limit, PLANTED-FAULTS.md, TRUST-LEDGER.md): it caught free-signal faults only in small cones, `mux2safe`, `range64` (z3 counterexample replayed as two witnesses), and the R2 pieces `mem_domset` ×2, `fr_nonzero`, `fr_bind`; every Poseidon/wide-bit cone fault `unknown`/`timeout` |
| 4. Move agreement on regenerated inputs | done for all six, with the limits below | loan_action, js4c: first pass. js4: `gen-move-fixtures.mjs` re-run with a copy of the TEST-ONLY key, every non-proof line except `vk()` byte-identical (that key copy is another TEST-ONLY setup of the same r1cs), pool 385/385 with the regenerated fixture. deposit, js4, funds_read, membership_v4: `circuits/move-agree.mjs`, circuit = model 0 mismatches (7, 11, 5, 12 rows), generated Move KATs pass (pool 18, membership 8) and fail when one value is changed; `fixtures.json` of deposit, js4, funds_read regenerated byte-identical. Logs `logs/step5/agree/` |
| 5. LINT clean, RANGE-CHECKS complete | done | no unpinned `<--`, no unconstrained signal or output; every comparator input ranged (11 by hand) |
| 6. semantic specs (L3.5, L3.6) | **partial**, reviewer sign-off pending | `circuits/SEMANTIC-SPECS.md`: js4 L3.6 a-d written; js4c conservation, nullifier, Merkle written, capped ownership and H-CAP open; loan_action L3.5 not started |
| 7. compute log, zero instances | open | server kept for Steps 1-6 (brief) |

**Item 4 limits and one finding (second pass).**
- No TEST-ONLY zkey for deposit, funds_read or membership_v4 was found on the development server (`find /` for
  `*funds*read*`, `membership_v4*zkey`, `deposit*.zkey`: only 5-22 byte test fakes); the live testnet keys under
  `/srv/essey/zkeys/` were not used. So those three were checked on witness publics, and membership_v4's Move side
  verifies the committed `services/v3api/test/fixtures/v4-pass-proofs.json` proofs against the lanes Move builds.
- deposit: the V4 pool's deposit tests run on the SP-03 skeleton key (`move/v4/pool/tests/dev_keys.move:1-3`), so no
  V4 Move test verifies a real deposit-circuit proof; the agreement is `pool::h_ctx_dep` = circuit `hCtx` on 7 cases.
- **funds_read bind tags differ between the V4 Move code and every TS model in the repo.** V4 Move binds with
  `essey-v4/seal/list` and `essey-v4/seal/funds` (`move/v4/membership/sources/membership.move:45,48`); the reference
  model and the only SDK prover use `essey-v3/...` (`circuits/v3/ref/funds-bind.mjs:9-10`,
  `packages/sdk-v3/src/v3/funds.ts:10`), and `move/v4/pool/tests/funds_read_fixtures.move` carries the v3-tag bind. A
  model with the v4 tags equals Move's `funds_bind` (`agree_membership_tests::funds_bind_is_the_v4_tagged_bind`). The
  circuit takes the bind as an opaque public input, so this is not a circuit fault; it means a funds-read proof built
  by today's TS code would not pass a V4 request read. The V4 request-read tests stub the proof (`funds_ok`,
  `move/v4/loan/tests/seal_policy_tests.move:176-191`). Not fixed here (queued).

**Rulings (Dec 15, via the coordinator):** R1-R3 approved as proposed: z3 dropped (a z3-only `safe` is
`unknown`); membership_v4 and funds_read gated on strong mode, the R2 split pieces and planted faults; item 3 means
free-signal faults are caught, deleted checks are covered by the Move agreement and KATs (`circuits/R3-MAP.md`). His
twelve review points on GLUE.md §5 are answered in `circuits/GLUE.md` §9; his sign-off is still open.

**Tool finding:** Picus v1.0.3 with `--solver z3` returned `safe` for a plainly underconstrained circuit
(`circuits/GLUE.md` §4a, reproduction in `logs/step5/z3dbg/`). The P4.2.2 escalation's last rung is not sound; z3 `safe`
results are not used.

**Repo finding (not fixed here):** `circuits/v4/test/js4c.test.mjs` test 15 ("the TEST-ONLY key record is for this r1cs,
these sources and the committed verifying key") fails on `3e196e06e827e5c794df7180c23606a1b698a71a`: `js4c.testonly.json:79` records the sha256 of
`circuits/v4/lib/domains_v4.circom` as `ea8baf3590e3440e971774752be29adbd4e5a9c242e44b6036bf19227dc29877`, the file is now `8c191e6171e80a7d6a37240a07cbcf73898d039266796f392ff0831c9775b700` (changed by WAVE-P2 `793fd42ce9cb88d805d8631105b4f0684827a3c3`; the
first pass had the two hashes the other way round). The js4c r1cs is unchanged (O1 sha256 `ab8af6bc6e514e1a547d479e24fb3f69161d7aaa573c20c6dbd8af6f0b0a0db7` equals the
record), so it is a stale source hash, not a circuit change (`logs/step5/js4c-test.out`). With line 79 set to
`8c191e6171e80a7d6a37240a07cbcf73898d039266796f392ff0831c9775b700` on a scratch copy the file passes 16/16
(`logs/step5/agree/js4c-test-with-record-fix.out`). The record on this branch is updated to that hash.
