# formal/tools

## sui-prover (Essey fork)

**Upstream:** `https://github.com/asymptotic-code/sui-prover`, revision `d4a6a9ede3f0334cccb265ce17034bf3e6a7f537`
(release 3.1.1, the revision the Homebrew formula pins; `TOOLCHAIN.md`). `git archive --format=tar d4a6a9ed | sha256sum`
= `3fb5a70769aee128cc407f22af508e7c8f0901f10309fd43751f7086dcd93e5c`; tree `1b7a4e226757f7ab7efddad415128f0fa51b5fcd`.

`check-step-complete.sh` reads the compiled pool package, never the Move source text: it builds a copy of `move/v3` and
`move/v4` with `sui move build` (`SUI_BIN`, against its own config with an empty keystore and an RPC address nothing
listens on; exit 3 if sui prints or stores key material), then reads signatures with resolved types from
`sui move summary --bytecode` and the body of `pool` from `sui move disassemble`. It fails when the open (public,
public(package), entry) functions of module `pool` with a parameter that mentions `Pool` (any type arguments) other than as
`&Pool` are not exactly the `Step` constructors in `PoolSpend.lean` and the `<name>_keeps_spent` specs in
`spent_frame.move` with a proof file stating each theorem; when such a function returns `&mut` anything or a type that
mentions `Pool`, `UID` or `Table`, or takes `&mut UID`; when any open function of the package returns `&mut Pool`,
`&mut UID` or `&mut Table`; when `Pool` has an ability besides `key`, is packed outside `new_pool`/`create` or is
unpacked; or when another module holds a `Pool` other than by reference or a struct field mentions `Pool`.
Threat model: a drift check. It catches a new or changed function in ordinary code that the proofs do not cover, however
the source spells it; it is not a defence against source, `Step` constructor, spec and proof file edited together to
deceive it (the `deception-left-to-review` case passes by design), which is review's job. `run.sh` runs it and
`check-step-complete-tests.sh` first: 46 cases in `fixtures/pool-step/mutate.py`, each a real build of an edited copy,
including the twelve spelling evasions of the loan-book review (REV-LEANLOAN2-r1 gate2) and its compiled-view cases (r3)
adapted to `Pool`.
`check-flow-complete.sh` fails when `Moved` in `PoolConserve.lean`, with its flows removed, is not textually the `Step`
relation of `PoolSpend.lean`, or when a theorem tying the two is missing; `run.sh` runs it next.

`check-market-step-complete.sh` is the same gate for the market parameter invariant: the public `&mut Market`
functions of `move/v3/market/sources/market.move` and the `MStep` constructors in
`specs/price_specs/lean/Proofs/ParamsFacts.lean` must be the same names; `run.sh` runs it and
`check-market-step-complete-tests.sh` first.

`check-book-step-complete.sh` is a drift check: a new or changed function in ordinary code that the state-book proofs
do not cover fails it. It is not a defence against source, constructors, specs and proof files edited together to deceive
it (fixture `deception-left-to-review` passes it); that is review's job. It builds a copy of `move/v4/loan` (non-test,
`sui` from `SUI_BIN` or `PATH`, its own empty-keystore config) and reads the compiled modules: `sui move summary
--bytecode` for signatures with resolved types, `sui move disassemble` for the bodies of every module. It fails unless
the non-private functions of `state_book` whose parameters mention `StateBook` other than as `&StateBook`, the `Step`
constructors in `specs/loan_specs/lean/Proofs/BookSpend.lean` (less `outside`) and the `<name>_keeps_spent` specs whose
proof file states the theorem are the same names (comments stripped). It refuses:
- a `state_book` function that returns `&mut`, a `StateBook`, `UID`, `NullKey` or `LeafKey`, or takes `&mut UID`;
- a `NullKey` or `LeafKey` packed in `state_book` outside those functions and the getters `is_spent`, `has_leaf`, `record`,
  `is_faulted` (each takes `&StateBook` and packs the key to read with it), or `StateBook.id` borrowed mutably outside
  those functions;
- a function elsewhere in the package that holds a `StateBook` other than by reference, names `NullKey` or `LeafKey`, or
  returns `&mut UID`;
- a `StateBook` with any ability but `key`, a pack of it outside `init`, a branch in `init`, a call of `init`, or an
  unpack;
- a caller of the book's two writes outside the proven code: `state_book::apply` must be called by exactly
  `action::act`, `act_pair`, `act_unpriced` and `act_unpriced_standin` (each proven to verify the loan-action proof
  first, `specs/loan_specs/lean/Proofs/LoanAct.lean`, `Proofs/LoanEntries.lean`), `state_book::mark_faulted` by exactly
  `outer::fault_inner`, and that private function by exactly `outer::prove_fault`; `apply` and `mark_faulted` must stay
  `public(package)` and `fault_inner` private, none `entry`. A call inside a macro counts for the function it expands
  into. `prove_fault` itself is not proven here.
- a spent-IMT write outside `apply`: `spent_imt::insert` must be the one open function of `spent_imt` that takes
  `&mut UID`, stay `public(package)` and not `entry`, and be called by exactly `state_book::apply` (fixtures
  `imt-insert-new-caller`, `imt-insert-made-public`, `imt-second-uid-writer`; `imt-private-writer-allowed` passes).
  `Proofs/Imt.lean` `Run` reads the IMT's history through this.
- a mutable borrow of any `StateBook` field (`id`, `tree`, `tree_no`, `retired`, `version`) in `state_book` outside the
  Step functions, so no private helper appends to `book.tree` or writes under `book.id` (fixtures `tree-append-helper`,
  `tree-no-helper`);
- a `FaultTreeKey` packed in `state_book` outside `mark_faulted`, `fault_root` and `is_known_fault_root`, or named
  outside `state_book` (fixtures `fault-key-in-roll`, `fault-key-elsewhere`): the fault ring's frame
  (`specs/fault_specs/lean/Proofs/FaultRing.lean` `ring_valid_of_frame`) reads the fault tree's field this way;
- an `inductive LoanBookStep` in `specs/loan_specs/lean/Proofs/LoanBook.lean` whose constructors are not exactly the
  `Step` constructors less `apply`, plus one per compiled caller of `state_book::apply` (fixtures
  `loanbook-entry-removed`, `loanbook-raw-apply`, `loanbook-book-ctor-missing`, `loanbook-commented-ctor`). P0-2's
  `state_leaf_requires_groth16_proof` is a theorem over `LoanBookStep`, so this ties it to the compiled callers.
- an `inductive FaultReach` in `specs/fault_specs/lean/Proofs/FaultRing.lean` whose constructors are not exactly the
  `Step` constructors plus `start` and `fault_inner` (fixtures `fault-reach-no-roll`, `fault-reach-extra`): the fault
  ring's invariant `FaultReach.valid` covers every book step only while it names each.

The body rules fail closed on harmless refactors too: a private helper that takes over a Step function's key write, or an
`assert!` added to `init`, is refused. Keep the write in the Step function, or extend the rule on purpose.

`run.sh` runs it and `check-book-step-complete-tests.sh` (68 cases in `fixtures/book-step/mutate.py`, one build each)
first. Reasoning, not checked here: `init` runs once, when the package is first published, and an upgrade does not run
it again, so one pack without a branch is one book. UNVERIFIED by us (no Sui upgrade document is in this repo or on this
machine): a compatible upgrade cannot add an ability to a published struct, which is what wrapping the book in another
object would need; the abilities check above is the cheap guard. Measured 2026-12-17: a constructor given an extra
premise stops `roll_keeps_spent_correct.lean` from closing. UNVERIFIED and not caught by this script: a frame spec
weakened in place (for example to a clause that is always true) still proves; the sequence theorem in `BookSpend.lean`
does not depend on the frame specs.

`patchrun.sh` is the mutant and probe phase of `run.sh`, many audits at a time; `run.sh --parallel N` runs it with N
jobs after the gates, audits and checks, in place of the serial phase, and exits non-zero when it does. Without the
flag `run.sh` is unchanged. It audits a copy of each package once on the true spec, then each patch, with the same
copy, patch and verdict rules as the serial phase (`run.sh` `audit_copy`, `proof_error_files` and the loops after
them): a mutant counts only when it raises a Lean error in a proof file that closes on the true spec; a timeout, a
patch that does not apply, or no error at a proof line fails the run; a probe must be refused by the audit or the
footprint check. Logs are `<pkg_dir>-<patch name>.audit.log`, so same-named patches in two packages never share one.
It can be run alone on a subset, from `formal/`:
`PROVER=<fork>/bin/sui-prover-essey FOOTPRINT_SHARE=<fork>/share/sui-lean tools/patchrun.sh <logdir> <jobs> <patch>...`.
Its helpers repeat `run.sh`'s; a change to the verdict rules goes in both.

`check-footprints.sh` reads a generated Lean project and rejects a proof whose axiom footprint is outside
`TRUST-LEDGER.md`. Before any `lake` call it refuses, itself, a project holding a build-time effect token (`#eval`,
`run_cmd`, `initialize`, `IO`, `unsafe`, `extern`, `implemented_by`, `macro`, `elab` and the rest listed in
`TRUST-LEDGER.md`) in any file outside `.lake`, comments and strings included; any symlink; and a lakefile or
`lake-manifest.json` outside the generator's shape. Files byte-identical to the fork bundle under `FOOTPRINT_SHARE`
(set by `formal/run.sh`) are the only exception. The remaining assumption is that Lean and Lake run no project code
without those tokens or lakefile lines; soundness of counting rests on that plus checks (2)-(4) in `TRUST-LEDGER.md`.
`check-footprints-tests.sh` (Lean 4.32.2 on `PATH`, or `LEAN_BIN`) runs every project in
`fixtures/footprints/`: the positive controls `positive` and `nd-literal`, the lookup probes (`_root_`, missing, empty,
shard stem), the `native_decide` forgeries (`nd-*`), the Groth16 shadow module (`g16-shadow`), the build-time attacks
(`A-daemon`, `A-init`, `A-lakefile`, `A-lakefile-toml`, `A-manifest`, `A-require` with `A-require-outside`, `A-srcdir` with `A-srcdir-outside`, `A-symdir` with its target `A-symdir-outside`) and the bundle-identity pair, plus
the shard-stem vectors. It does not build this fork.

**Fork = upstream revision + `sui-prover/patches/*.patch`, applied in order.** `sui-prover/build-fork.sh <work> <lean-bin>`
clones the revision, checks the archive hash, applies the patches with `git apply --index`, builds with
`cargo build --release --locked -p sui-prover`, installs the patched Lean bundle (lemmas, vendored batteries/aesop/lean-auto,
olean seed) the way the Homebrew formula does, and writes a wrapper `bin/sui-prover-essey`. The binary embeds its bundle
(`crates/sui-prover/build.rs`, `include_bytes!` over `crates/lean-pipeline/lemmas`), so `--audit-proofs` accepts the fork's
own bundle and rejects any other.

**Why patches, not vendoring or a submodule (measured 2026-12-14):** the source at the revision is 2,402 files, 19.3 MB
(`git archive | wc -c`), 4.1 MB gzip -9. Vendoring adds 2,402 files of someone else's code to every diff and review here
for no gain in integrity, since the commit hash and the archive sha256 already pin the bytes. A submodule pins the same
commit but needs `--recursive` clones in every worktree and the burst/sync tooling, which copies only the worktree. The
patches are the only Essey-authored part; each is written for upstream (message, tests) and applies to the revision with
`git apply`. They are not sent upstream: contacting Asymptotic is the owner's call.

**Licence (read at the revision):** there is no top-level `LICENSE` file (`git ls-tree -r --name-only d4a6a9ed | grep -i
licen` lists only `vendor/{aesop,batteries,lean-auto}/LICENSE`). The licence is declared as `Apache-2.0`: `Cargo.toml`
`[workspace.package] license = "Apache-2.0"` (file sha256 `aa3f5a99cbb1f648f780b9187ab91e1f28a0ea98c3e78fae99cd3a75565ad9cf`),
every crate's `Cargo.toml` (`license = "Apache-2.0"` or `license.workspace = true`), 83 source files carrying
`SPDX-License-Identifier: Apache-2.0`, and the Homebrew formula `license "Apache-2.0"`. The three vendored Lean libraries
ship the Apache License 2.0 text (each `LICENSE` sha256 `c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4`).
Apache-2.0 permits modification and redistribution with notice; the patches keep upstream headers and add none of their
own. The missing top-level licence text is worth raising with Asymptotic if the owner contacts them.

| Patch | Fixes | Tests (in the patch) |
|---|---|---|
| `0001-lean-suffix-package-roots-spelled-like-lean-keywords` | generated lakefile `lean_lib seal where` (Seal's package name is a Lean keyword); the same clash in identifiers (`Membership.seal` field, a `repeat` test helper) | unit: roots, identifier escaping of every token; lake: keyword list = token table, every suffixed root builds, unsuffixed `seal` is rejected |
| `0002-lean-model-groth16-wrappers-verification-opaque` | `Unknown identifier _root_.Groth16.bn254` and the four other wrappers; the accept-anything `verify_groth16_proof_internal` model; the opaques are `noncomputable` so compiled code (`native_decide`) cannot evaluate them | lake: neither `decide` nor `native_decide` (`= true`, `= false`) decides a verification; axiom footprint is the one named axiom; input length checks |
| `0003-lean-model-poseidon-bn254` | `Unknown identifier _root_.Poseidon.poseidon_bn254`; the byte-fold `poseidon_bn254_internal` model. The permutation and constants live in `Prelude/` (always imported), which keeps upstream's `every_lemma_file_is_reachable` test green | lake: Poseidon vectors from Sui's native function |
| `0004-lean-model-container-lengths-without-axioms` | `MoveVector.list_length_bounded_pred`, `MoveVector.findIdx_bounded`, `MoveString.string_length_bounded`: each is false for a `List` longer than `2^64`, and the first proves `False`. Lengths and found indices are reduced modulo `2^64`; lemmas that need the exact length take it as a hypothesis | source scan that the bundle declares none of the three axioms; lake: `MoveVector.length` on a concrete list, and the length/index facts' footprints name no length axiom. `length_models_axiom_free`: 2 passed on the 0001–0007 tree (2026-12-16, `TRUST-LEDGER.md`) |
| `0005-lean-model-hash-natives-as-the-vm-computes` | `sui::hash::{keccak256,blake2b256}` and `std::hash::{sha2_256,sha3_256}` were seeded byte folds. `Prelude.HashImpl` is Keccak-256, SHA3-256, SHA-256 and unkeyed BLAKE2b-256. `keccak256` of the stork test-fixture marker key still returns the fixture's EVM address | lake: 56 outputs of the four natives, plus the tornado zero leaf |
| `0006-lean-model-bls12381-g2-from-bytes-opaque` | `Unknown identifier _root_.Bls12381.g2_from_bytes` in Seal `bf_hmac_encryption` (generated lines 192 and 497). `noncomputable opaque g2_from_bytes : List (BoundedNat (2^8)) → Group_ops.Element G2`, no axiom | loan package renders |
| `0007-lean-model-bls12381-verify-and-g1-opaque` | `bls12381_min_pk_verify` / `bls12381_min_sig_verify` returned `true` for any non-empty input and the G1 helpers were transparent `default`. All eight are `noncomputable opaque`, no axiom | lake: `decide`, `native_decide` and `rfl` decide no verification and equate no two G1 results; the eight constants depend on no axiom |
| `0008-lean-model-the-remaining-bls12381-natives-opaque` | `Unknown identifier _root_.Bls12381.hash_to_g1` (generated `seal_/Kdf.lean:88`) in a package that reaches Seal's `kdf`, `verify_derived_keys` or `decrypt`. The native table lists 43 `sui::bls12381` functions (`stage_02_ir_cfg/natives.rs:363-405`) and the bundle modelled nine. The other 34 are `noncomputable opaque`, no axiom, with the argument types of `bls12381.move`. The `fault_specs` render calls six of them (`hash_to_g1`, `scalar_from_bytes`, `g1_mul`, `g2_mul`, `g2_generator`, `pairing`); no render has called the other 28 | lake: every function the native table lists for `bls12381` has a model that depends on no axiom (43); `rfl`, `decide` and `native_decide` equate no two results of the new functions (14 statements); every refusal statement of the file is type-checked first. On the 0001–0007 bundle the same query fails with 34 unknown constants (2026-12-17) |
| `0009-lean-model-vector-flatten-opaque` | `Unknown identifier _root_.MoveVector.flatten` (generated `seal_/Hmac256ctr.lean:74` and `:169`), the next render error once 0008 is in: the native table lists `std::vector::flatten` and the bundle had no model (upstream lists it as a `KNOWN GAP` exemption in the unit test `renderer_callable_natives_have_lean_models`; the patch deletes that row, which the test demands once a model exists). `noncomputable opaque`, no axiom | lake: the model exists and depends on no axiom; `rfl`, `decide` and `native_decide` compute no flattened vector (3 statements, each type-checked first). On the 0001–0007 bundle `MoveVector.flatten` is an unknown constant (2026-12-17). Whole-crate test result: `TRUST-LEDGER.md` |
| `0010-lean-df-writeback-keyed-by-the-borrowed-reference` | `route_df_to_world` (`crates/lean-pipeline/src/stage_02_ir_cfg/dynamic_field_rewrite.rs`) took a `borrow_mut` writeback's key from `key_for_var`, keyed by the borrow's base var, so a function borrowing two fields of one `UID` set every writeback under the last key. `spent_imt::insert` (`move/v4/loan/sources/spent_imt.move:38`, `:47`) stopped the loan render (`stage 5 (SSA) skipping fn 774: UnboundReference { function: 774, var: "$t76" }`, 2026-12-20); with the keys bound in the other order the model would have written the leaf under the meta key silently. The key now comes from the reference var the borrow binds, the base var only when it has one key, and a writeback neither places stops the render | unit: `two_df_borrows_of_one_uid_write_back_under_their_own_keys` passes with the change and fails without it (both `set`s carry the second key, `left: [([UInt(8), UInt(128)], Var("kb")), ([UInt(8), UInt(128)], Var("kb"))]`), MEASURED 2026-12-20 on essey-leankr-1; the file's other 12 tests pass. No other render moves: on `origin/main` a0926203b (no `spent_imt`) the nine spec packages render byte-identical outputs (`diff -rq -x .lake`) with 0001-0009 and with 0001-0010 |
