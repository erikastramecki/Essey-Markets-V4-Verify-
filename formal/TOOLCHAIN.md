# P4 toolchain (Step 0, measured 2026-12-14)

Build server (8 vCPU / 32 GB / 240 GB, Ubuntu 24.04.5), created
2026-12-14T19:37:45Z. A larger dedicated type was refused (`dedicated_core_limit`). Sources on the
server: `git archive 3e196e06e827e5c794df7180c23606a1b698a71a` (sha256 of the tar `c4a93b6d…1035`; the full tar hash is not in the committed logs) plus this branch's `formal/` and the two
`#[test_only]` accessors in `move/v4/pool/sources/pool.move`. Logs: `formal/logs/step0/`.

## Pinned versions (each with the command that printed it)

| Tool | Version / hash | Command | Log |
|---|---|---|---|
| Homebrew | 7.0.21 | `brew --version` | `brew.version` |
| Tap `asymptotic-code/homebrew-sui-prover` | commit `6c4a3cbb1ef2d1dcbd914e61aef122bff0fae622`; `Formula/sui-prover.rb` sha256 `4e85fde313eb63a8023c9b15d94b718af987d0c2dd5c2daafb1d3407700fbbb4` | `git -C $(brew --repository asymptotic-code/sui-prover) rev-parse HEAD`; `sha256sum …/Formula/sui-prover.rb` | `prover-versions.log` (rerun inline, see report) |
| sui-prover | `sui-prover 3.1.1` (formula `version "3.1.1"`, source revision `d4a6a9ede3f0334cccb265ce17034bf3e6a7f537`, x86_64_linux bottle sha256 `46ac9180…a2267`) | `sui-prover --version`; `brew info asymptotic-code/sui-prover/sui-prover` | `prover-versions.log`, `brew-sui-prover.log` |
| sui-prover `--help` | saved verbatim | `sui-prover --help` | `sui-prover-help.txt` |
| Lean | `Lean (version 4.32.2, x86_64-unknown-linux-gnu, commit f3b06c705e6c85f5314019d5d3baab0fec5b580c, Release)`; the formula's resource `lean-4.32.2-linux.tar.zst` sha256 `5f2069e6f5db73780f374ccb49ce8ea649aa20a0cebf0116816744c999ce72aa` | `$(brew --prefix sui-prover)/libexec/lean/bin/lean --version` | report |
| elan | not installed: the formula ships Lean 4.32.2 in its keg and the `sui-prover` wrapper puts `libexec/lean/bin` (lean, lake) first on `PATH`; `command -v elan lake lean` outside the wrapper finds none | `cat $(command -v sui-prover)` | report |
| Boogie / Z3 / .NET | Boogie from `asymptotic-code/boogie` rev `b104805d…b171` (formula); `Z3 version 5.5.0 - 64 bit`; dotnet@8 8.0.134 | `z3 --version`; formula | `brew-sui-prover.log` |
| Prover Move libraries (fetched by the prover at run time) | `asymptotic-code/sui-prover` `main` = `d4a6a9ede3f0334cccb265ce17034bf3e6a7f537`; `asymptotic-code/sui` `next` = `a30b3efcfaa333241c1864581753128eedc5dbf1` | `git -C ~/.move/<clone> rev-parse HEAD` | `prover-git-deps.txt` |
| Sui CLI | not needed by the prover (it compiles through its own `asymptotic-code/sui` fork). The development server: `sui 1.86.0-dea419e6261a` (used here only for `sui move build/test`) | `sui --version` | report |
| circom | `circom compiler 2.2.2`, release binary `circom-linux-amd64` sha256 `f3d8d1fdbc123779b80e210c909ee941d7a1e130c70365524646b48b8b0fe9d5: OK` | `sha256sum -c`; `circom --version` | `circom.sha.check`, `circom.version` |
| node | `v22.23.5` (`node-v22.23.5-linux-x64.tar.xz: OK` against nodejs.org SHASUMS256) | `node --version` | `node.version`, `node.sha.check` |
| snarkjs | `snarkjs@0.7.6` (`circuits/v3` `npm ci`) | `./node_modules/.bin/snarkjs --version` | `snarkjs.version` |
| circomlib | `2.0.5` | `node -p 'require("./node_modules/circomlib/package.json").version'` | `circomlib.version` |
| docker | `Docker version 29.1.3, build 29.1.3-0ubuntu3~24.04.2` | `docker --version` | `docker.version` |
| Picus | `veridise/picus:v1.0.3`, image `sha256:06a96b4a70e707730226d639af85913e199fb6ceca1736a7bac462dd4bd703a1` (repo digest the same) | `docker image inspect` | `picus.image` |

**Pinning rule for later steps.** The prover's Move libraries come from git branches (`main`, `next`), and a plain
run re-fetches them. Every run after this one passes `--skip-fetch-latest-git-deps`, and the clone heads above are
re-checked before a result is recorded. `formal/run.sh` checks the version and both heads, then runs the Boogie
packages that build (`smoke`, `pool_specs`): both "Verification successful" (`run-sh.log`).

**Side effect to keep off the branch.** Running the prover inside an implementation package (U-T, `move/v4/pool`)
rewrites that package's `Move.lock` with the prover's dependencies; afterwards every spec package that depends on it
fails with "conflicting versions of package essey_v3_config". Restore the lock from git after any such run (done on
the server); never stage it.

## Smoke checks (P4.1.0)

| # | Command (on the server, user `prover`) | Result | Evidence |
|---|---|---|---|
| U-1 | `sui-prover --backend lean --generate-only` in `formal/specs/smoke` | **FAIL (tool).** Lean render stops before any theorem: the generated lakefile line 99 is `lean_lib seal where`, and `seal` is a Lean keyword: `invalid namespace …`, `unexpected token 'where'; expected identifier`. The Seal package (`MystenLabs/seal` `move/seal/Move.toml`, `name = "seal"`) is a dependency of `essey_v4`, so every package that depends on the loan package fails the same way. 23 s, 0.84 GB. | `U1-generate.log`, `U1-generated-lakefile.lean` |
| U-1 (Boogie, same spec) | `sui-prover` (default backend) in `formal/specs/smoke`, with the two loop invariants in `floor_smoke.move` | **PASS (Boogie, not the Lean gate).** `heartbeat_floor` aborts exactly when `k ∉ {1,4,8}`: `heartbeat_floor_spec_Check`, `_Assume`, `_SpecNoAbortCheck` all ✅. Without the invariants Boogie gives a spurious counterexample (`U3-smoke-boogie.log`). Mutant `asserts(k == 1 || k == 4)` is rejected (❌ `_Assume`). | `U6-smoke-boogie.log`, `U6-mutant-smoke-boogie.log` |
| U-1 (diagnostic) | `--backend lean --audit-proofs` on a verbatim copy of `heartbeat_floor` in a scratch package with no dependencies (not staged) | The Lean project builds (deps build 26.8 s, audit 31.9 s, wall 47 s, 3.6 GB) and yields one obligation, `heartbeat_floor_asserts_correct`, reported `1 sorry`: the proof file has to be written by hand (backend design: `lean/<Pkg>/<Module>_Proofs/<obligation>.lean`). Not written in Step 0. | `U1-diag-floor-copy-lean-audit.log` |
| U-3 pool | `sui-prover --path formal/specs/pool_specs` (Boogie) | **PASS.** Builds against `essey_v4_pool`; all three specs verify (wall 10.8 s, 0.34 GB). | `U3-pool-boogie.log` |
| U-3 pool (Lean) | `sui-prover --backend lean --generate-only` in `pool_specs` | **FAIL (tool).** `Unknown identifier _root_.Poseidon.poseidon_bn254` in `essey_v4_pool/Merkle_tree.lean`: sui-prover 3.1.1 classifies `sui::poseidon::poseidon_bn254` as a native but its bundle models only `poseidon_bn254_internal` (`lemmas/natives/Sui/PoseidonNatives.lean`). An opaque Move spec for `poseidon_bn254` or for `merkle_tree::hash_pair` does not help (the body is still rendered). Without the Merkle spec the package renders (`U4-diag-pool-no-merkle-lean.log`, 26.5 s). | `U3-pool-generate.log`, `U6-diag-hash_pair-opaque-spec.log` |
| U-3 pool (Lean, overlay) | same, with `SUI_LEAN_LEMMAS_DIR` = a copy of the bundle plus `poseidon-overlay.lean` (an `opaque` value, the framework's three abort checks) | Renders (28.6 s, 3.6 GB), but `--audit-proofs` refuses the bundle: `the Lean model bundle does not match the running sui-prover binary … mismatched (1): natives/Sui/PoseidonNatives.lean`. The overlay is therefore not usable for audited proofs. | `U3-pool-generate-overlay.log`, `U3-pool-audit.log`, `poseidon-overlay.lean` |
| U-3 loan | `sui-prover --path formal/specs/loan_specs` (Boogie) | **FAIL (tool).** Move compiles with the Pyth/Seal git deps (warnings only: `Found explicit Sui dependencies in PythProCompatible`, `WormholeSimpleMajority`), then Boogie rejects the generated file: `use of undeclared function: $2_address_to_u256$pure` (twice, from `action::act`). Under Lean the `seal` keyword failure of U-1 applies. Renaming Seal through an `override` dependency in the spec package does not work (`duplicate declaration … module seal::…`). | `U3-loan_specs-boogie.log`, `U3-diag-seal-rename-override.log` |
| U-4 Table | `mark_spent` spec (`nullifiers.move`) | **PASS** Boogie; **translates** to Lean (`U4-diag-pool-no-merkle-lean.log`, rc 0). Mutant `ensures(n0 == n1)` rejected. | `U3-pool-boogie.log`, `U4-mutant-pool-boogie.log` |
| U-4 Balance | `pay` spec (`conservation.move`; declares the two `transfer_spec` ghosts `transfer_impl` uses) | **PASS** Boogie; **translates** to Lean. Mutant `… .sub(1)` rejected. | same |
| U-4 dynamic_field | `state_book::apply` spec (`loan_specs/sources/book.move`) | **BLOCKED** by U-3 loan (Lean `seal`, Boogie `address_to_u256`); the Move side compiles. | `U3-loan_specs-boogie.log` |
| U-5 | `act` spec through the public wrapper (`loan_specs/sources/action.move`) | **BLOCKED** by U-3 loan; the spec compiles. `fault_liquidate` (the second wrapper the table names) is a bare `abort E_FAULT_MOVED` at this commit (`move/v4/loan/sources/action.move` `fault_liquidate`), so `act` alone carries U-5. | `U3-loan_specs-boogie.log` |
| U-6 loops | `heartbeat_floor` (two `while`, external `loop_inv` label 0 and 1) and `merkle_tree::insert_pair` | Boogie **PASS** for both. Lean: `heartbeat_floor` blocked by `seal` (U-1); `insert_pair` blocked by the missing Poseidon model (U-3 pool). Lean elaboration time measured only on the dependency-free copy (deps build 26.8 s). Mutant `next_index + 1` rejected. | `U6-smoke-boogie.log`, `U3-pool-boogie.log` |
| U-T | `sui-prover --backend lean --test` in `move/v4/pool` | **FAIL (tool).** Render stops: `Unknown identifier` for `_root_.Groth16.bn254` (10), `prepare_verifying_key` (6), `public_proof_inputs_from_bytes` (4), `proof_points_from_bytes` (4), `verify_groth16_proof` (4), `_root_.Poseidon.poseidon_bn254` (2). 60 s. With the Poseidon overlay and `--test-filter merkle_tree_tests`: 3 tests run, 1 PASS, 2 FAIL (`the_zero_leaf_matches_the_v2_tornado_constant`, `the_root_ring_forgets_the_oldest_after_thirty_inserts`): an opaque hash evaluates to one default value, so it can never match a real Poseidon constant or keep roots distinct. 129 `#[test]`s in `move/v4/pool/tests`. | `UT-pool-pinned.log`, `UT-pool-merkle-overlay.log` |

## Circuit tools smoke (server)
`circom <piece>.circom --r1cs --sym --O0 -l ../../v3/node_modules` then
`run-picus --solver cvc5 --timeout 5000` in `veridise/picus:v1.0.3` (`--memory=4g`), as `circuits/v4/picus/run-pieces.sh`:
`poseidon1` (r1cs sha256 `513840ae3a8cfdf461d4a7e8f3796a7296f584e39333c610e27d969282fa0a98`) "The circuit is properly constrained", 1 s; `iszero` (`62747d89ea5867a9f9a6adf8e194f6987144f53cfda01b1bfd621a29c8b72a99`) "The circuit is
properly constrained", 2 s. Logs `picus-smoke*.log`. The ptau hash check (§0.2) runs at the first ptau use (Step 6).

## Accessors (`#[test_only]`, `#[ext(pure)]`) and the published bytecode
`balance_value_for_spec`, `is_spent_for_spec` added to `move/v4/pool/sources/pool.move` (the two U-4 needs; the other
four P4.1.1 accessors come with Steps 1–3). `sui move build` of `move/v4/pool` at `3e196e06e` and with the accessors:
`pool.mv` `de6d65a6f0aee3dd`, `merkle_tree.mv` `51782126b318556f`, `pool_vk.mv` `00effcf4e5dd2216`,
`funds_read_vk.mv` `e89dc38c8671daf5` (sha256 prefixes), identical. `sui move test` in `move/v4/pool`:
`Test result: OK. Total tests: 367; passed: 367; failed: 0`.

## The Essey fork of sui-prover (P4-LEAN, 2026-12-15)

Source and licence: `tools/README.md`. Built on the build server as user `prover`, logs under `/home/prover/p4lean/`.

| Item | Value | How measured |
|---|---|---|
| Rust | `cargo 1.100.1 (3acc79c0c 2026-11-05) (Homebrew)`, `rustc 1.100.1 (20ddd0171 2026-11-25) (Homebrew)` (`brew install rust`) | `cargo --version`, `rustc --version` |
| Build command | `tools/sui-prover/build-fork.sh <work> <lean-bin>` = clone d4a6a9ed, check archive sha256, `git apply --index patches/*.patch`, `cargo build --release --locked -p sui-prover`, install bundle + vendored Lean libs, `--build-olean-seed` | script; `FORK_LIB_PATH=/home/linuxbrew/.linuxbrew/lib` on this server, because the binary links Homebrew `openssl@4` 4.1.1 (`libssl.so.4`), which the loader does not find by default |
| Lean | 4.32.2 from the 3.1.1 keg (the same toolchain the bundle pins) | `lean --version` |
| Unpatched upstream build | rc 0, 14 min 51 s wall (clean, `-j 6`, nice 10, Picus load ~10), max RSS 1.86 GB; sha256 `f8c60dc8054ff0b83f58bbd6eb98d6dc0703282533b4df2b4b4625010389f93a` (the Homebrew bottle's binary is `7e96201f…729d`: different compiler) | `/usr/bin/time -v`, `sha256sum` (`build-base.log`) |
| **Fork binary (patches 0001-0003 as staged, review r1 fixes)** | sha256 **`e0bafc1ef30f74d5da9c39de8ca810235fcc1fe6b4343cc30b5bda8be8de2415`**: `build-fork.sh` from a fresh GitHub clone in `~/p4lean/r2` (clean build 14 min 41 s, then rebuilt in place after the `noncomputable` change, 1 min 55 s); olean seed rebuilt | `r2-build.log`, `jobr3.log` |
| Patch sha256 | 0001 `43307f37c6cf7aea…`, 0002 `ce28ada724e79e52…`, 0003 `ec7eb8dcadef120c…` (full hashes: `sha256sum formal/tools/sui-prover/patches/*`) | `sha256sum` |
| Reproducibility | `build-fork.sh` from a fresh clone (GitHub) rebuilt an earlier revision of the same series in a different directory: rc 0, 36 min 52 s at nice 15 under load. Same sources built in `~/p4lean/sui-prover` gave `50b86b44…11fb`, in `~/p4lean/repro/src` `9a8d4ce3…7dc8`: the procedure reproduces, the bytes do not (build paths are embedded; `--remap-path-prefix` is the usual fix, not tried). Record the hash of the binary you audit with. | `repro.log` |
| Bundle check | `--audit-proofs` with the fork reads `/home/prover/p4lean/fork/share/sui-lean/lemmas` and accepts it (it compares the bundle with the binary's embedded copy); the generated `Sui/Groth16Natives.lean` is byte-identical to the fork bundle's (`cmp`) | `final-pool_specs.log` |
| Patch tests (r1 fixes, `~/p4lean/r2/src`) | `cargo test --release -p lean-pipeline --no-fail-fast` (lib + every integration test): **1906 passed, 1 failed**. The failure is the flaky upstream unit test `render::generation_cache::tests::an_overlay_entry_that_left_and_came_back_is_not_the_one_that_was_keyed` (`generation_cache.rs:1073`): run alone 5 times it went ok, FAIL, ok, FAIL, FAIL. No patch touches `generation_cache.rs` (`git diff --stat` of the series); whether it is equally flaky on unpatched upstream is UNVERIFIED. Includes `groth16_native_model` 4/4 (`native_decide` refused on `= true` and `= false`), `lean_keyword_package_roots` 3/3, `poseidon_native_model` 1/1, `lemma_companion_conformance` (all lemma files reachable). `cargo test --release -p sui-prover --lib lean::` (needs `LD_LIBRARY_PATH` for openssl@4): 132 passed, 0 failed | `r3-tests.log`, `r3-sp-tests.log`, `jobr3.log` |

Smoke checks re-run with the fork:

| # | Result | Evidence |
|---|---|---|
| U-1 | **PASS** for the tool: the smoke project (550 Lean modules incl. Seal as `seal_`) builds; `--audit-proofs --audit-clean-room` reports `heartbeat_floor_asserts_correct` proven, 0 sorry. `formal/tools/check-footprints.sh` refuses it (footprint names `MoveVector.list_length_bounded_pred`), so `formal/run.sh` exits 1 until the length-axiom fix lands | `r5-run.log`, `r6-run.log` |
| U-3 pool (Lean) | **PASS**: clean room `3 proven, 4 trusted, 0 sorry, 0 suspicious`; footprint check: 3 proofs, every axiom counted | `r5-run.log`, `r6-run.log` |
| Mutants (`formal/run.sh`) | all 4 **rejected by Lean** at a proof line (the oracle now requires `error: ../lean/…_Proofs/….lean:L:C:` that is not an import failure; each audit log kept under `LOG_DIR`) | `r6-run.log`, `r6-logs/` |
| Probes (`formal/probes/`, review r1/r2 attacks) | all 4 refused: `native-decide-forged-literal` and `native-decide-literal-in-proof-namespace` (audit rc 0 = reported proven, footprint rc 1: the synthetic is declared in the proof module), `native-decide-on-groth16` (audit rc 1: Lean build error), `forged-groth16-axiom` (audit rc 1: `suspicious`) | `r6-run.log` |
| Prover dependency pins | `run.sh` accepts an absent `~/.move` clone before the first audit (the prover fetches it) and requires both clones at their pins after the audits (`check_deps`, `allow_absent=no`); it passed (no `prover dep` line) | `r6-run.log` |
| `run.sh` end to end (r2 fork) | exit 1, only because `smoke`'s proof rests on `MoveVector.list_length_bounded_pred` (refused by the footprint check); 1,314 s | `r6-run.log` |
| Review probe `pool_specs_ndx` (a proof using `native_decide` on `verify_groth16_proof_internal … = false`) | now **fails the Lean build**: "Tactic `native_decide` failed … depends on 'Groth16.verify_groth16_proof_internal', which is 'noncomputable'" (with the plain opaque it audited as `3 proven`) | `r3-ndx.log` |
| U-T pool | **Renders and runs** (Step 0: render failed). With the plain-opaque 0002 (first checkpoint): `passed: 308; failed: 59`, 9 of them `E_BAD_PROOF` 41_005 because verification returned the opaque's default `false`. With the `noncomputable` Groth16 opaques (review r1 fix): `Test result: FAILED. Total tests: 367; passed: 107; failed: 260` (509 s); **248 of the 260 are `INFRA` `lean.dependsOnNoncomputable`**: every test whose code reaches `pool::verify` can no longer be compiled, by design of that fix, and 12 are `FAIL`. So `--test` no longer exercises the proof-checking paths at all. Restoring them needs a test-only executable verification model kept out of the proof environment (queued, not designed). `the_zero_leaf_matches_the_v2_tornado_constant` additionally needs a real `keccak256` (queued fork patch) | `final-ut.log`, `r6-ut.log` |

Side effect, again: `--test` inside `move/v4/pool` rewrites its `Move.lock`, after which the smoke package fails with
"conflicting versions of package essey_v3_config"; restored from the pre-run copy on the server (`cmp` equal to the
Step 0 copy). Never staged.

### Patches 0001-0010 (keeper read, 2026-12-20)

The combined rerun (FORMAL-REPORT, "Combined bundle rerun") ran on the same build server resized to 32 cores and
128 GB at 02:30Z (`change_server_type` action, `recorded evidence/server-change-type.json`).

`build-fork.sh /home/prover/leankr/forkB <lean-bin>` with patches 0001-0010 on the build server, as root with `FORK_LIB_PATH=/home/linuxbrew/.linuxbrew/lib`: `build rc=0`, wall 15 min 38 s, binary
sha256 `81edb85d1d37ba0e53842bde8530b65caa69bd26a6de3b1ae28d08380bf07ce9` (`/home/prover/leankr/buildB.log`). The
development audits and the IMT mutant run used `/home/prover/leankr/fork`: patches 0001-0009 by `build-fork.sh`, then the
0010 source change without its unit test rebuilt in place, sha256 `7909675990b9e25b…`.

## Step 5 (P4.2) additions, same server

| Tool | Version / hash | How | Log |
|---|---|---|---|
| Picus | as above; `formal/circuits/run-picus.sh` refuses any image whose id is not `sha256:06a96b4a70e707730226d639af85913e199fb6ceca1736a7bac462dd4bd703a1` | `docker image inspect` | `logs/step5/picus/` |
| circom | as above; `formal/circuits/build-r1cs.sh` refuses a binary whose sha256 is not `f3d8d1fdbc123779b80e210c909ee941d7a1e130c70365524646b48b8b0fe9d5` | `sha256sum` | `logs/step5/r1cs-o0.sha256` |
| circomspect | `0.9.0`, binary sha256 `3e4807c0ad9cd0de59b0eacfc312bdc2ca9e03e54f2043461954496dac10ff22` | `cargo install circomspect --version 0.9.0 --locked` with rustc/cargo 1.100.1 (rustup minimal profile) | `logs/step5/lint/circomspect.sha256` |

Picus with `--solver z3` gave a false `safe` on this server (`circuits/GLUE.md` §4a); only cvc5 verdicts are used.

Picus keeps one `.smt2` file per solver query under `/var/tmp/picus*/` until the run ends. The five whole-circuit runs
wrote about 56 GB an hour and had used 155 of 225 GB by 23:51Z on Dec 14. Query files older than 10 minutes are now
deleted inside running containers: by a root cron on the server (`*/5 * * * * /root/p5/smt-janitor.sh`) for the runs
started before the fix, and by `circuits/run-picus.sh` itself (every 300 s) for later runs.
