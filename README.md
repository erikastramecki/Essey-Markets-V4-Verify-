# Essey Markets V4 Verify

Public verification repository: [github.com/erikastramecki/Essey-Markets-V4-Verify-](https://github.com/erikastramecki/Essey-Markets-V4-Verify-)

This repository holds the sources an engineer needs to check Essey V4 on Sui Testnet independently:

- the Move packages deployed on Sui Testnet, for `sui client verify-source`;
- the Circom circuits, with their reference models, constraint checks and mutant runners;
- the `formal/` suite: Lean 4 proofs produced through Sui Prover, the axiom-footprint ledger, the spec mutants and probes, and the Picus circuit-soundness and deletion-mutant records.

Every source file here comes from the Essey source tree at commit `747d88f9b` (Lean Wave 3, 2026-12-21). Internal planning comments were scrubbed for this public release: reviewer and owner first names, internal review-note IDs, internal branch names and build-server names are replaced with neutral engineering wording in comments, reports and recorded logs. The exact Move, Circom and Lean 4 code logic is preserved: scrubbing touched comments, documentation strings and recorded text only, apart from one consistent rename of two local test constants in `circuits/v4/test/js4c.test.mjs`. Where a scrubbed file is pinned by a recorded SHA-256, the pin was updated to the scrubbed file and `MANIFEST.md` explains the change. `MANIFEST.md` lists every file with its SHA-256 and records the leak audit. The figures below are the records in `formal/`, the same figures published on [essey.xyz/docs/verification](https://essey.xyz/docs/verification).

## Layout

| Path | Contents |
|---|---|
| `move/v4/membership` | `essey_v4_membership`: member passes (PoW membership) |
| `move/v4/pool` | `essey_v4_pool`: shielded pools, Merkle trees, nullifiers, deposits, transfers, withdrawals |
| `move/v4/loan` | `essey_v4`: private loans, `action::act_pair`, state book, Seal policy, Seal set v2, keeper key |
| `move/v3/{config,market,oracle_local,oracle_pyth}` | Local Move dependencies of the V4 packages |
| `move/v3/{loan,pool,sale,spikes,spikes_seal}` | Copied by the formal completeness gates, which build `move/v3` and `move/v4` together |
| `circuits/v4/` | `loan_action`, `joinsplit/js4c`, `membership/membership_v4`, `lib/` (including `cap.circom`), `picus/` per-template pieces, tests |
| `circuits/v3/` | Shared circuit libraries (`lib/`), `deposit`, `joinsplit/js4`, `funds_read`, reference models and the pinned `circomlib`/`snarkjs` lockfile |
| `scripts/v3/spikes/` | Crypto helpers imported by the circuit tools |
| `formal/specs/` | Ten spec packages: `smoke`, `pool_specs`, `loan_specs`, `digest_specs`, `seal_specs`, `loan_math_specs`, `fault_specs`, `price_specs`, `membership_specs`, `circuit_glue_specs` |
| `formal/tools/` | Essey fork of Sui Prover (`sui-prover/`: build script and ten patches), completeness gates, axiom-footprint checker and fixtures |
| `formal/mutants/`, `formal/probes/` | 318 spec mutants and 9 probes that the Lean audit must reject |
| `formal/circuits/` | Picus runners, deletion-mutant (`r3-*`) and planted-fault scripts, verdicts and reports |
| `formal/FORMAL-REPORT.md`, `formal/TRUST-LEDGER.md`, `formal/TOOLCHAIN.md` | Proof report, axiom footprint ledger, pinned toolchain |
| `formal/logs/`, `formal/evidence/` | Recorded run logs and the ARG-GLUE-2-SIX evidence set |
| `packages/sdk-v4/src/witness/` | SDK witness arithmetic checked against the Lean loan-arithmetic model |
| `deployments/essey-v4.testnet.json` | Testnet package IDs, object IDs and pinned circuit artifact hashes |

## Live deployment (Sui Testnet, chain ID `4c78adac`)

| Package | Verify against | Version | Source |
|---|---|---|---|
| `essey_v4_membership` | `0x355456b7ff99ee89774059202b8f9651a261dbf3116fa2d54a1b4177b4d336a3` | 1 | `move/v4/membership` |
| `essey_v4` (loan) | `0x5534f1e2873d40a81bf796f4721cadbda67a1b0471b78fd2b22232253ec5e3e5` | 4 | `move/v4/loan` |
| `essey_v4_pool` (latest upgrade) | `0x6ec5b0b584cc570369da26521a439f8b0464a5c9f5f3948ef6e130ca2d390554` | 4 | `move/v4/pool` |
| `essey_v4_pool` (ID pinned by the SDK and served by `/v4/config`) | `0xc97cbc9ab692c379df7c4069c620e670b62207d832e23f2db8de8c03aa2c1d9d` | 2 | `move/v4/pool` |

The two pool IDs are two versions of one upgrade lineage (original ID `0x4fc17c94ba29f982e298e57856d6d2b4303fd00cc1810a4a171349aaf2c647cc`). `move/v4/pool/Published.toml` records version 4. Version 2 was upgraded on 2026-12-08 and version 4 on 2026-12-11 (UTC). Verify the latest version first; verifying the SDK-pinned version shows whether the two versions share bytecode.

Toolchain recorded at publication: Sui `1.85.1` (membership), `1.86.0` (pool), `1.86.1` (loan), edition 2024, build environment `testnet`. Each package directory carries its `Move.toml`, `Move.lock` and `Published.toml`, so dependencies resolve to the pinned revisions of the Sui framework, Seal and Pyth. The oracle module is Pyth-compatible: Testnet uses stand-in feeds, and mainnet uses live Pyth feeds. Live service reads are `GET /v4/config` and `GET /v4/relayer`.

## 1. Verify the Move source against the chain

```bash
sui --version

cd move/v4/membership
sui client verify-source --build-env testnet \
  0x355456b7ff99ee89774059202b8f9651a261dbf3116fa2d54a1b4177b4d336a3

cd ../loan
sui client verify-source --build-env testnet \
  0x5534f1e2873d40a81bf796f4721cadbda67a1b0471b78fd2b22232253ec5e3e5

cd ../pool
sui client verify-source --build-env testnet \
  0x6ec5b0b584cc570369da26521a439f8b0464a5c9f5f3948ef6e130ca2d390554
sui client verify-source --build-env testnet \
  0xc97cbc9ab692c379df7c4069c620e670b62207d832e23f2db8de8c03aa2c1d9d
```

Run each command from the package directory. A match prints a successful verification for every module. If your Sui CLI reports a toolchain mismatch, install the toolchain version recorded in that package's `Published.toml` and run the command again.

Run the Move unit tests:

```bash
for p in membership pool loan; do (cd move/v4/$p && sui move test --build-env testnet); done
```

## 2. Check the circuit artifacts served to provers

The SDK pins the SHA-256 of every proving artifact it downloads. Fetch them and compare:

```bash
mkdir -p artifacts && cd artifacts
for f in loan_action membership_v4 js4c; do
  curl -sfLO "https://essey-v3-production.up.railway.app/v4/artifacts/$f.wasm"
  curl -sfLO "https://essey-v3-production.up.railway.app/v4/artifacts/$f.zkey"
done
sha256sum *.wasm *.zkey
curl -s https://essey-v3-production.up.railway.app/v4/config | python3 -m json.tool | grep -E '"(url|sha256)"'
cd ..
```

Pinned SHA-256 values (live `/v4/config`, 2026-12-20):

| Artifact | SHA-256 |
|---|---|
| `loan_action.wasm` | `de6094fe7540b447c253d438fd22cb357a0763a9e261f247491324d5b573e1b5` |
| `loan_action.zkey` | `ba16bd8dfd49b7fe515cb302612ab28750e0f550e69130334898751a59d7d145` |
| `membership_v4.wasm` | `d246e07f253d6b467e0bf15885ecc1e0fa8f104c9bcedc96d003e14c4d3ef638` |
| `membership_v4.zkey` | `cdeab2e9b8a9c7507ef2a690ec376896233c89324f6988400696f2b2e2253e8d` |
| `js4c.wasm` | `d46458e13e7d1126e13a913a02f721b8cbf096ef8e7341929d600142c5e87d69` |
| `js4c.zkey` | `d3ab6cf0577fd5bf339cc7416577967c1bcb80ed73c7f4f4c7a35a037be99117` |

All six matched their pins when this bundle was assembled. `deployments/essey-v4.testnet.json` records the `loan_action` and `membership_v4` pins as well.

To tie an artifact to its circuit, compile the circuit and compare the constraint system:

```bash
(cd circuits/v3 && npm ci)          # circomlib 2.0.5, snarkjs 0.7.6
circom --version                     # recorded toolchain: circom 2.2.2
circom circuits/v4/loan_action/loan_action.circom --r1cs --wasm --sym -l circuits/v3/node_modules -o artifacts
circom circuits/v4/joinsplit/js4c.circom          --r1cs --wasm --sym -l circuits/v3/node_modules -o artifacts
circom circuits/v4/membership/membership_v4.circom --r1cs --wasm --sym -l circuits/v3/node_modules -o artifacts
for f in loan_action js4c membership_v4; do
  cmp artifacts/$f.wasm artifacts/$f"_js/"$f.wasm && echo "$f.wasm matches the compiled circuit"
done
npx --prefix circuits/v3 snarkjs r1cs info artifacts/loan_action.r1cs
```

The compiled `.wasm` is the witness generator for that circuit, so a byte match shows the served prover artifact was built from the circuit source in this repository.

## 3. Circuit constraints and mutants

```bash
node --test circuits/v4/test/*.test.mjs
node circuits/v4/loan_action/checks.mjs
node circuits/v4/joinsplit/checks.mjs
node circuits/v4/loan_action/mutants.run.mjs      # compiles once per mutant
node circuits/v4/joinsplit/mutants.run.mjs
```

## 4. Picus soundness and deletion mutants

Pinned tools (`formal/TOOLCHAIN.md`): Picus `veridise/picus:v1.0.3`, image `sha256:06a96b4a70e707730226d639af85913e199fb6ceca1736a7bac462dd4bd703a1`; circom 2.2.2 release binary sha256 `f3d8d1fdbc123779b80e210c909ee941d7a1e130c70365524646b48b8b0fe9d5`. Picus verdicts use the cvc5 solver.

```bash
docker pull veridise/picus:v1.0.3
docker image inspect --format '{{.Id}}' veridise/picus:v1.0.3   # expect the digest above

# Compile the per-template pieces and whole circuits to R1CS (O0), recording r1cs hashes
ROOT=$PWD bash formal/circuits/build-r1cs.sh /tmp/essey-r1cs poseidon4 merkle20 joinsplitc loan_action js4c membership_v4

# Picus on one piece, default and strong mode (wall cap in seconds, memory limit)
bash formal/circuits/run-picus.sh /tmp/essey-r1cs/poseidon4/poseidon4.r1cs poseidon4 default 600 8g /tmp/essey-picus
bash formal/circuits/run-picus.sh /tmp/essey-r1cs/poseidon4/poseidon4.r1cs poseidon4 strong  600 8g /tmp/essey-picus

# Whole tiers of pieces (A: 600 s cap, B: 3600 s, cut: 1800 s), 6 containers at a time
bash formal/circuits/run-tier.sh A 6 8g /tmp/essey-r1cs /tmp/essey-picus

# Deletion mutants: list, run per circuit, rebuild the table
node formal/circuits/r3-deletions.mjs list
for m in deposit js4 js4c loan_action membership_v4 funds_read; do node formal/circuits/r3-deletions.mjs run $m; done
```

Recorded result (`formal/circuits/R3-DELETIONS.md`): 230 V4 circuit deletion mutants, 146 killed, 83 excluded as already forced by `formal/circuits/r3-implied.py`, 1 detected by the determinism check, 0 missed. Whole-circuit Picus status per circuit is recorded in `formal/circuits/UNDERCONSTRAINED.md` and `formal/FORMAL-REPORT.md`. Committed verdicts are in `formal/circuits/verdicts/`, and logs are in `formal/logs/step5/`.

## 5. Lean 4 proofs through Sui Prover

Pinned tools: Lean 4.32.2, Sui Prover 3.1.1 upstream revision `d4a6a9ede3f0334cccb265ce17034bf3e6a7f537` plus the ten patches in `formal/tools/sui-prover/patches/`. `formal/tools/sui-prover/build-fork.sh` checks the upstream archive hash before patching.

```bash
# Lean 4.32.2 on PATH, Rust/cargo, and the Sui CLI (the completeness gates build the Move packages)
bash formal/tools/sui-prover/build-fork.sh /tmp/essey-fork "$(dirname "$(command -v lean)")"

# All ten spec packages, axiom footprints, the 318 spec mutants and the 9 probes
FORK=/tmp/essey-fork SUI_BIN=$(command -v sui) bash formal/run.sh --parallel 16

# Loan arithmetic: the Lean reference model reproduces formal/vectors/loan-arith.json,
# and sdk-v4's witness arithmetic reproduces every row
bash formal/lean/loan/gen-vectors.sh --check
node --test formal/vectors/loan-arith.test.mjs
```

Recorded result (`formal/run.sh --parallel 16`, exit 0; `formal/TRUST-LEDGER.md`, `formal/FORMAL-REPORT.md`): 10 Lean 4 packages proved 233 theorems with 0 `sorry` and footprint check rc 0: smoke 1, pool 69, loan 13, digest 42, seal 29, loan_math 16, fault 17, price 24, membership 20, circuit_glue 2. All 318/318 spec mutants were rejected by Lean in a proof that closes on the true spec, and all 9/9 soundness probes were refused. The proofs rest on Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`, plus generated number constants classified `lit`.

`formal/run.sh` is a long run: the recorded full pass took several hours on an 8 vCPU / 32 GB machine. The completeness gates at its start build copies of the Move packages with the Sui CLI.

## Scope of the recorded proofs

`formal/FORMAL-REPORT.md` lists the open and partial items, and [essey.xyz/docs/verification](https://essey.xyz/docs/verification) summarizes them: exact abort sets still open, whole-circuit Picus runs that stayed open or reached their time cap, open semantic specs, Groth16 verification modelled as `noncomputable opaque` in Lean, and collision resistance of Poseidon and the hash natives taken as a hypothesis where a proof needs it.

## Proving setup

The V4 proving keys on Testnet come from a single-party setup. The loan package and the membership package report this on chain: `setup_test_only()` returns `true` (`move/v4/loan/sources/loan_action_vk.move`, `move/v4/membership/sources/membership.move`).

The mainnet multi-party Groth16 ceremony is planned with Sui ecosystem participants. Mainnet proving keys will come from that ceremony.

## License

Apache-2.0, the license of the published `@esseyonsui/*` npm packages. See `LICENSE`.
