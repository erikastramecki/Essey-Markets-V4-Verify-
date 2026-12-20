# Circuit inventory (P4.2, L3.0)

Source: `main` `3e196e06e827e5c794df7180c23606a1b698a71a` (`git diff 3e196e06e827e5c794df7180c23606a1b698a71a -- circuits` is empty on an internal development branch). Compiled on the
build server with circom 2.2.2 (sha256 `f3d8d1fdbc123779b80e210c909ee941d7a1e130c70365524646b48b8b0fe9d5`, checked by `build-r1cs.sh`),
`-l circuits/v3/node_modules` (circomlib 2.0.5), counts read back with `snarkjs r1cs info` (0.7.6).
O1 = `circom --r1cs` (the setting the live keys use); O0 = `build-r1cs.sh` (`--r1cs --sym --O0`, the Picus input).

| Circuit | Entry | Move verifier | Public signals | O1 constraints | O1 wires | O1 r1cs sha256 | O0 constraints | O0 r1cs sha256 |
|---|---|---|---|---|---|---|---|---|
| membership_v4 | `circuits/v4/membership/membership_v4.circom` | `move/v4/membership/sources/membership.move:294-302` | 7 inputs, **0 outputs** | 11,680 | 11,671 | `560d58417f7eaef5f25aaf77a7dfe491b175fceb9a22cf83bf59cbc83137d0af` | 26,863 | `968a2fa41e7a9c9d898fcf3e08d003cd70253a140b255edba6ffa7f79e4c55e2` |
| deposit | `circuits/v3/deposit/deposit.circom` | `move/v4/pool/sources/pool_vk.move:66` | 3 outputs | 16,391 | 15,872 | `2a76539d3529bc4d5a73569ae0a2834fdbcc94109a17ccd10ac09f6e69beae57` | 31,980 | `9446df503bacd497ebac6c61fb1db067da10619ac5836ead338dbd491fbae53f` |
| funds_read | `circuits/v3/funds_read/funds_read.circom` | `move/v4/pool/sources/funds_read_vk.move:22-23` | 4 inputs, **0 outputs** | 12,879 | 12,909 | `d88b2522d1cdb8a3538f8cd778ca3517b33f0fccb5c713bf74a235cb8e8d25e8` | 19,337 | `b7d961c4bd7ddf75dd0c21c1484d8fc867060aafd49c571bfd27164d7240c8d2` |
| js4 | `circuits/v3/joinsplit/js4.circom` | `move/v4/pool/sources/pool_vk.move:66` | 5 outputs | 44,073 | 43,599 | `0e3515cd29d10f2d6b523d03a52db85d7d23710316c98732b7a8ddb043b6d689` | 73,468 | `105a78ce33c8ae37be8224e13192a885588cd8f7593902a987d3dbf012c5890b` |
| js4c | `circuits/v4/joinsplit/js4c.circom` | `move/v4/pool/sources/pool_vk.move:66` | 5 outputs | 54,985 | 54,497 | `ab8af6bc6e514e1a547d479e24fb3f69161d7aaa573c20c6dbd8af6f0b0a0db7` | 90,575 | `771b02b45646cb7274689e554550467d7dd8c0dd44b93683d01de01bfcd0453f` |
| loan_action (P2 rebuild) | `circuits/v4/loan_action/loan_action.circom` | `move/v4/loan/sources/loan_action_vk.move:26-27` | 1 input + 6 outputs | **164,894** | **162,830** | `8c1b5f004d52a58e98ac9e6f1dc9187c4b94e486df30be85f8d5de97859ed88f` | **280,145** | `c70fe13d8e6ccd1e90540107cded73bb9cfdf3f6225df2e5cd609ae7cc93f3dc` |

Full hashes: `logs/step5/r1cs-o1.txt`, `logs/step5/r1cs.sha256` (O0, pieces and whole).

Against the spec's §1.1 table (measured at `8ec8d277ec2e9385ca51481b4550c32a799180e6`): the five O1 hashes for membership_v4, deposit, js4, js4c and the
counts all match. funds_read had no recorded hash; it is recorded here. **loan_action changed** in WAVE-P2 (`793fd42ce9cb88d805d8631105b4f0684827a3c3`,
`9629da645f93b6977f0fd1befa77f152605889c4`): 164,894 O1 constraints (was 153,814), 280,145 O0 (was 263,612). 164,894 + 7 public + 1 = 164,902 still
fits 2^18 (62.9 %).

**Two circuits have no public outputs.** membership_v4 and funds_read expose only public inputs. Picus's default mode
checks that the outputs are unique given the inputs, so on these two it has nothing to check and `safe` is vacuous.
See `GLUE.md` §1 for what is checked instead.
