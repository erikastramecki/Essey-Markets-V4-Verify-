# Membership v3 (B08, kind 30)

TESTNET-DEV single-party. NOT A CEREMONY. NOT FOR VALUE.

The circuit is `membership.circom`. Move is `privacy_v3::membership` in `move/v3/pool`. The pool package, which includes membership, is published on testnet (`deployments/essey-v3.testnet.json:8`, `move/v3/pool/Published.toml:3`).

Public inputs, in order: `tag`, `ctx`, `expiry`, `epoch`, `issuerAx`, `issuerAy`, `nonce`.

Measured with circom 2.2.2 and snarkjs 0.7.6 (`snarkjs r1cs info`):

| | |
|---|---|
| Constraints | 11,650 (9,262 non-linear + 2,388 linear) |
| Public inputs | 7 |
| Private inputs | 11 |
| Wires | 11,638 |

Seven public inputs is under Sui's Groth16 cap of 8. `circomspect` 0.9.0 reports no issues on `Membership`, including zero findings of `Inputs to LessThan need to be constrained`.

The powers-of-tau file and the zkey are not in git. `verification_key.json` and the Move `VK` constant are the TEST-ONLY dev key from one local phase 2. Regenerating the key changes those bytes in this tree, not the VK in the pool package already published at `deployments/essey-v3.testnet.json:8`.

```sh
# from circuits/v3, after a local power-14 pot and groth16 setup
node --test membership/tools/negatives.mjs
B08_ZKEY=/path/to/membership.zkey node membership/tools/prove-fixtures.mjs
sui move test --build-env testnet --path ../../move/v3/pool
python3 -I membership/tools/gate1.py
python3 -I membership/tools/gate3.py
```
