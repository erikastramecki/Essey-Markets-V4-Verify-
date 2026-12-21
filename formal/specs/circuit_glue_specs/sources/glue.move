/// P1-3 (ARG-GLUE-2): the circuit glue theorems are Lean-only and live in `lean/Proofs/Glue*.lean`. This module gives
/// the package the Move obligation the audit and `tools/check-footprints.sh` need: the public-input width of
/// `loan_action` (8, Sui's Groth16 cap; `circuits/v4/loan_action/loan_action.circom:25`), whose Lean proof reads the
/// generated cut of that circuit.
module essey_v4_circuit_glue_specs::glue;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

public fun loan_action_public_inputs(): u64 { 8 }

#[mode(spec), ext(spec(prove, target = essey_v4_circuit_glue_specs::glue::loan_action_public_inputs))]
fun loan_action_public_inputs_spec(): u64 {
    let out = loan_action_public_inputs();
    ensures(out == 8);
    out
}
