-- sui-lean:proof-source v1
import essey_v4_circuit_glue_specs.Glue

-- sui-lean:obligation-fingerprint v1 name=loan_action_public_inputs_correct sha256=fc4450b375eb8f02cb98210cedbc19125d99de92a6cbe2fa750f80be344e790b
namespace essey_v4_circuit_glue_specs.Glue_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem loan_action_public_inputs_correct : essey_v4_circuit_glue_specs.Glue.loan_action_public_inputs_correct :=
  by
  unfold essey_v4_circuit_glue_specs.Glue.loan_action_public_inputs_correct
    essey_v4_circuit_glue_specs.Glue.loan_action_public_inputs_spec.ensures
    essey_v4_circuit_glue_specs.Glue.loan_action_public_inputs
  simp [BoundedNat.eq]

end essey_v4_circuit_glue_specs.Glue_Proofs
export essey_v4_circuit_glue_specs.Glue_Proofs (loan_action_public_inputs_correct)

