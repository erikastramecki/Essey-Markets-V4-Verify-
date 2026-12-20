-- sui-lean:proof-source v1
import essey_v4_seal_specs.Seal_set

-- sui-lean:obligation-fingerprint v1 name=v1_public_keys_asserts_correct sha256=9c77f4260f88c0b09cf7607cabdefd979adda6d2893c5a5f278482407aeb7fb0
namespace essey_v4_seal_specs.Seal_set_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem v1_public_keys_asserts_correct : essey_v4_seal_specs.Seal_set.v1_public_keys_asserts_correct :=
  by
    unfold essey_v4_seal_specs.Seal_set.v1_public_keys_asserts_correct
    have h : _root_.essey_v3_config.Seal_servers.public_keys.aborts = .NoAbort := rfl
    simp [h]

end essey_v4_seal_specs.Seal_set_Proofs
export essey_v4_seal_specs.Seal_set_Proofs (v1_public_keys_asserts_correct)

