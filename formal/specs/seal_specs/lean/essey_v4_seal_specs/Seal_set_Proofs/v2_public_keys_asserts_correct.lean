-- sui-lean:proof-source v1
import essey_v4_seal_specs.Seal_set

-- sui-lean:obligation-fingerprint v1 name=v2_public_keys_asserts_correct sha256=9de970b91b2eb74d03b83f041965c46e61bd9e2abbd7a53a704676ebe7151a6d
namespace essey_v4_seal_specs.Seal_set_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem v2_public_keys_asserts_correct : essey_v4_seal_specs.Seal_set.v2_public_keys_asserts_correct :=
  by
    unfold essey_v4_seal_specs.Seal_set.v2_public_keys_asserts_correct
    have h : _root_.essey_v4.Seal_set_v2.public_keys.aborts = .NoAbort := rfl
    simp [h]

end essey_v4_seal_specs.Seal_set_Proofs
export essey_v4_seal_specs.Seal_set_Proofs (v2_public_keys_asserts_correct)

