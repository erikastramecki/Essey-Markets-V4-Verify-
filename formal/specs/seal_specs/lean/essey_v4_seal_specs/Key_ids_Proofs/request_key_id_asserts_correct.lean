-- sui-lean:proof-source v1
import essey_v4_seal_specs.Key_ids

-- sui-lean:obligation-fingerprint v1 name=request_key_id_asserts_correct sha256=36f2151378e869349e577d1ca359e2de18058909c16784aa8d20744781f961eb
namespace essey_v4_seal_specs.Key_ids_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem request_key_id_asserts_correct (leaf : BoundedNat (2^256)) (market : _root_.Object.ID) (world : World) : essey_v4_seal_specs.Key_ids.request_key_id_asserts_correct leaf market world :=
  by
    unfold essey_v4_seal_specs.Key_ids.request_key_id_asserts_correct
    have h : _root_.essey_v4.Seal_policy.request_key_id.aborts leaf market world = .NoAbort := rfl
    rw [h]

end essey_v4_seal_specs.Key_ids_Proofs
export essey_v4_seal_specs.Key_ids_Proofs (request_key_id_asserts_correct)

