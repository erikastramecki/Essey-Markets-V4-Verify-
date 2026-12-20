-- sui-lean:proof-source v1
import essey_v4_seal_specs.Key_ids

-- sui-lean:obligation-fingerprint v1 name=keeper_key_id_asserts_correct sha256=56541b18a4129bf971dbf41b608d5b6db7a135b704b35827cd0ba8e1fd728690
namespace essey_v4_seal_specs.Key_ids_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem keeper_key_id_asserts_correct (leaf : BoundedNat (2^256)) (world : World) : essey_v4_seal_specs.Key_ids.keeper_key_id_asserts_correct leaf world :=
  by
    unfold essey_v4_seal_specs.Key_ids.keeper_key_id_asserts_correct
    have h : _root_.essey_v4.Outer.keeper_key_id.aborts leaf world = .NoAbort := rfl
    rw [h]

end essey_v4_seal_specs.Key_ids_Proofs
export essey_v4_seal_specs.Key_ids_Proofs (keeper_key_id_asserts_correct)

