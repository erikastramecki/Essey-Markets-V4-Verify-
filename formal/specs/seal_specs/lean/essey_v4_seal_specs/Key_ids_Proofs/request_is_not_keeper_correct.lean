-- sui-lean:proof-source v1
import essey_v4_seal_specs.Key_ids
import Proofs.KeyIds

-- sui-lean:obligation-fingerprint v1 name=request_is_not_keeper_correct sha256=48a912c18886a35e33c9f81afdc73c5ec11976107f5ad3ffa3e0adf7aa65482b
namespace essey_v4_seal_specs.Key_ids_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem request_is_not_keeper_correct (leaf : BoundedNat (2^256)) (market : _root_.Object.ID) (leaf2 : BoundedNat (2^256)) : essey_v4_seal_specs.Key_ids.request_is_not_keeper_correct leaf market leaf2 :=
  by
    unfold essey_v4_seal_specs.Key_ids.request_is_not_keeper_correct essey_v4_seal_specs.Key_ids.request_is_not_keeper_spec.ensures
    simpa [bne_iff_ne] using _root_.Proofs.KeyIds.request_ne_keeper leaf leaf2 market

end essey_v4_seal_specs.Key_ids_Proofs
export essey_v4_seal_specs.Key_ids_Proofs (request_is_not_keeper_correct)

