-- sui-lean:proof-source v1
import essey_v4_seal_specs.Seal_set

-- sui-lean:obligation-fingerprint v1 name=set_keys_correct sha256=e470287ae60429bc4be2a8fcf7853b72095a2b40f58add4d92a61b97e1b724e0
namespace essey_v4_seal_specs.Seal_set_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem set_keys_correct (set : BoundedNat (2^8)) : essey_v4_seal_specs.Seal_set.set_keys_correct set :=
  by
    unfold essey_v4_seal_specs.Seal_set.set_keys_correct essey_v4_seal_specs.Seal_set.set_keys_spec.ensures _root_.essey_v4.Outer.set_keys
    unfold BoundedNat.neq BoundedNat.eq
    cases Nat.beq set.val (1 : BoundedNat (2^8)).val
    · exact propext ⟨fun _ => rfl, fun _ => by decide⟩
    · exact propext ⟨fun _ => rfl, fun _ => by decide⟩

end essey_v4_seal_specs.Seal_set_Proofs
export essey_v4_seal_specs.Seal_set_Proofs (set_keys_correct)

