-- sui-lean:proof-source v1
import essey_v4_seal_specs.Seal_set

-- sui-lean:obligation-fingerprint v1 name=set_keys_asserts_correct sha256=1162c2080406d57e47795d9bc0d60fca68d525af55c9ce7ae76e7f8cdf8841ac
namespace essey_v4_seal_specs.Seal_set_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem set_keys_asserts_correct (set : BoundedNat (2^8)) : essey_v4_seal_specs.Seal_set.set_keys_asserts_correct set :=
  by
    unfold essey_v4_seal_specs.Seal_set.set_keys_asserts_correct _root_.essey_v4.Outer.set_keys.aborts
    cases BoundedNat.eq set (1 : BoundedNat (2^8)) <;> exact Iff.rfl

end essey_v4_seal_specs.Seal_set_Proofs
export essey_v4_seal_specs.Seal_set_Proofs (set_keys_asserts_correct)

