-- sui-lean:proof-source v1
import essey_v4_digest_specs.Pairs

-- sui-lean:obligation-fingerprint v1 name=state_hash_pair_correct sha256=5e5713d9c4e7aed3896021bf61a24c9ca28a2506ff8230569ca1daad84ab9e01
namespace essey_v4_digest_specs.Pairs_Proofs

open essey_v4_digest_specs.Pairs

/-- The node hash is Poseidon over exactly the two children, in order, with no tag. -/
theorem state_hash_pair_eq (left right : BoundedNat (2^256)) :
    essey_v4.State_tree.hash_pair left right = Poseidon.poseidon_bn254 [left, right] := rfl

theorem pair_input_eq (left right : BoundedNat (2^256)) : pair_input left right = [left, right] := rfl

theorem state_hash_pair_correct (left : BoundedNat (2^256)) (right : BoundedNat (2^256)) : essey_v4_digest_specs.Pairs.state_hash_pair_correct left right := by
  unfold essey_v4_digest_specs.Pairs.state_hash_pair_correct
  intro _
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold state_hash_pair_spec.ensures
  simp only [state_hash_pair_eq, pair_input_eq, Bool.and_eq_true]
  exact ⟨(bn_eq_iff _ _).mpr rfl, rfl⟩

end essey_v4_digest_specs.Pairs_Proofs
export essey_v4_digest_specs.Pairs_Proofs (state_hash_pair_correct)
