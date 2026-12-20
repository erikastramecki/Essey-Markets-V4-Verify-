-- sui-lean:proof-source v1
import essey_v4_digest_specs.Pairs

-- sui-lean:obligation-fingerprint v1 name=pool_hash_pair_correct sha256=73310dfa1afbb5be3f1e930039791db7985f69b1ab5da38b76494ce0a89b4fe7
namespace essey_v4_digest_specs.Pairs_Proofs

open essey_v4_digest_specs.Pairs

/-- The node hash is Poseidon over exactly the two children, in order, with no tag. -/
theorem pool_hash_pair_eq (left right : BoundedNat (2^256)) :
    essey_v4_pool.Merkle_tree.hash_pair left right = Poseidon.poseidon_bn254 [left, right] := rfl

theorem pair_input_eq (left right : BoundedNat (2^256)) : pair_input left right = [left, right] := rfl

theorem pool_hash_pair_correct (left : BoundedNat (2^256)) (right : BoundedNat (2^256)) : essey_v4_digest_specs.Pairs.pool_hash_pair_correct left right := by
  unfold essey_v4_digest_specs.Pairs.pool_hash_pair_correct
  intro _
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold pool_hash_pair_spec.ensures
  simp only [pool_hash_pair_eq, pair_input_eq, Bool.and_eq_true]
  exact ⟨(bn_eq_iff _ _).mpr rfl, rfl⟩

end essey_v4_digest_specs.Pairs_Proofs
export essey_v4_digest_specs.Pairs_Proofs (pool_hash_pair_correct)
