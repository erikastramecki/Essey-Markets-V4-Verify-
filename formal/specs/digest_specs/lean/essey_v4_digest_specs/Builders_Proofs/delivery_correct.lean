-- sui-lean:proof-source v1
import essey_v4_digest_specs.Builders

-- sui-lean:obligation-fingerprint v1 name=delivery_correct sha256=26d38180089f2b11e89f999d18b3a2b2cf4109d8aa40b7c0556399fa62a3a070
namespace essey_v4_digest_specs.Builders_Proofs

open essey_v4_digest_specs.Builders

theorem delivery_tag : essey_v4.Domains.dom_v4d = large_uint_u256_7310313288124216420 := by
  apply BoundedNat.ext
  rw [essey_v4.Domains.dom_v4d, essey_v4.Domains.large_uint_u256_7310313288124216420_val, large_uint_u256_7310313288124216420_val]

/-- The hash input of `digests::delivery`: the tag, then the rows as given. -/
theorem delivery_input_eq (d : List (BoundedNat (2^256))) :
    delivery_input d = essey_v4.Domains.dom_v4d :: d := by
  rw [delivery_tag]
  rfl

theorem delivery_correct (d : (List (BoundedNat (2^256)))) : essey_v4_digest_specs.Builders.delivery_correct d := by
  unfold essey_v4_digest_specs.Builders.delivery_correct
  intro hna
  have hlen : BoundedNat.eq (MoveVector.length (BoundedNat (2^256)) d) (15 : BoundedNat (2^64)) = true := by
    cases hc : BoundedNat.eq (MoveVector.length (BoundedNat (2^256)) d) (15 : BoundedNat (2^64))
    · exfalso
      apply hna
      unfold essey_v4.Digests.delivery.aborts
      simp only [hc]
      rfl
    · rfl
  have hdig : essey_v4.Digests.delivery d = Poseidon.poseidon_bn254 (delivery_input d) := by
    rw [delivery_input_eq]
    unfold essey_v4.Digests.delivery
    simp only [hlen]
    rfl
  have h15 : d.length % 2^64 = 15 := (bn_eq_iff _ _).mp hlen
  have h16 : BoundedNat.eq (MoveVector.length (BoundedNat (2^256)) (essey_v4.Domains.dom_v4d :: d))
      (16 : BoundedNat (2^64)) = true := by
    apply (bn_eq_iff _ _).mpr
    show (d.length + 1) % 2^64 = 16
    omega
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold delivery_spec.ensures
  simp only [hdig, delivery_input_eq, Bool.and_eq_true]
  exact ⟨⟨⟨hlen, (bn_eq_iff _ _).mpr rfl⟩, h16⟩, (bn_eq_iff _ _).mpr rfl⟩

end essey_v4_digest_specs.Builders_Proofs
export essey_v4_digest_specs.Builders_Proofs (delivery_correct)
