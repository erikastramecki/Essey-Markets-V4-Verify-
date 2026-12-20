-- sui-lean:proof-source v1
import essey_v4_digest_specs.Builders

-- sui-lean:obligation-fingerprint v1 name=delivery_bound_correct sha256=6ed5dcff9826de05f37ec891a22e5a7e47caed5a96f02e0ac34c1612a8927a76
namespace essey_v4_digest_specs.Builders_Proofs

open essey_v4_digest_specs.Builders

/-- D3 for `delivery`: the hash input determines every row. -/
theorem delivery_input_inj (d d2 : List (BoundedNat (2^256))) (h : delivery_input d = delivery_input d2) :
    d = d2 := by
  have h' : large_uint_u256_7310313288124216420 :: d = large_uint_u256_7310313288124216420 :: d2 := h
  exact (List.cons.inj h').2

theorem delivery_bound_correct (d : (List (BoundedNat (2^256)))) (d2 : (List (BoundedNat (2^256)))) : essey_v4_digest_specs.Builders.delivery_bound_correct d d2 := by
  unfold essey_v4_digest_specs.Builders.delivery_bound_correct delivery_bound_spec.requires
  intro hreq
  have h := delivery_input_inj _ _ (eq_of_beq (hreq ▸ rfl))
  subst h
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold delivery_bound_spec.ensures
  simp

end essey_v4_digest_specs.Builders_Proofs
export essey_v4_digest_specs.Builders_Proofs (delivery_bound_correct)
