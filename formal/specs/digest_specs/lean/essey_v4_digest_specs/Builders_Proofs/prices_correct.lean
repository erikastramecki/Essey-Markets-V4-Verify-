-- sui-lean:proof-source v1
import essey_v4_digest_specs.Builders

-- sui-lean:obligation-fingerprint v1 name=prices_correct sha256=7076a2df9277bc8f38af594da821d6d3b36b764136b2580535c0c8e9dd4842a9
namespace essey_v4_digest_specs.Builders_Proofs

open essey_v4_digest_specs.Builders

theorem prices_tag : essey_v4.Domains.dom_v4px = large_uint_u256_1871440201759799406712 := by
  apply BoundedNat.ext
  rw [essey_v4.Domains.dom_v4px, essey_v4.Domains.large_uint_u256_1871440201759799406712_val, large_uint_u256_1871440201759799406712_val]

/-- The hash input of `digests::prices`, element by element. -/
theorem prices_input_eq (p_down p_up_spot p_up_ema : BoundedNat (2^64)) (floors : List (BoundedNat (2^64)))
    (expo : BoundedNat (2^8)) :
    prices_input p_down p_up_spot p_up_ema floors expo =
      [essey_v4.Domains.dom_v4px, BoundedNat.convert p_down, BoundedNat.convert p_up_spot,
        BoundedNat.convert p_up_ema, BoundedNat.convert (MoveVector.borrow (BoundedNat (2^64)) floors (0 : BoundedNat (2^64))),
        BoundedNat.convert (MoveVector.borrow (BoundedNat (2^64)) floors (1 : BoundedNat (2^64))),
        BoundedNat.convert (MoveVector.borrow (BoundedNat (2^64)) floors (2 : BoundedNat (2^64))), BoundedNat.convert expo] := by
  rw [prices_tag]
  rfl

theorem prices_correct (p_down : BoundedNat (2^64)) (p_up_spot : BoundedNat (2^64)) (p_up_ema : BoundedNat (2^64)) (floors : (List (BoundedNat (2^64)))) (expo : BoundedNat (2^8)) : essey_v4_digest_specs.Builders.prices_correct p_down p_up_spot p_up_ema floors expo := by
  unfold essey_v4_digest_specs.Builders.prices_correct
  intro hna
  have hlen : BoundedNat.eq (MoveVector.length (BoundedNat (2^64)) floors) (3 : BoundedNat (2^64)) = true := by
    cases hc : BoundedNat.eq (MoveVector.length (BoundedNat (2^64)) floors) (3 : BoundedNat (2^64))
    · exfalso
      apply hna
      unfold essey_v4.Digests.prices.aborts
      simp only [hc]
      rfl
    · rfl
  have hdig : essey_v4.Digests.prices p_down p_up_spot p_up_ema floors expo =
      Poseidon.poseidon_bn254 (prices_input p_down p_up_spot p_up_ema floors expo) := by
    rw [prices_input_eq]
    unfold essey_v4.Digests.prices
    simp only [hlen]
    rfl
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold prices_spec.ensures
  simp only [hdig, prices_input_eq, Bool.and_eq_true]
  exact ⟨⟨⟨hlen, (bn_eq_iff _ _).mpr rfl⟩, rfl⟩, (bn_eq_iff _ _).mpr rfl⟩

end essey_v4_digest_specs.Builders_Proofs
export essey_v4_digest_specs.Builders_Proofs (prices_correct)
