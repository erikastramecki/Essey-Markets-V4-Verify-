-- sui-lean:proof-source v1
import essey_v4_digest_specs.Builders

-- sui-lean:obligation-fingerprint v1 name=prices_bound_correct sha256=9314b7d843cc2ba6681a7f562e28085fc49819bf8fc2d1caa3f2cd9560f65521
namespace essey_v4_digest_specs.Builders_Proofs

open essey_v4_digest_specs.Builders

theorem u64_word_inj (a b : BoundedNat (2^64))
    (h : (BoundedNat.convert a : BoundedNat (2^256)) = BoundedNat.convert b) : a = b := by
  apply BoundedNat.ext
  have ha := BoundedNat.convert_val_of_bound_le (bound_to := 2^256) a (by decide)
  have hb := BoundedNat.convert_val_of_bound_le (bound_to := 2^256) b (by decide)
  rw [← ha, ← hb, h]

theorem u8_word_inj (a b : BoundedNat (2^8))
    (h : (BoundedNat.convert a : BoundedNat (2^256)) = BoundedNat.convert b) : a = b := by
  apply BoundedNat.ext
  have ha := BoundedNat.convert_val_of_bound_le (bound_to := 2^256) a (by decide)
  have hb := BoundedNat.convert_val_of_bound_le (bound_to := 2^256) b (by decide)
  rw [← ha, ← hb, h]

/-- D3 for `prices`: the hash input determines the three prices, the first three floors and `expo`. -/
theorem prices_input_inj (p_down p_up_spot p_up_ema : BoundedNat (2^64)) (floors : List (BoundedNat (2^64)))
    (expo : BoundedNat (2^8)) (p_down2 p_up_spot2 p_up_ema2 : BoundedNat (2^64))
    (floors2 : List (BoundedNat (2^64))) (expo2 : BoundedNat (2^8))
    (h : prices_input p_down p_up_spot p_up_ema floors expo =
      prices_input p_down2 p_up_spot2 p_up_ema2 floors2 expo2) :
    p_down = p_down2 ∧ p_up_spot = p_up_spot2 ∧ p_up_ema = p_up_ema2 ∧
      MoveVector.borrow (BoundedNat (2^64)) floors (0 : BoundedNat (2^64)) =
        MoveVector.borrow (BoundedNat (2^64)) floors2 (0 : BoundedNat (2^64)) ∧
      MoveVector.borrow (BoundedNat (2^64)) floors (1 : BoundedNat (2^64)) =
        MoveVector.borrow (BoundedNat (2^64)) floors2 (1 : BoundedNat (2^64)) ∧
      MoveVector.borrow (BoundedNat (2^64)) floors (2 : BoundedNat (2^64)) =
        MoveVector.borrow (BoundedNat (2^64)) floors2 (2 : BoundedNat (2^64)) ∧ expo = expo2 := by
  have h' : [large_uint_u256_1871440201759799406712, BoundedNat.convert p_down, BoundedNat.convert p_up_spot,
        BoundedNat.convert p_up_ema, BoundedNat.convert (MoveVector.borrow (BoundedNat (2^64)) floors (0 : BoundedNat (2^64))),
        BoundedNat.convert (MoveVector.borrow (BoundedNat (2^64)) floors (1 : BoundedNat (2^64))),
        BoundedNat.convert (MoveVector.borrow (BoundedNat (2^64)) floors (2 : BoundedNat (2^64))), BoundedNat.convert expo] =
      [large_uint_u256_1871440201759799406712, BoundedNat.convert p_down2, BoundedNat.convert p_up_spot2,
        BoundedNat.convert p_up_ema2, BoundedNat.convert (MoveVector.borrow (BoundedNat (2^64)) floors2 (0 : BoundedNat (2^64))),
        BoundedNat.convert (MoveVector.borrow (BoundedNat (2^64)) floors2 (1 : BoundedNat (2^64))),
        BoundedNat.convert (MoveVector.borrow (BoundedNat (2^64)) floors2 (2 : BoundedNat (2^64))), BoundedNat.convert expo2] := h
  simp only [List.cons.injEq, and_true, true_and] at h'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h'
  exact ⟨u64_word_inj _ _ h1, u64_word_inj _ _ h2, u64_word_inj _ _ h3, u64_word_inj _ _ h4,
    u64_word_inj _ _ h5, u64_word_inj _ _ h6, u8_word_inj _ _ h7⟩

theorem prices_bound_correct (p_down : BoundedNat (2^64)) (p_up_spot : BoundedNat (2^64)) (p_up_ema : BoundedNat (2^64)) (floors : (List (BoundedNat (2^64)))) (expo : BoundedNat (2^8)) (p_down2 : BoundedNat (2^64)) (p_up_spot2 : BoundedNat (2^64)) (p_up_ema2 : BoundedNat (2^64)) (floors2 : (List (BoundedNat (2^64)))) (expo2 : BoundedNat (2^8)) : essey_v4_digest_specs.Builders.prices_bound_correct p_down p_up_spot p_up_ema floors expo p_down2 p_up_spot2 p_up_ema2 floors2 expo2 := by
  unfold essey_v4_digest_specs.Builders.prices_bound_correct prices_bound_spec.requires
  intro hreq
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := prices_input_inj _ _ _ _ _ _ _ _ _ _ (eq_of_beq (hreq ▸ rfl))
  subst h1 h2 h3 h7
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold prices_bound_spec.ensures
  dsimp only
  rw [h4, h5, h6]
  simp [BoundedNat.eq]

end essey_v4_digest_specs.Builders_Proofs
export essey_v4_digest_specs.Builders_Proofs (prices_bound_correct)
