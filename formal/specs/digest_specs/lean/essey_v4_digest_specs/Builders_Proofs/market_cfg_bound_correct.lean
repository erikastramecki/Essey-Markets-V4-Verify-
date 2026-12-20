-- sui-lean:proof-source v1
import essey_v4_digest_specs.Builders

-- sui-lean:obligation-fingerprint v1 name=market_cfg_bound_correct sha256=72616f723d97b33e3c1f276b0752bc48991ec08178203a5fc621ef6cfd68f5a6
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

/-- D3 for `market_cfg`: the hash input determines every argument. -/
theorem market_cfg_input_inj (fee_commit_l : BoundedNat (2^256)) (cfg_ver_l : BoundedNat (2^64)) (fee_commit_c : BoundedNat (2^256)) (cfg_ver_c liq_bps bonus_bps keeper_liq_bps keeper_default_bps : BoundedNat (2^64)) (c_dec l_dec : BoundedNat (2^8)) (hb_gap_s : BoundedNat (2^64))
    (fee_commit_l2 : BoundedNat (2^256)) (cfg_ver_l2 : BoundedNat (2^64)) (fee_commit_c2 : BoundedNat (2^256)) (cfg_ver_c2 liq_bps2 bonus_bps2 keeper_liq_bps2 keeper_default_bps2 : BoundedNat (2^64)) (c_dec2 l_dec2 : BoundedNat (2^8)) (hb_gap_s2 : BoundedNat (2^64))
    (h : market_cfg_input fee_commit_l cfg_ver_l fee_commit_c cfg_ver_c liq_bps bonus_bps keeper_liq_bps keeper_default_bps c_dec l_dec hb_gap_s =
      market_cfg_input fee_commit_l2 cfg_ver_l2 fee_commit_c2 cfg_ver_c2 liq_bps2 bonus_bps2 keeper_liq_bps2 keeper_default_bps2 c_dec2 l_dec2 hb_gap_s2) :
    fee_commit_l = fee_commit_l2 ∧ cfg_ver_l = cfg_ver_l2 ∧ fee_commit_c = fee_commit_c2 ∧ cfg_ver_c = cfg_ver_c2 ∧
    liq_bps = liq_bps2 ∧ bonus_bps = bonus_bps2 ∧ keeper_liq_bps = keeper_liq_bps2 ∧ keeper_default_bps =
    keeper_default_bps2 ∧ c_dec = c_dec2 ∧ l_dec = l_dec2 ∧ hb_gap_s = hb_gap_s2 := by
  have h' : [
      large_uint_u256_479088691650496836101735, fee_commit_l, BoundedNat.convert cfg_ver_l, fee_commit_c,
      BoundedNat.convert cfg_ver_c, BoundedNat.convert liq_bps, BoundedNat.convert bonus_bps, BoundedNat.convert
      keeper_liq_bps, BoundedNat.convert keeper_default_bps, BoundedNat.convert c_dec, BoundedNat.convert l_dec,
      BoundedNat.convert hb_gap_s] = [
      large_uint_u256_479088691650496836101735, fee_commit_l2, BoundedNat.convert cfg_ver_l2, fee_commit_c2,
      BoundedNat.convert cfg_ver_c2, BoundedNat.convert liq_bps2, BoundedNat.convert bonus_bps2, BoundedNat.convert
      keeper_liq_bps2, BoundedNat.convert keeper_default_bps2, BoundedNat.convert c_dec2, BoundedNat.convert l_dec2,
      BoundedNat.convert hb_gap_s2] := h
  simp only [List.cons.injEq, and_true, true_and] at h'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h'
  exact ⟨h1, u64_word_inj _ _ h2, h3, u64_word_inj _ _ h4, u64_word_inj _ _ h5, u64_word_inj _ _ h6, u64_word_inj _ _ h7, u64_word_inj _ _ h8, u8_word_inj _ _ h9, u8_word_inj _ _ h10, u64_word_inj _ _ h11⟩

theorem market_cfg_bound_correct (fee_commit_l : BoundedNat (2^256)) (cfg_ver_l : BoundedNat (2^64)) (fee_commit_c : BoundedNat (2^256)) (cfg_ver_c : BoundedNat (2^64)) (liq_bps : BoundedNat (2^64)) (bonus_bps : BoundedNat (2^64)) (keeper_liq_bps : BoundedNat (2^64)) (keeper_default_bps : BoundedNat (2^64)) (c_dec : BoundedNat (2^8)) (l_dec : BoundedNat (2^8)) (hb_gap_s : BoundedNat (2^64)) (fee_commit_l2 : BoundedNat (2^256)) (cfg_ver_l2 : BoundedNat (2^64)) (fee_commit_c2 : BoundedNat (2^256)) (cfg_ver_c2 : BoundedNat (2^64)) (liq_bps2 : BoundedNat (2^64)) (bonus_bps2 : BoundedNat (2^64)) (keeper_liq_bps2 : BoundedNat (2^64)) (keeper_default_bps2 : BoundedNat (2^64)) (c_dec2 : BoundedNat (2^8)) (l_dec2 : BoundedNat (2^8)) (hb_gap_s2 : BoundedNat (2^64)) : essey_v4_digest_specs.Builders.market_cfg_bound_correct fee_commit_l cfg_ver_l fee_commit_c cfg_ver_c liq_bps bonus_bps keeper_liq_bps keeper_default_bps c_dec l_dec hb_gap_s fee_commit_l2 cfg_ver_l2 fee_commit_c2 cfg_ver_c2 liq_bps2 bonus_bps2 keeper_liq_bps2 keeper_default_bps2 c_dec2 l_dec2 hb_gap_s2 := by
  unfold essey_v4_digest_specs.Builders.market_cfg_bound_correct market_cfg_bound_spec.requires
  intro hreq
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := market_cfg_input_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_of_beq (hreq ▸ rfl))
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold market_cfg_bound_spec.ensures
  simp [BoundedNat.eq]

end essey_v4_digest_specs.Builders_Proofs
export essey_v4_digest_specs.Builders_Proofs (market_cfg_bound_correct)
