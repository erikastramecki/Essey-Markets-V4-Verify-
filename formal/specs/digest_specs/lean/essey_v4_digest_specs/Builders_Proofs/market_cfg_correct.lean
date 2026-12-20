-- sui-lean:proof-source v1
import essey_v4_digest_specs.Builders

-- sui-lean:obligation-fingerprint v1 name=market_cfg_correct sha256=77cd35dc475086fe63a5c5bc11002ca6ad50eb98e55351c116fab1df263841b7
namespace essey_v4_digest_specs.Builders_Proofs

open essey_v4_digest_specs.Builders

theorem market_cfg_tag : essey_v4.Domains.dom_stcfg = large_uint_u256_479088691650496836101735 := by
  apply BoundedNat.ext
  rw [essey_v4.Domains.dom_stcfg, essey_v4.Domains.large_uint_u256_479088691650496836101735_val, large_uint_u256_479088691650496836101735_val]

/-- The hash input of `digests::market_cfg`, element by element. -/
theorem market_cfg_input_eq (fee_commit_l : BoundedNat (2^256)) (cfg_ver_l : BoundedNat (2^64)) (fee_commit_c : BoundedNat (2^256)) (cfg_ver_c liq_bps bonus_bps keeper_liq_bps keeper_default_bps : BoundedNat (2^64)) (c_dec l_dec : BoundedNat (2^8)) (hb_gap_s : BoundedNat (2^64)) :
    market_cfg_input fee_commit_l cfg_ver_l fee_commit_c cfg_ver_c liq_bps bonus_bps keeper_liq_bps keeper_default_bps c_dec l_dec hb_gap_s = [
      essey_v4.Domains.dom_stcfg, fee_commit_l, BoundedNat.convert cfg_ver_l, fee_commit_c, BoundedNat.convert
      cfg_ver_c, BoundedNat.convert liq_bps, BoundedNat.convert bonus_bps, BoundedNat.convert keeper_liq_bps,
      BoundedNat.convert keeper_default_bps, BoundedNat.convert c_dec, BoundedNat.convert l_dec, BoundedNat.convert
      hb_gap_s] := by
  rw [market_cfg_tag]
  rfl

theorem market_cfg_correct (fee_commit_l : BoundedNat (2^256)) (cfg_ver_l : BoundedNat (2^64)) (fee_commit_c : BoundedNat (2^256)) (cfg_ver_c : BoundedNat (2^64)) (liq_bps : BoundedNat (2^64)) (bonus_bps : BoundedNat (2^64)) (keeper_liq_bps : BoundedNat (2^64)) (keeper_default_bps : BoundedNat (2^64)) (c_dec : BoundedNat (2^8)) (l_dec : BoundedNat (2^8)) (hb_gap_s : BoundedNat (2^64)) : essey_v4_digest_specs.Builders.market_cfg_correct fee_commit_l cfg_ver_l fee_commit_c cfg_ver_c liq_bps bonus_bps keeper_liq_bps keeper_default_bps c_dec l_dec hb_gap_s := by
  unfold essey_v4_digest_specs.Builders.market_cfg_correct
  intro _
  have hdig : essey_v4.Digests.market_cfg fee_commit_l cfg_ver_l fee_commit_c cfg_ver_c liq_bps bonus_bps keeper_liq_bps keeper_default_bps c_dec l_dec hb_gap_s =
      Poseidon.poseidon_bn254 (market_cfg_input fee_commit_l cfg_ver_l fee_commit_c cfg_ver_c liq_bps bonus_bps keeper_liq_bps keeper_default_bps c_dec l_dec hb_gap_s) := by
    rw [market_cfg_input_eq]
    rfl
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold market_cfg_spec.ensures
  simp only [hdig, market_cfg_input_eq, Bool.and_eq_true]
  exact ⟨⟨(bn_eq_iff _ _).mpr rfl, rfl⟩, (bn_eq_iff _ _).mpr rfl⟩

end essey_v4_digest_specs.Builders_Proofs
export essey_v4_digest_specs.Builders_Proofs (market_cfg_correct)
