-- sui-lean:proof-source v1
import essey_v4_digest_specs.Builders

-- sui-lean:obligation-fingerprint v1 name=ctx_bound_correct sha256=73d1a5278bf89243683e85ca4a9e749a6e180efd2de3848b951e12646cca675c
namespace essey_v4_digest_specs.Builders_Proofs

open essey_v4_digest_specs.Builders

theorem u64_word_inj (a b : BoundedNat (2^64))
    (h : (BoundedNat.convert a : BoundedNat (2^256)) = BoundedNat.convert b) : a = b := by
  apply BoundedNat.ext
  have ha := BoundedNat.convert_val_of_bound_le (bound_to := 2^256) a (by decide)
  have hb := BoundedNat.convert_val_of_bound_le (bound_to := 2^256) b (by decide)
  rw [← ha, ← hb, h]

/-- D3 for `ctx`: the hash input determines every argument. -/
theorem ctx_input_inj (venue : BoundedNat (2^256)) (now_s grid_start_s : BoundedNat (2^64)) (h_px h_market : BoundedNat (2^256)) (ltv_now : BoundedNat (2^64)) (ext slot keeper_x keeper_y h1 : BoundedNat (2^256))
    (venue2 : BoundedNat (2^256)) (now_s2 grid_start_s2 : BoundedNat (2^64)) (h_px2 h_market2 : BoundedNat (2^256)) (ltv_now2 : BoundedNat (2^64)) (ext2 slot2 keeper_x2 keeper_y2 h12 : BoundedNat (2^256))
    (h : ctx_input venue now_s grid_start_s h_px h_market ltv_now ext slot keeper_x keeper_y h1 =
      ctx_input venue2 now_s2 grid_start_s2 h_px2 h_market2 ltv_now2 ext2 slot2 keeper_x2 keeper_y2 h12) :
    venue = venue2 ∧ now_s = now_s2 ∧ grid_start_s = grid_start_s2 ∧ h_px = h_px2 ∧ h_market = h_market2 ∧ ltv_now =
    ltv_now2 ∧ ext = ext2 ∧ slot = slot2 ∧ keeper_x = keeper_x2 ∧ keeper_y = keeper_y2 ∧ h1 = h12 := by
  have h' : [
      large_uint_u256_479088691650508647265400, venue, BoundedNat.convert now_s, BoundedNat.convert grid_start_s,
      h_px, h_market, BoundedNat.convert ltv_now, ext, slot, keeper_x, keeper_y, h1, (0 : BoundedNat (2^256))] = [
      large_uint_u256_479088691650508647265400, venue2, BoundedNat.convert now_s2, BoundedNat.convert grid_start_s2,
      h_px2, h_market2, BoundedNat.convert ltv_now2, ext2, slot2, keeper_x2, keeper_y2, h12, (0 : BoundedNat
      (2^256))] := h
  simp only [List.cons.injEq, and_true, true_and] at h'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h'
  exact ⟨h1, u64_word_inj _ _ h2, u64_word_inj _ _ h3, h4, h5, u64_word_inj _ _ h6, h7, h8, h9, h10, h11⟩

theorem ctx_bound_correct (venue : BoundedNat (2^256)) (now_s : BoundedNat (2^64)) (grid_start_s : BoundedNat (2^64)) (h_px : BoundedNat (2^256)) (h_market : BoundedNat (2^256)) (ltv_now : BoundedNat (2^64)) (ext : BoundedNat (2^256)) (slot : BoundedNat (2^256)) (keeper_x : BoundedNat (2^256)) (keeper_y : BoundedNat (2^256)) (h1 : BoundedNat (2^256)) (venue2 : BoundedNat (2^256)) (now_s2 : BoundedNat (2^64)) (grid_start_s2 : BoundedNat (2^64)) (h_px2 : BoundedNat (2^256)) (h_market2 : BoundedNat (2^256)) (ltv_now2 : BoundedNat (2^64)) (ext2 : BoundedNat (2^256)) (slot2 : BoundedNat (2^256)) (keeper_x2 : BoundedNat (2^256)) (keeper_y2 : BoundedNat (2^256)) (h12 : BoundedNat (2^256)) : essey_v4_digest_specs.Builders.ctx_bound_correct venue now_s grid_start_s h_px h_market ltv_now ext slot keeper_x keeper_y h1 venue2 now_s2 grid_start_s2 h_px2 h_market2 ltv_now2 ext2 slot2 keeper_x2 keeper_y2 h12 := by
  unfold essey_v4_digest_specs.Builders.ctx_bound_correct ctx_bound_spec.requires
  intro hreq
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := ctx_input_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_of_beq (hreq ▸ rfl))
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold ctx_bound_spec.ensures
  simp [BoundedNat.eq]

end essey_v4_digest_specs.Builders_Proofs
export essey_v4_digest_specs.Builders_Proofs (ctx_bound_correct)
