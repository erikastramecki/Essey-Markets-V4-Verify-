-- sui-lean:proof-source v1
import essey_v4_digest_specs.Builders

-- sui-lean:obligation-fingerprint v1 name=dir_bound_correct sha256=8ddc044fbbe6beeee166f08743f04a007eccae1c906d624974d88f0c9fee82e5
namespace essey_v4_digest_specs.Builders_Proofs

open essey_v4_digest_specs.Builders

theorem u64_word_inj (a b : BoundedNat (2^64))
    (h : (BoundedNat.convert a : BoundedNat (2^256)) = BoundedNat.convert b) : a = b := by
  apply BoundedNat.ext
  have ha := BoundedNat.convert_val_of_bound_le (bound_to := 2^256) a (by decide)
  have hb := BoundedNat.convert_val_of_bound_le (bound_to := 2^256) b (by decide)
  rw [← ha, ← hb, h]

/-- D3 for `dir`: the hash input determines every argument. -/
theorem dir_input_inj (venue h_px h_market : BoundedNat (2^256)) (ltv_now : BoundedNat (2^64))
    (venue2 h_px2 h_market2 : BoundedNat (2^256)) (ltv_now2 : BoundedNat (2^64))
    (h : dir_input venue h_px h_market ltv_now =
      dir_input venue2 h_px2 h_market2 ltv_now2) :
    venue = venue2 ∧ h_px = h_px2 ∧ h_market = h_market2 ∧ ltv_now = ltv_now2 := by
  have h' : [
      large_uint_u256_479088691650508647328114, venue, h_px, h_market, BoundedNat.convert ltv_now] = [
      large_uint_u256_479088691650508647328114, venue2, h_px2, h_market2, BoundedNat.convert ltv_now2] := h
  simp only [List.cons.injEq, and_true, true_and] at h'
  obtain ⟨h1, h2, h3, h4⟩ := h'
  exact ⟨h1, h2, h3, u64_word_inj _ _ h4⟩

theorem dir_bound_correct (venue : BoundedNat (2^256)) (h_px : BoundedNat (2^256)) (h_market : BoundedNat (2^256)) (ltv_now : BoundedNat (2^64)) (venue2 : BoundedNat (2^256)) (h_px2 : BoundedNat (2^256)) (h_market2 : BoundedNat (2^256)) (ltv_now2 : BoundedNat (2^64)) : essey_v4_digest_specs.Builders.dir_bound_correct venue h_px h_market ltv_now venue2 h_px2 h_market2 ltv_now2 := by
  unfold essey_v4_digest_specs.Builders.dir_bound_correct dir_bound_spec.requires
  intro hreq
  obtain ⟨h1, h2, h3, h4⟩ := dir_input_inj _ _ _ _ _ _ _ _ (eq_of_beq (hreq ▸ rfl))
  subst h1 h2 h3 h4
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold dir_bound_spec.ensures
  simp [BoundedNat.eq]

end essey_v4_digest_specs.Builders_Proofs
export essey_v4_digest_specs.Builders_Proofs (dir_bound_correct)
