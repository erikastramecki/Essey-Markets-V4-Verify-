-- sui-lean:proof-source v1
import essey_v4_digest_specs.Builders

-- sui-lean:obligation-fingerprint v1 name=ctx_correct sha256=fa4c9379ec3c1ffb8ccae653bdd657950b01af0468d07d0cca9ee0f550060b2e
namespace essey_v4_digest_specs.Builders_Proofs

open essey_v4_digest_specs.Builders

theorem ctx_tag : essey_v4.Domains.dom_v4ctx = large_uint_u256_479088691650508647265400 := by
  apply BoundedNat.ext
  rw [essey_v4.Domains.dom_v4ctx, essey_v4.Domains.large_uint_u256_479088691650508647265400_val, large_uint_u256_479088691650508647265400_val]

/-- The hash input of `digests::ctx`, element by element. -/
theorem ctx_input_eq (venue : BoundedNat (2^256)) (now_s grid_start_s : BoundedNat (2^64)) (h_px h_market : BoundedNat (2^256)) (ltv_now : BoundedNat (2^64)) (ext slot keeper_x keeper_y h1 : BoundedNat (2^256)) :
    ctx_input venue now_s grid_start_s h_px h_market ltv_now ext slot keeper_x keeper_y h1 = [
      essey_v4.Domains.dom_v4ctx, venue, BoundedNat.convert now_s, BoundedNat.convert grid_start_s, h_px, h_market,
      BoundedNat.convert ltv_now, ext, slot, keeper_x, keeper_y, h1, (0 : BoundedNat (2^256))] := by
  rw [ctx_tag]
  rfl

theorem ctx_correct (venue : BoundedNat (2^256)) (now_s : BoundedNat (2^64)) (grid_start_s : BoundedNat (2^64)) (h_px : BoundedNat (2^256)) (h_market : BoundedNat (2^256)) (ltv_now : BoundedNat (2^64)) (ext : BoundedNat (2^256)) (slot : BoundedNat (2^256)) (keeper_x : BoundedNat (2^256)) (keeper_y : BoundedNat (2^256)) (h1 : BoundedNat (2^256)) : essey_v4_digest_specs.Builders.ctx_correct venue now_s grid_start_s h_px h_market ltv_now ext slot keeper_x keeper_y h1 := by
  unfold essey_v4_digest_specs.Builders.ctx_correct
  intro _
  have hdig : essey_v4.Digests.ctx venue now_s grid_start_s h_px h_market ltv_now ext slot keeper_x keeper_y h1 =
      Poseidon.poseidon_bn254 (ctx_input venue now_s grid_start_s h_px h_market ltv_now ext slot keeper_x keeper_y h1) := by
    rw [ctx_input_eq]
    rfl
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold ctx_spec.ensures
  simp only [hdig, ctx_input_eq, Bool.and_eq_true]
  exact ⟨⟨(bn_eq_iff _ _).mpr rfl, rfl⟩, (bn_eq_iff _ _).mpr rfl⟩

end essey_v4_digest_specs.Builders_Proofs
export essey_v4_digest_specs.Builders_Proofs (ctx_correct)
