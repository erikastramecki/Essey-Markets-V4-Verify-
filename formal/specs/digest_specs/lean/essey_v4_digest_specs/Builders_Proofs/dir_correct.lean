-- sui-lean:proof-source v1
import essey_v4_digest_specs.Builders

-- sui-lean:obligation-fingerprint v1 name=dir_correct sha256=101803255b7994d6949a159e81b7439328fe4397032de1e3e0cc51c7cce66297
namespace essey_v4_digest_specs.Builders_Proofs

open essey_v4_digest_specs.Builders

theorem dir_tag : essey_v4.Domains.dom_v4dir = large_uint_u256_479088691650508647328114 := by
  apply BoundedNat.ext
  rw [essey_v4.Domains.dom_v4dir, essey_v4.Domains.large_uint_u256_479088691650508647328114_val, large_uint_u256_479088691650508647328114_val]

/-- The hash input of `digests::dir`, element by element. -/
theorem dir_input_eq (venue h_px h_market : BoundedNat (2^256)) (ltv_now : BoundedNat (2^64)) :
    dir_input venue h_px h_market ltv_now = [
      essey_v4.Domains.dom_v4dir, venue, h_px, h_market, BoundedNat.convert ltv_now] := by
  rw [dir_tag]
  rfl

theorem dir_correct (venue : BoundedNat (2^256)) (h_px : BoundedNat (2^256)) (h_market : BoundedNat (2^256)) (ltv_now : BoundedNat (2^64)) : essey_v4_digest_specs.Builders.dir_correct venue h_px h_market ltv_now := by
  unfold essey_v4_digest_specs.Builders.dir_correct
  intro _
  have hdig : essey_v4.Digests.dir venue h_px h_market ltv_now =
      Poseidon.poseidon_bn254 (dir_input venue h_px h_market ltv_now) := by
    rw [dir_input_eq]
    rfl
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold dir_spec.ensures
  simp only [hdig, dir_input_eq, Bool.and_eq_true]
  exact ⟨⟨(bn_eq_iff _ _).mpr rfl, rfl⟩, (bn_eq_iff _ _).mpr rfl⟩

end essey_v4_digest_specs.Builders_Proofs
export essey_v4_digest_specs.Builders_Proofs (dir_correct)
