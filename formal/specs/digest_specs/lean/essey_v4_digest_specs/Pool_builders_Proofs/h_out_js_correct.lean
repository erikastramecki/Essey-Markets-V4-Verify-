-- sui-lean:proof-source v1
import essey_v4_digest_specs.Pool_builders

-- sui-lean:obligation-fingerprint v1 name=h_out_js_correct sha256=3bbd3d34a0c4ee9f6f87c346148d2467e2e5e8898627ded03f951675e0fcbc59
namespace essey_v4_digest_specs.Pool_builders_Proofs

open essey_v4_digest_specs.Pool_builders

theorem h_out_js_tag : essey_v3_config.Domains.dom_jso = large_uint_u256_7310313283828478831 := by
  apply BoundedNat.ext
  rw [essey_v3_config.Domains.dom_jso, essey_v3_config.Domains.large_uint_u256_7310313283828478831_val, large_uint_u256_7310313283828478831_val]

/-- The hash input of `pool::h_out_js`, element by element. -/
theorem h_out_js_input_eq (out0 out1 fee_note pad : BoundedNat (2^256)) :
    h_out_js_input out0 out1 fee_note pad = [
      essey_v3_config.Domains.dom_jso, out0, out1, fee_note, pad] := by
  rw [h_out_js_tag]
  rfl

theorem h_out_js_correct (out0 : BoundedNat (2^256)) (out1 : BoundedNat (2^256)) (fee_note : BoundedNat (2^256)) (pad : BoundedNat (2^256)) : essey_v4_digest_specs.Pool_builders.h_out_js_correct out0 out1 fee_note pad := by
  unfold essey_v4_digest_specs.Pool_builders.h_out_js_correct
  intro _
  have hdig : essey_v4_pool.Pool.h_out_js out0 out1 fee_note pad =
      Poseidon.poseidon_bn254 (h_out_js_input out0 out1 fee_note pad) := by
    rw [h_out_js_input_eq]
    rfl
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold h_out_js_spec.ensures
  simp only [hdig, h_out_js_input_eq, Bool.and_eq_true]
  exact ⟨⟨(bn_eq_iff _ _).mpr rfl, rfl⟩, (bn_eq_iff _ _).mpr rfl⟩

end essey_v4_digest_specs.Pool_builders_Proofs
export essey_v4_digest_specs.Pool_builders_Proofs (h_out_js_correct)
