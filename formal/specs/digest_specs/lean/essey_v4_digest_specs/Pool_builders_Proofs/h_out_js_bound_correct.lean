-- sui-lean:proof-source v1
import essey_v4_digest_specs.Pool_builders

-- sui-lean:obligation-fingerprint v1 name=h_out_js_bound_correct sha256=411851246ffc3fa7e792779642b0944a3d0d2082eeb6f40d5b7e326627c31533
namespace essey_v4_digest_specs.Pool_builders_Proofs

open essey_v4_digest_specs.Pool_builders

/-- D3 for `h_out_js`: the hash input determines every argument. -/
theorem h_out_js_input_inj (out0 out1 fee_note pad : BoundedNat (2^256))
    (out02 out12 fee_note2 pad2 : BoundedNat (2^256))
    (h : h_out_js_input out0 out1 fee_note pad =
      h_out_js_input out02 out12 fee_note2 pad2) :
    out0 = out02 ∧ out1 = out12 ∧ fee_note = fee_note2 ∧ pad = pad2 := by
  have h' : [
      large_uint_u256_7310313283828478831, out0, out1, fee_note, pad] = [
      large_uint_u256_7310313283828478831, out02, out12, fee_note2, pad2] := h
  simp only [List.cons.injEq, and_true, true_and] at h'
  obtain ⟨h1, h2, h3, h4⟩ := h'
  exact ⟨h1, h2, h3, h4⟩

theorem h_out_js_bound_correct (out0 : BoundedNat (2^256)) (out1 : BoundedNat (2^256)) (fee_note : BoundedNat (2^256)) (pad : BoundedNat (2^256)) (out02 : BoundedNat (2^256)) (out12 : BoundedNat (2^256)) (fee_note2 : BoundedNat (2^256)) (pad2 : BoundedNat (2^256)) : essey_v4_digest_specs.Pool_builders.h_out_js_bound_correct out0 out1 fee_note pad out02 out12 fee_note2 pad2 := by
  unfold essey_v4_digest_specs.Pool_builders.h_out_js_bound_correct h_out_js_bound_spec.requires
  intro hreq
  obtain ⟨h1, h2, h3, h4⟩ := h_out_js_input_inj _ _ _ _ _ _ _ _ (eq_of_beq (hreq ▸ rfl))
  subst h1 h2 h3 h4
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold h_out_js_bound_spec.ensures
  simp [BoundedNat.eq]

end essey_v4_digest_specs.Pool_builders_Proofs
export essey_v4_digest_specs.Pool_builders_Proofs (h_out_js_bound_correct)
