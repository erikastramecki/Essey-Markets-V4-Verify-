-- sui-lean:proof-source v1
import essey_v4_digest_specs.Pool_builders

-- sui-lean:obligation-fingerprint v1 name=h_ctx_js_bound_correct sha256=4e28faf837ba2253ace2cbe5ae88c5747618b5fec279384b3e83d03c26b68b66
namespace essey_v4_digest_specs.Pool_builders_Proofs

open essey_v4_digest_specs.Pool_builders

/-- D3 for `h_ctx_js`: the hash input determines every argument. -/
theorem h_ctx_js_input_inj (public_amount ext_hash fee_commit eph_x eph_y fee_ct cfg_version relayer_fee : BoundedNat (2^256))
    (public_amount2 ext_hash2 fee_commit2 eph_x2 eph_y2 fee_ct2 cfg_version2 relayer_fee2 : BoundedNat (2^256))
    (h : h_ctx_js_input public_amount ext_hash fee_commit eph_x eph_y fee_ct cfg_version relayer_fee =
      h_ctx_js_input public_amount2 ext_hash2 fee_commit2 eph_x2 eph_y2 fee_ct2 cfg_version2 relayer_fee2) :
    public_amount = public_amount2 ∧ ext_hash = ext_hash2 ∧ fee_commit = fee_commit2 ∧ eph_x = eph_x2 ∧ eph_y =
    eph_y2 ∧ fee_ct = fee_ct2 ∧ cfg_version = cfg_version2 ∧ relayer_fee = relayer_fee2 := by
  have h' : [
      large_uint_u256_28555911264954995, public_amount, ext_hash, fee_commit, eph_x, eph_y, fee_ct, cfg_version,
      relayer_fee] = [
      large_uint_u256_28555911264954995, public_amount2, ext_hash2, fee_commit2, eph_x2, eph_y2, fee_ct2,
      cfg_version2, relayer_fee2] := h
  simp only [List.cons.injEq, and_true, true_and] at h'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h'
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem h_ctx_js_bound_correct (public_amount : BoundedNat (2^256)) (ext_hash : BoundedNat (2^256)) (fee_commit : BoundedNat (2^256)) (eph_x : BoundedNat (2^256)) (eph_y : BoundedNat (2^256)) (fee_ct : BoundedNat (2^256)) (cfg_version : BoundedNat (2^256)) (relayer_fee : BoundedNat (2^256)) (public_amount2 : BoundedNat (2^256)) (ext_hash2 : BoundedNat (2^256)) (fee_commit2 : BoundedNat (2^256)) (eph_x2 : BoundedNat (2^256)) (eph_y2 : BoundedNat (2^256)) (fee_ct2 : BoundedNat (2^256)) (cfg_version2 : BoundedNat (2^256)) (relayer_fee2 : BoundedNat (2^256)) : essey_v4_digest_specs.Pool_builders.h_ctx_js_bound_correct public_amount ext_hash fee_commit eph_x eph_y fee_ct cfg_version relayer_fee public_amount2 ext_hash2 fee_commit2 eph_x2 eph_y2 fee_ct2 cfg_version2 relayer_fee2 := by
  unfold essey_v4_digest_specs.Pool_builders.h_ctx_js_bound_correct h_ctx_js_bound_spec.requires
  intro hreq
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h_ctx_js_input_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_of_beq (hreq ▸ rfl))
  subst h1 h2 h3 h4 h5 h6 h7 h8
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold h_ctx_js_bound_spec.ensures
  simp [BoundedNat.eq]

end essey_v4_digest_specs.Pool_builders_Proofs
export essey_v4_digest_specs.Pool_builders_Proofs (h_ctx_js_bound_correct)
