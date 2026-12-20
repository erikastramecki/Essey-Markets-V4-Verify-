-- sui-lean:proof-source v1
import essey_v4_digest_specs.Pool_builders

-- sui-lean:obligation-fingerprint v1 name=h_ctx_dep_bound_correct sha256=5ac1f88225cc55743c4b9267c2d1b1eb7e533bf47efce184a58fff7a68fd8df6
namespace essey_v4_digest_specs.Pool_builders_Proofs

open essey_v4_digest_specs.Pool_builders

/-- D3 for `h_ctx_dep`: the hash input determines every argument. -/
theorem h_ctx_dep_input_inj (value base fee_commit eph_x eph_y fee_ct cfg_version : BoundedNat (2^256))
    (value2 base2 fee_commit2 eph_x2 eph_y2 fee_ct2 cfg_version2 : BoundedNat (2^256))
    (h : h_ctx_dep_input value base fee_commit eph_x eph_y fee_ct cfg_version =
      h_ctx_dep_input value2 base2 fee_commit2 eph_x2 eph_y2 fee_ct2 cfg_version2) :
    value = value2 ∧ base = base2 ∧ fee_commit = fee_commit2 ∧ eph_x = eph_x2 ∧ eph_y = eph_y2 ∧ fee_ct = fee_ct2 ∧
    cfg_version = cfg_version2 := by
  have h' : [
      large_uint_u256_7310313283828082032, value, base, fee_commit, eph_x, eph_y, fee_ct, cfg_version] = [
      large_uint_u256_7310313283828082032, value2, base2, fee_commit2, eph_x2, eph_y2, fee_ct2, cfg_version2] := h
  simp only [List.cons.injEq, and_true, true_and] at h'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h'
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem h_ctx_dep_bound_correct (value : BoundedNat (2^256)) (base : BoundedNat (2^256)) (fee_commit : BoundedNat (2^256)) (eph_x : BoundedNat (2^256)) (eph_y : BoundedNat (2^256)) (fee_ct : BoundedNat (2^256)) (cfg_version : BoundedNat (2^256)) (value2 : BoundedNat (2^256)) (base2 : BoundedNat (2^256)) (fee_commit2 : BoundedNat (2^256)) (eph_x2 : BoundedNat (2^256)) (eph_y2 : BoundedNat (2^256)) (fee_ct2 : BoundedNat (2^256)) (cfg_version2 : BoundedNat (2^256)) : essey_v4_digest_specs.Pool_builders.h_ctx_dep_bound_correct value base fee_commit eph_x eph_y fee_ct cfg_version value2 base2 fee_commit2 eph_x2 eph_y2 fee_ct2 cfg_version2 := by
  unfold essey_v4_digest_specs.Pool_builders.h_ctx_dep_bound_correct h_ctx_dep_bound_spec.requires
  intro hreq
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h_ctx_dep_input_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_of_beq (hreq ▸ rfl))
  subst h1 h2 h3 h4 h5 h6 h7
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold h_ctx_dep_bound_spec.ensures
  simp [BoundedNat.eq]

end essey_v4_digest_specs.Pool_builders_Proofs
export essey_v4_digest_specs.Pool_builders_Proofs (h_ctx_dep_bound_correct)
