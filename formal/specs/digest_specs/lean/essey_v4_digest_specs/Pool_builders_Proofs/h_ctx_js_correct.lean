-- sui-lean:proof-source v1
import essey_v4_digest_specs.Pool_builders

-- sui-lean:obligation-fingerprint v1 name=h_ctx_js_correct sha256=5e2b12283b7be7d96abac74fa1c33e2021c11bc866b91a01169c6e204b39f9a0
namespace essey_v4_digest_specs.Pool_builders_Proofs

open essey_v4_digest_specs.Pool_builders

theorem h_ctx_js_tag : essey_v3_config.Domains.dom_js = large_uint_u256_28555911264954995 := by
  apply BoundedNat.ext
  rw [essey_v3_config.Domains.dom_js, essey_v3_config.Domains.large_uint_u256_28555911264954995_val, large_uint_u256_28555911264954995_val]

/-- The hash input of `pool::h_ctx_js`, element by element. -/
theorem h_ctx_js_input_eq (public_amount ext_hash fee_commit eph_x eph_y fee_ct cfg_version relayer_fee : BoundedNat (2^256)) :
    h_ctx_js_input public_amount ext_hash fee_commit eph_x eph_y fee_ct cfg_version relayer_fee = [
      essey_v3_config.Domains.dom_js, public_amount, ext_hash, fee_commit, eph_x, eph_y, fee_ct, cfg_version,
      relayer_fee] := by
  rw [h_ctx_js_tag]
  rfl

theorem h_ctx_js_correct (public_amount : BoundedNat (2^256)) (ext_hash : BoundedNat (2^256)) (fee_commit : BoundedNat (2^256)) (eph_x : BoundedNat (2^256)) (eph_y : BoundedNat (2^256)) (fee_ct : BoundedNat (2^256)) (cfg_version : BoundedNat (2^256)) (relayer_fee : BoundedNat (2^256)) : essey_v4_digest_specs.Pool_builders.h_ctx_js_correct public_amount ext_hash fee_commit eph_x eph_y fee_ct cfg_version relayer_fee := by
  unfold essey_v4_digest_specs.Pool_builders.h_ctx_js_correct
  intro _
  have hdig : essey_v4_pool.Pool.h_ctx_js public_amount ext_hash fee_commit eph_x eph_y fee_ct cfg_version relayer_fee =
      Poseidon.poseidon_bn254 (h_ctx_js_input public_amount ext_hash fee_commit eph_x eph_y fee_ct cfg_version relayer_fee) := by
    rw [h_ctx_js_input_eq]
    rfl
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold h_ctx_js_spec.ensures
  simp only [hdig, h_ctx_js_input_eq, Bool.and_eq_true]
  exact ⟨⟨(bn_eq_iff _ _).mpr rfl, rfl⟩, (bn_eq_iff _ _).mpr rfl⟩

end essey_v4_digest_specs.Pool_builders_Proofs
export essey_v4_digest_specs.Pool_builders_Proofs (h_ctx_js_correct)
