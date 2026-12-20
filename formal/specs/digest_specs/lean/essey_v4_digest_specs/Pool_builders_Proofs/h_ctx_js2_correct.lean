-- sui-lean:proof-source v1
import essey_v4_digest_specs.Pool_builders

-- sui-lean:obligation-fingerprint v1 name=h_ctx_js2_correct sha256=367373dd78e88912872f6e91d8fa59e90e74c9a42c8f2de99665249406d7c616
namespace essey_v4_digest_specs.Pool_builders_Proofs

open essey_v4_digest_specs.Pool_builders

/-- `DOM_JS2` has no getter. The constant the deployed builder uses and the literal of the helper are the same
number. -/
theorem h_ctx_js2_tag : essey_v4_pool.Pool.large_uint_u256_7310313288123446066 = large_uint_u256_7310313288123446066 := by
  apply BoundedNat.ext
  rw [essey_v4_pool.Pool.large_uint_u256_7310313288123446066_val, large_uint_u256_7310313288123446066_val]

theorem dom_js2_deployed : (essey_v4_pool.Pool.large_uint_u256_7310313288123446066).val = essey_v4_digest_specs.Tags.dom_js2.val := by
  rw [essey_v4_digest_specs.Tags.dom_js2, essey_v4_pool.Pool.large_uint_u256_7310313288123446066_val, essey_v4_digest_specs.Tags.large_uint_u256_7310313288123446066_val]

/-- The hash input of `pool::h_ctx_js2`, element by element. -/
theorem h_ctx_js2_input_eq (public_amount ext_hash fee_commit eph_x eph_y fee_ct cfg_version relayer_fee now_s cap_ct0 cap_ct1 : BoundedNat (2^256)) :
    h_ctx_js2_input public_amount ext_hash fee_commit eph_x eph_y fee_ct cfg_version relayer_fee now_s cap_ct0 cap_ct1 = [
      essey_v4_pool.Pool.large_uint_u256_7310313288123446066, public_amount, ext_hash, fee_commit, eph_x, eph_y,
      fee_ct, cfg_version, relayer_fee, now_s, cap_ct0, cap_ct1] := by
  rw [h_ctx_js2_tag]
  rfl

theorem h_ctx_js2_correct (public_amount : BoundedNat (2^256)) (ext_hash : BoundedNat (2^256)) (fee_commit : BoundedNat (2^256)) (eph_x : BoundedNat (2^256)) (eph_y : BoundedNat (2^256)) (fee_ct : BoundedNat (2^256)) (cfg_version : BoundedNat (2^256)) (relayer_fee : BoundedNat (2^256)) (now_s : BoundedNat (2^256)) (cap_ct0 : BoundedNat (2^256)) (cap_ct1 : BoundedNat (2^256)) : essey_v4_digest_specs.Pool_builders.h_ctx_js2_correct public_amount ext_hash fee_commit eph_x eph_y fee_ct cfg_version relayer_fee now_s cap_ct0 cap_ct1 := by
  unfold essey_v4_digest_specs.Pool_builders.h_ctx_js2_correct
  intro _
  have hdig : essey_v4_pool.Pool.h_ctx_js2 public_amount ext_hash fee_commit eph_x eph_y fee_ct cfg_version relayer_fee now_s cap_ct0 cap_ct1 =
      Poseidon.poseidon_bn254 (h_ctx_js2_input public_amount ext_hash fee_commit eph_x eph_y fee_ct cfg_version relayer_fee now_s cap_ct0 cap_ct1) := by
    rw [h_ctx_js2_input_eq]
    rfl
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold h_ctx_js2_spec.ensures
  simp only [hdig, h_ctx_js2_input_eq, Bool.and_eq_true]
  exact ⟨⟨(bn_eq_iff _ _).mpr rfl, rfl⟩, (bn_eq_iff _ _).mpr dom_js2_deployed⟩

end essey_v4_digest_specs.Pool_builders_Proofs
export essey_v4_digest_specs.Pool_builders_Proofs (h_ctx_js2_correct)
