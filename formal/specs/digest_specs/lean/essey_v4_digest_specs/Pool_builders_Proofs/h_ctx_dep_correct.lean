-- sui-lean:proof-source v1
import essey_v4_digest_specs.Pool_builders

-- sui-lean:obligation-fingerprint v1 name=h_ctx_dep_correct sha256=07c230a125ddca3acbbfede500d40a10b9b74419aca27780e29529af06b4f511
namespace essey_v4_digest_specs.Pool_builders_Proofs

open essey_v4_digest_specs.Pool_builders

theorem h_ctx_dep_tag : essey_v3_config.Domains.dom_dep = large_uint_u256_7310313283828082032 := by
  apply BoundedNat.ext
  rw [essey_v3_config.Domains.dom_dep, essey_v3_config.Domains.large_uint_u256_7310313283828082032_val, large_uint_u256_7310313283828082032_val]

/-- The hash input of `pool::h_ctx_dep`, element by element. -/
theorem h_ctx_dep_input_eq (value base fee_commit eph_x eph_y fee_ct cfg_version : BoundedNat (2^256)) :
    h_ctx_dep_input value base fee_commit eph_x eph_y fee_ct cfg_version = [
      essey_v3_config.Domains.dom_dep, value, base, fee_commit, eph_x, eph_y, fee_ct, cfg_version] := by
  rw [h_ctx_dep_tag]
  rfl

theorem h_ctx_dep_correct (value : BoundedNat (2^256)) (base : BoundedNat (2^256)) (fee_commit : BoundedNat (2^256)) (eph_x : BoundedNat (2^256)) (eph_y : BoundedNat (2^256)) (fee_ct : BoundedNat (2^256)) (cfg_version : BoundedNat (2^256)) : essey_v4_digest_specs.Pool_builders.h_ctx_dep_correct value base fee_commit eph_x eph_y fee_ct cfg_version := by
  unfold essey_v4_digest_specs.Pool_builders.h_ctx_dep_correct
  intro _
  have hdig : essey_v4_pool.Pool.h_ctx_dep value base fee_commit eph_x eph_y fee_ct cfg_version =
      Poseidon.poseidon_bn254 (h_ctx_dep_input value base fee_commit eph_x eph_y fee_ct cfg_version) := by
    rw [h_ctx_dep_input_eq]
    rfl
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold h_ctx_dep_spec.ensures
  simp only [hdig, h_ctx_dep_input_eq, Bool.and_eq_true]
  exact ⟨⟨(bn_eq_iff _ _).mpr rfl, rfl⟩, (bn_eq_iff _ _).mpr rfl⟩

end essey_v4_digest_specs.Pool_builders_Proofs
export essey_v4_digest_specs.Pool_builders_Proofs (h_ctx_dep_correct)
