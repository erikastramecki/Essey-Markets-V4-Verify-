-- sui-lean:proof-source v1
import essey_v4_digest_specs.Builders

-- sui-lean:obligation-fingerprint v1 name=ctx2_correct sha256=1ce7935eddc8d193188ce1baad06a59def1b33ce464c30a9308a1a29828d521b
namespace essey_v4_digest_specs.Builders_Proofs

open essey_v4_digest_specs.Builders

theorem ctx2_tag : essey_v4.Domains.dom_v4ctx2 = large_uint_u256_122646705062530213699942450 := by
  apply BoundedNat.ext
  rw [essey_v4.Domains.dom_v4ctx2, essey_v4.Domains.large_uint_u256_122646705062530213699942450_val, large_uint_u256_122646705062530213699942450_val]

/-- The hash input of `digests::ctx2`, element by element. -/
theorem ctx2_input_eq (h_dir_ab h_dir_ba : BoundedNat (2^256)) (now_s grid_start_s : BoundedNat (2^64)) (ext slot keeper_x keeper_y h1 fault_root : BoundedNat (2^256)) :
    ctx2_input h_dir_ab h_dir_ba now_s grid_start_s ext slot keeper_x keeper_y h1 fault_root = [
      essey_v4.Domains.dom_v4ctx2, h_dir_ab, h_dir_ba, BoundedNat.convert now_s, BoundedNat.convert grid_start_s,
      ext, slot, keeper_x, keeper_y, h1, fault_root, (0 : BoundedNat (2^256))] := by
  rw [ctx2_tag]
  rfl

theorem ctx2_correct (h_dir_ab : BoundedNat (2^256)) (h_dir_ba : BoundedNat (2^256)) (now_s : BoundedNat (2^64)) (grid_start_s : BoundedNat (2^64)) (ext : BoundedNat (2^256)) (slot : BoundedNat (2^256)) (keeper_x : BoundedNat (2^256)) (keeper_y : BoundedNat (2^256)) (h1 : BoundedNat (2^256)) (fault_root : BoundedNat (2^256)) : essey_v4_digest_specs.Builders.ctx2_correct h_dir_ab h_dir_ba now_s grid_start_s ext slot keeper_x keeper_y h1 fault_root := by
  unfold essey_v4_digest_specs.Builders.ctx2_correct
  intro _
  have hdig : essey_v4.Digests.ctx2 h_dir_ab h_dir_ba now_s grid_start_s ext slot keeper_x keeper_y h1 fault_root =
      Poseidon.poseidon_bn254 (ctx2_input h_dir_ab h_dir_ba now_s grid_start_s ext slot keeper_x keeper_y h1 fault_root) := by
    rw [ctx2_input_eq]
    rfl
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold ctx2_spec.ensures
  simp only [hdig, ctx2_input_eq, Bool.and_eq_true]
  exact ⟨⟨(bn_eq_iff _ _).mpr rfl, rfl⟩, (bn_eq_iff _ _).mpr rfl⟩

end essey_v4_digest_specs.Builders_Proofs
export essey_v4_digest_specs.Builders_Proofs (ctx2_correct)
