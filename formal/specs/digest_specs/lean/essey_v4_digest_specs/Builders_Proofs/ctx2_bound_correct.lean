-- sui-lean:proof-source v1
import essey_v4_digest_specs.Builders

-- sui-lean:obligation-fingerprint v1 name=ctx2_bound_correct sha256=1f8de731fc785e67e534023c7d9380b3acae9571e5087e5472c4ad75abece6c7
namespace essey_v4_digest_specs.Builders_Proofs

open essey_v4_digest_specs.Builders

theorem u64_word_inj (a b : BoundedNat (2^64))
    (h : (BoundedNat.convert a : BoundedNat (2^256)) = BoundedNat.convert b) : a = b := by
  apply BoundedNat.ext
  have ha := BoundedNat.convert_val_of_bound_le (bound_to := 2^256) a (by decide)
  have hb := BoundedNat.convert_val_of_bound_le (bound_to := 2^256) b (by decide)
  rw [← ha, ← hb, h]

/-- D3 for `ctx2`: the hash input determines every argument. -/
theorem ctx2_input_inj (h_dir_ab h_dir_ba : BoundedNat (2^256)) (now_s grid_start_s : BoundedNat (2^64)) (ext slot keeper_x keeper_y h1 fault_root : BoundedNat (2^256))
    (h_dir_ab2 h_dir_ba2 : BoundedNat (2^256)) (now_s2 grid_start_s2 : BoundedNat (2^64)) (ext2 slot2 keeper_x2 keeper_y2 h12 fault_root2 : BoundedNat (2^256))
    (h : ctx2_input h_dir_ab h_dir_ba now_s grid_start_s ext slot keeper_x keeper_y h1 fault_root =
      ctx2_input h_dir_ab2 h_dir_ba2 now_s2 grid_start_s2 ext2 slot2 keeper_x2 keeper_y2 h12 fault_root2) :
    h_dir_ab = h_dir_ab2 ∧ h_dir_ba = h_dir_ba2 ∧ now_s = now_s2 ∧ grid_start_s = grid_start_s2 ∧ ext = ext2 ∧ slot
    = slot2 ∧ keeper_x = keeper_x2 ∧ keeper_y = keeper_y2 ∧ h1 = h12 ∧ fault_root = fault_root2 := by
  have h' : [
      large_uint_u256_122646705062530213699942450, h_dir_ab, h_dir_ba, BoundedNat.convert now_s, BoundedNat.convert
      grid_start_s, ext, slot, keeper_x, keeper_y, h1, fault_root, (0 : BoundedNat (2^256))] = [
      large_uint_u256_122646705062530213699942450, h_dir_ab2, h_dir_ba2, BoundedNat.convert now_s2,
      BoundedNat.convert grid_start_s2, ext2, slot2, keeper_x2, keeper_y2, h12, fault_root2, (0 : BoundedNat
      (2^256))] := h
  simp only [List.cons.injEq, and_true, true_and] at h'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h'
  exact ⟨h1, h2, u64_word_inj _ _ h3, u64_word_inj _ _ h4, h5, h6, h7, h8, h9, h10⟩

theorem ctx2_bound_correct (h_dir_ab : BoundedNat (2^256)) (h_dir_ba : BoundedNat (2^256)) (now_s : BoundedNat (2^64)) (grid_start_s : BoundedNat (2^64)) (ext : BoundedNat (2^256)) (slot : BoundedNat (2^256)) (keeper_x : BoundedNat (2^256)) (keeper_y : BoundedNat (2^256)) (h1 : BoundedNat (2^256)) (fault_root : BoundedNat (2^256)) (h_dir_ab2 : BoundedNat (2^256)) (h_dir_ba2 : BoundedNat (2^256)) (now_s2 : BoundedNat (2^64)) (grid_start_s2 : BoundedNat (2^64)) (ext2 : BoundedNat (2^256)) (slot2 : BoundedNat (2^256)) (keeper_x2 : BoundedNat (2^256)) (keeper_y2 : BoundedNat (2^256)) (h12 : BoundedNat (2^256)) (fault_root2 : BoundedNat (2^256)) : essey_v4_digest_specs.Builders.ctx2_bound_correct h_dir_ab h_dir_ba now_s grid_start_s ext slot keeper_x keeper_y h1 fault_root h_dir_ab2 h_dir_ba2 now_s2 grid_start_s2 ext2 slot2 keeper_x2 keeper_y2 h12 fault_root2 := by
  unfold essey_v4_digest_specs.Builders.ctx2_bound_correct ctx2_bound_spec.requires
  intro hreq
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := ctx2_input_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_of_beq (hreq ▸ rfl))
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold ctx2_bound_spec.ensures
  simp [BoundedNat.eq]

end essey_v4_digest_specs.Builders_Proofs
export essey_v4_digest_specs.Builders_Proofs (ctx2_bound_correct)
