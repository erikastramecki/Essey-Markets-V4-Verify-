-- sui-lean:proof-source v1
import essey_v4_digest_specs.Builders

-- sui-lean:obligation-fingerprint v1 name=same_length_correct sha256=69afa552a9b914582de2a35c454281dd1a0d2f407c81399dcb1071513f3e2f89
namespace essey_v4_digest_specs.Builders_Proofs

open essey_v4_digest_specs.Builders

theorem val_ne {a b : BoundedNat (2^256)} (h : a.val ≠ b.val) : a ≠ b := fun e => h (e ▸ rfl)

theorem px_ne_v4l : large_uint_u256_1871440201759799406712 ≠ essey_v4.Domains.dom_v4l := by
  apply val_ne
  rw [
    large_uint_u256_1871440201759799406712_val, essey_v4.Domains.dom_v4l,
    essey_v4.Domains.large_uint_u256_7310313288124216428_val]
  decide

theorem px_ne_v4c : large_uint_u256_1871440201759799406712 ≠ essey_v4.Domains.dom_v4c := by
  apply val_ne
  rw [
    large_uint_u256_1871440201759799406712_val, essey_v4.Domains.dom_v4c,
    essey_v4.Domains.large_uint_u256_7310313288124216419_val]
  decide

theorem v4l_ne_v4c : essey_v4.Domains.dom_v4l ≠ essey_v4.Domains.dom_v4c := by
  apply val_ne
  rw [essey_v4.Domains.dom_v4l, essey_v4.Domains.large_uint_u256_7310313288124216428_val,
    essey_v4.Domains.dom_v4c, essey_v4.Domains.large_uint_u256_7310313288124216419_val]
  decide

theorem stcfg_ne_ctx2 : large_uint_u256_479088691650496836101735 ≠ large_uint_u256_122646705062530213699942450 := by
  apply val_ne
  rw [
    large_uint_u256_479088691650496836101735_val, large_uint_u256_122646705062530213699942450_val]
  decide

/-- Two vectors with different first elements are different. -/
theorem head_ne {a b : BoundedNat (2^256)} {xs ys : List (BoundedNat (2^256))} (h : a ≠ b) :
    (a :: xs != b :: ys) = true :=
  bne_iff_ne.mpr fun e => h (List.cons.inj e).1

/-- D2: how long each tagged hash input of the loan package is. Inputs of different length are different vectors. -/
theorem input_lengths (id : Object.ID) (w : BoundedNat (2^256)) (u : BoundedNat (2^64)) (b : BoundedNat (2^8))
    (us : List (BoundedNat (2^64))) (ws d : List (BoundedNat (2^256))) :
    (venue_input id id id).length = 4 ∧ (dir_input w w w u).length = 5 ∧
      (prices_input u u u us b).length = 8 ∧ (pool_rows_input w w ws ws).length = 8 ∧
      (market_cfg_input w u w u u u u u b b u).length = 12 ∧ (ctx2_input w w u u w w w w w w).length = 12 ∧
      (ctx_input w u u w w u w w w w w).length = 13 ∧ (delivery_input d).length = d.length + 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by show ([_] ++ d).length = _; simp⟩

theorem same_length_correct (p_down : BoundedNat (2^64)) (p_up_spot : BoundedNat (2^64)) (p_up_ema : BoundedNat (2^64)) (floors : (List (BoundedNat (2^64)))) (expo : BoundedNat (2^8)) (root_l : BoundedNat (2^256)) (nulls_l : (List (BoundedNat (2^256)))) (leaves_l : (List (BoundedNat (2^256)))) (root_c : BoundedNat (2^256)) (nulls_c : (List (BoundedNat (2^256)))) (leaves_c : (List (BoundedNat (2^256)))) (fee_commit_l : BoundedNat (2^256)) (cfg_ver_l : BoundedNat (2^64)) (fee_commit_c : BoundedNat (2^256)) (cfg_ver_c : BoundedNat (2^64)) (liq_bps : BoundedNat (2^64)) (bonus_bps : BoundedNat (2^64)) (keeper_liq_bps : BoundedNat (2^64)) (keeper_default_bps : BoundedNat (2^64)) (c_dec : BoundedNat (2^8)) (l_dec : BoundedNat (2^8)) (hb_gap_s : BoundedNat (2^64)) (h_dir_ab : BoundedNat (2^256)) (h_dir_ba : BoundedNat (2^256)) (now_s : BoundedNat (2^64)) (grid_start_s : BoundedNat (2^64)) (ext : BoundedNat (2^256)) (slot : BoundedNat (2^256)) (keeper_x : BoundedNat (2^256)) (keeper_y : BoundedNat (2^256)) (h1 : BoundedNat (2^256)) (fault_root : BoundedNat (2^256)) : essey_v4_digest_specs.Builders.same_length_correct p_down p_up_spot p_up_ema floors expo root_l nulls_l leaves_l root_c nulls_c leaves_c fee_commit_l cfg_ver_l fee_commit_c cfg_ver_c liq_bps bonus_bps keeper_liq_bps keeper_default_bps c_dec l_dec hb_gap_s h_dir_ab h_dir_ba now_s grid_start_s ext slot keeper_x keeper_y h1 fault_root := by
  unfold essey_v4_digest_specs.Builders.same_length_correct
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold same_length_spec.ensures
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨head_ne px_ne_v4l, head_ne px_ne_v4c⟩, head_ne v4l_ne_v4c⟩, head_ne stcfg_ne_ctx2⟩

end essey_v4_digest_specs.Builders_Proofs
export essey_v4_digest_specs.Builders_Proofs (same_length_correct)
