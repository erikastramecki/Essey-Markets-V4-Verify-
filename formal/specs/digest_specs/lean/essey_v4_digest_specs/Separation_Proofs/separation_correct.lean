-- sui-lean:proof-source v1
import essey_v4_digest_specs.Separation

-- sui-lean:obligation-fingerprint v1 name=separation_correct sha256=ebee4cc6fc22daf36c85b3f220040b052585e9122929ad2e8839cb91cb53b6ed
namespace essey_v4_digest_specs.Separation_Proofs

open essey_v4_digest_specs.Separation

/-- Inputs whose lengths read differently are apart. -/
theorem apart_of_length {p l : List (BoundedNat (2^256))}
    (h : BoundedNat.neq (MoveVector.length (BoundedNat (2^256)) p) (MoveVector.length (BoundedNat (2^256)) l) = true) :
    apart p l = true := by
  unfold apart
  simp only [h, ↓reduceIte]

/-- Inputs whose first elements are different numbers are apart. -/
theorem apart_of_head {a b : BoundedNat (2^256)} {xs ys : List (BoundedNat (2^256))} (h : a.val ≠ b.val) :
    apart (a :: xs) (b :: ys) = true := by
  have hh : BoundedNat.neq (MoveVector.borrow (BoundedNat (2^256)) (a :: xs) (0 : BoundedNat (2^64)))
      (MoveVector.borrow (BoundedNat (2^256)) (b :: ys) (0 : BoundedNat (2^64))) = true := (bn_neq_iff _ _).mpr h
  unfold apart
  simp only [hh, ite_self]

/-- The first elements of the inputs that share a length, and of `delivery` (whose length is its argument's plus
one) against every other input: 24 pairs of different numbers. The other 81 pairs differ in length. -/
theorem dep_ne_prices : (essey_v4_digest_specs.Pool_builders.large_uint_u256_7310313283828082032).val ≠ (essey_v4_digest_specs.Builders.large_uint_u256_1871440201759799406712).val := by
  rw [
    essey_v4_digest_specs.Pool_builders.large_uint_u256_7310313283828082032_val,
    essey_v4_digest_specs.Builders.large_uint_u256_1871440201759799406712_val]
  decide

theorem dep_ne_rows_l : (essey_v4_digest_specs.Pool_builders.large_uint_u256_7310313283828082032).val ≠ (essey_v4.Domains.dom_v4l).val := by
  rw [
    essey_v4_digest_specs.Pool_builders.large_uint_u256_7310313283828082032_val, essey_v4.Domains.dom_v4l,
    essey_v4.Domains.large_uint_u256_7310313288124216428_val]
  decide

theorem dep_ne_rows_c : (essey_v4_digest_specs.Pool_builders.large_uint_u256_7310313283828082032).val ≠ (essey_v4.Domains.dom_v4c).val := by
  rw [
    essey_v4_digest_specs.Pool_builders.large_uint_u256_7310313283828082032_val, essey_v4.Domains.dom_v4c,
    essey_v4.Domains.large_uint_u256_7310313288124216419_val]
  decide

theorem dep_ne_delivery : (essey_v4_digest_specs.Pool_builders.large_uint_u256_7310313283828082032).val ≠ (essey_v4_digest_specs.Builders.large_uint_u256_7310313288124216420).val := by
  rw [
    essey_v4_digest_specs.Pool_builders.large_uint_u256_7310313283828082032_val,
    essey_v4_digest_specs.Builders.large_uint_u256_7310313288124216420_val]
  decide

theorem out_ne_dir : (essey_v4_digest_specs.Pool_builders.large_uint_u256_7310313283828478831).val ≠ (essey_v4_digest_specs.Builders.large_uint_u256_479088691650508647328114).val := by
  rw [
    essey_v4_digest_specs.Pool_builders.large_uint_u256_7310313283828478831_val,
    essey_v4_digest_specs.Builders.large_uint_u256_479088691650508647328114_val]
  decide

theorem out_ne_delivery : (essey_v4_digest_specs.Pool_builders.large_uint_u256_7310313283828478831).val ≠ (essey_v4_digest_specs.Builders.large_uint_u256_7310313288124216420).val := by
  rw [
    essey_v4_digest_specs.Pool_builders.large_uint_u256_7310313283828478831_val,
    essey_v4_digest_specs.Builders.large_uint_u256_7310313288124216420_val]
  decide

theorem js_ne_delivery : (essey_v4_digest_specs.Pool_builders.large_uint_u256_28555911264954995).val ≠ (essey_v4_digest_specs.Builders.large_uint_u256_7310313288124216420).val := by
  rw [
    essey_v4_digest_specs.Pool_builders.large_uint_u256_28555911264954995_val,
    essey_v4_digest_specs.Builders.large_uint_u256_7310313288124216420_val]
  decide

theorem js2_ne_cfg : (essey_v4_digest_specs.Pool_builders.large_uint_u256_7310313288123446066).val ≠ (essey_v4_digest_specs.Builders.large_uint_u256_479088691650496836101735).val := by
  rw [
    essey_v4_digest_specs.Pool_builders.large_uint_u256_7310313288123446066_val,
    essey_v4_digest_specs.Builders.large_uint_u256_479088691650496836101735_val]
  decide

theorem js2_ne_ctx2 : (essey_v4_digest_specs.Pool_builders.large_uint_u256_7310313288123446066).val ≠ (essey_v4_digest_specs.Builders.large_uint_u256_122646705062530213699942450).val := by
  rw [
    essey_v4_digest_specs.Pool_builders.large_uint_u256_7310313288123446066_val,
    essey_v4_digest_specs.Builders.large_uint_u256_122646705062530213699942450_val]
  decide

theorem js2_ne_delivery : (essey_v4_digest_specs.Pool_builders.large_uint_u256_7310313288123446066).val ≠ (essey_v4_digest_specs.Builders.large_uint_u256_7310313288124216420).val := by
  rw [
    essey_v4_digest_specs.Pool_builders.large_uint_u256_7310313288123446066_val,
    essey_v4_digest_specs.Builders.large_uint_u256_7310313288124216420_val]
  decide

theorem mctx_ne_delivery : (essey_v4_digest_specs.Membership_ctx.large_uint_u256_1871440201759651492984).val ≠ (essey_v4_digest_specs.Builders.large_uint_u256_7310313288124216420).val := by
  rw [
    essey_v4_digest_specs.Membership_ctx.large_uint_u256_1871440201759651492984_val,
    essey_v4_digest_specs.Builders.large_uint_u256_7310313288124216420_val]
  decide

theorem venue_ne_delivery : (essey_v4_digest_specs.Builders.large_uint_u256_479088691650509470070117).val ≠ (essey_v4_digest_specs.Builders.large_uint_u256_7310313288124216420).val := by
  rw [
    essey_v4_digest_specs.Builders.large_uint_u256_479088691650509470070117_val,
    essey_v4_digest_specs.Builders.large_uint_u256_7310313288124216420_val]
  decide

theorem cfg_ne_ctx2 : (essey_v4_digest_specs.Builders.large_uint_u256_479088691650496836101735).val ≠ (essey_v4_digest_specs.Builders.large_uint_u256_122646705062530213699942450).val := by
  rw [
    essey_v4_digest_specs.Builders.large_uint_u256_479088691650496836101735_val,
    essey_v4_digest_specs.Builders.large_uint_u256_122646705062530213699942450_val]
  decide

theorem cfg_ne_delivery : (essey_v4_digest_specs.Builders.large_uint_u256_479088691650496836101735).val ≠ (essey_v4_digest_specs.Builders.large_uint_u256_7310313288124216420).val := by
  rw [
    essey_v4_digest_specs.Builders.large_uint_u256_479088691650496836101735_val,
    essey_v4_digest_specs.Builders.large_uint_u256_7310313288124216420_val]
  decide

theorem prices_ne_rows_l : (essey_v4_digest_specs.Builders.large_uint_u256_1871440201759799406712).val ≠ (essey_v4.Domains.dom_v4l).val := by
  rw [
    essey_v4_digest_specs.Builders.large_uint_u256_1871440201759799406712_val, essey_v4.Domains.dom_v4l,
    essey_v4.Domains.large_uint_u256_7310313288124216428_val]
  decide

theorem prices_ne_rows_c : (essey_v4_digest_specs.Builders.large_uint_u256_1871440201759799406712).val ≠ (essey_v4.Domains.dom_v4c).val := by
  rw [
    essey_v4_digest_specs.Builders.large_uint_u256_1871440201759799406712_val, essey_v4.Domains.dom_v4c,
    essey_v4.Domains.large_uint_u256_7310313288124216419_val]
  decide

theorem prices_ne_delivery : (essey_v4_digest_specs.Builders.large_uint_u256_1871440201759799406712).val ≠ (essey_v4_digest_specs.Builders.large_uint_u256_7310313288124216420).val := by
  rw [
    essey_v4_digest_specs.Builders.large_uint_u256_1871440201759799406712_val,
    essey_v4_digest_specs.Builders.large_uint_u256_7310313288124216420_val]
  decide

theorem ctx_ne_delivery : (essey_v4_digest_specs.Builders.large_uint_u256_479088691650508647265400).val ≠ (essey_v4_digest_specs.Builders.large_uint_u256_7310313288124216420).val := by
  rw [
    essey_v4_digest_specs.Builders.large_uint_u256_479088691650508647265400_val,
    essey_v4_digest_specs.Builders.large_uint_u256_7310313288124216420_val]
  decide

theorem dir_ne_delivery : (essey_v4_digest_specs.Builders.large_uint_u256_479088691650508647328114).val ≠ (essey_v4_digest_specs.Builders.large_uint_u256_7310313288124216420).val := by
  rw [
    essey_v4_digest_specs.Builders.large_uint_u256_479088691650508647328114_val,
    essey_v4_digest_specs.Builders.large_uint_u256_7310313288124216420_val]
  decide

theorem ctx2_ne_delivery : (essey_v4_digest_specs.Builders.large_uint_u256_122646705062530213699942450).val ≠ (essey_v4_digest_specs.Builders.large_uint_u256_7310313288124216420).val := by
  rw [
    essey_v4_digest_specs.Builders.large_uint_u256_122646705062530213699942450_val,
    essey_v4_digest_specs.Builders.large_uint_u256_7310313288124216420_val]
  decide

theorem rows_l_ne_rows_c : (essey_v4.Domains.dom_v4l).val ≠ (essey_v4.Domains.dom_v4c).val := by
  rw [
    essey_v4.Domains.dom_v4l, essey_v4.Domains.large_uint_u256_7310313288124216428_val, essey_v4.Domains.dom_v4c,
    essey_v4.Domains.large_uint_u256_7310313288124216419_val]
  decide

theorem rows_l_ne_delivery : (essey_v4.Domains.dom_v4l).val ≠ (essey_v4_digest_specs.Builders.large_uint_u256_7310313288124216420).val := by
  rw [
    essey_v4.Domains.dom_v4l, essey_v4.Domains.large_uint_u256_7310313288124216428_val,
    essey_v4_digest_specs.Builders.large_uint_u256_7310313288124216420_val]
  decide

theorem rows_c_ne_delivery : (essey_v4.Domains.dom_v4c).val ≠ (essey_v4_digest_specs.Builders.large_uint_u256_7310313288124216420).val := by
  rw [
    essey_v4.Domains.dom_v4c, essey_v4.Domains.large_uint_u256_7310313288124216419_val,
    essey_v4_digest_specs.Builders.large_uint_u256_7310313288124216420_val]
  decide

theorem delivery_ne_inner_a : (essey_v4_digest_specs.Builders.large_uint_u256_7310313288124216420).val ≠ (essey_v4_digest_specs.Inner.large_uint_u256_7310313288124216427).val := by
  rw [
    essey_v4_digest_specs.Builders.large_uint_u256_7310313288124216420_val,
    essey_v4_digest_specs.Inner.large_uint_u256_7310313288124216427_val]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem separation_correct (dep : (List (BoundedNat (2^256)))) (out : (List (BoundedNat (2^256)))) (js : (List (BoundedNat (2^256)))) (js2 : (List (BoundedNat (2^256)))) (mctx : (List (BoundedNat (2^256)))) (market : _root_.Object.ID) (pool_l : _root_.Object.ID) (pool_c : _root_.Object.ID) (fee_commit_l : BoundedNat (2^256)) (cfg_ver_l : BoundedNat (2^64)) (fee_commit_c : BoundedNat (2^256)) (cfg_ver_c : BoundedNat (2^64)) (liq_bps : BoundedNat (2^64)) (bonus_bps : BoundedNat (2^64)) (keeper_liq_bps : BoundedNat (2^64)) (keeper_default_bps : BoundedNat (2^64)) (c_dec : BoundedNat (2^8)) (l_dec : BoundedNat (2^8)) (hb_gap_s : BoundedNat (2^64)) (p_down : BoundedNat (2^64)) (p_up_spot : BoundedNat (2^64)) (p_up_ema : BoundedNat (2^64)) (floors : (List (BoundedNat (2^64)))) (expo : BoundedNat (2^8)) (venue1 : BoundedNat (2^256)) (now_s1 : BoundedNat (2^64)) (grid_start_s1 : BoundedNat (2^64)) (h_px1 : BoundedNat (2^256)) (h_market1 : BoundedNat (2^256)) (ltv_now1 : BoundedNat (2^64)) (ext1 : BoundedNat (2^256)) (slot1 : BoundedNat (2^256)) (keeper_x1 : BoundedNat (2^256)) (keeper_y1 : BoundedNat (2^256)) (h11 : BoundedNat (2^256)) (venue2 : BoundedNat (2^256)) (h_px2 : BoundedNat (2^256)) (h_market2 : BoundedNat (2^256)) (ltv_now2 : BoundedNat (2^64)) (h_dir_ab : BoundedNat (2^256)) (h_dir_ba : BoundedNat (2^256)) (now_s3 : BoundedNat (2^64)) (grid_start_s3 : BoundedNat (2^64)) (ext3 : BoundedNat (2^256)) (slot3 : BoundedNat (2^256)) (keeper_x3 : BoundedNat (2^256)) (keeper_y3 : BoundedNat (2^256)) (h13 : BoundedNat (2^256)) (fault_root : BoundedNat (2^256)) (root_l : BoundedNat (2^256)) (nulls_l : (List (BoundedNat (2^256)))) (leaves_l : (List (BoundedNat (2^256)))) (root_c : BoundedNat (2^256)) (nulls_c : (List (BoundedNat (2^256)))) (leaves_c : (List (BoundedNat (2^256)))) (d : (List (BoundedNat (2^256)))) (c1 : (List (BoundedNat (2^256)))) : essey_v4_digest_specs.Separation.separation_correct dep out js js2 mctx market pool_l pool_c fee_commit_l cfg_ver_l fee_commit_c cfg_ver_c liq_bps bonus_bps keeper_liq_bps keeper_default_bps c_dec l_dec hb_gap_s p_down p_up_spot p_up_ema floors expo venue1 now_s1 grid_start_s1 h_px1 h_market1 ltv_now1 ext1 slot1 keeper_x1 keeper_y1 h11 venue2 h_px2 h_market2 ltv_now2 h_dir_ab h_dir_ba now_s3 grid_start_s3 ext3 slot3 keeper_x3 keeper_y3 h13 fault_root root_l nulls_l leaves_l root_c nulls_c leaves_c d c1 := by
  unfold essey_v4_digest_specs.Separation.separation_correct
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold separation_spec.ensures
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨apart_of_length (by rfl),
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_head dep_ne_prices⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_head dep_ne_rows_l⟩,
    apart_of_head dep_ne_rows_c⟩,
    apart_of_head dep_ne_delivery⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_head out_ne_dir⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_head out_ne_delivery⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_head js_ne_delivery⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_head js2_ne_cfg⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_head js2_ne_ctx2⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_head js2_ne_delivery⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_head mctx_ne_delivery⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_head venue_ne_delivery⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_head cfg_ne_ctx2⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_head cfg_ne_delivery⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_head prices_ne_rows_l⟩,
    apart_of_head prices_ne_rows_c⟩,
    apart_of_head prices_ne_delivery⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_head ctx_ne_delivery⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_head dir_ne_delivery⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_length (by rfl)⟩,
    apart_of_head ctx2_ne_delivery⟩,
    apart_of_length (by rfl)⟩,
    apart_of_head rows_l_ne_rows_c⟩,
    apart_of_head rows_l_ne_delivery⟩,
    apart_of_length (by rfl)⟩,
    apart_of_head rows_c_ne_delivery⟩,
    apart_of_length (by rfl)⟩,
    apart_of_head delivery_ne_inner_a⟩

end essey_v4_digest_specs.Separation_Proofs
export essey_v4_digest_specs.Separation_Proofs (separation_correct)
