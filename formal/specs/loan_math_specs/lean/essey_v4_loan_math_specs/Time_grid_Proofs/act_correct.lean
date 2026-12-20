-- sui-lean:proof-source v1
import essey_v4_loan_math_specs.Time_grid
import Proofs.TimeGrid

-- sui-lean:obligation-fingerprint v1 name=act_correct sha256=9011e4ddac0804307ed669eb0a34511bcbc0d980ae180a1850f103a1b3d4ba9c
namespace essey_v4_loan_math_specs.Time_grid_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem act_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (book : (Mutation _root_.essey_v4.State_book.StateBook)) (pool_l : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv1)))) (pool_c : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (m : (_root_.essey_v3_market.Market.Market t_tv0 t_tv1)) (r : _root_.essey_v3_market.Price.Reading) (cfg_l : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv1)) (cfg_c : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv0)) (pass : _root_.essey_v4_membership.Membership.Membership) (proof : (List (BoundedNat (2^8)))) (st_root : BoundedNat (2^256)) (st_null : BoundedNat (2^256)) (st_leaf : BoundedNat (2^256)) (root_l : BoundedNat (2^256)) (nulls_l : (List (BoundedNat (2^256)))) (leaves_l : (List (BoundedNat (2^256)))) (encs_l : (List (List (BoundedNat (2^8))))) (root_c : BoundedNat (2^256)) (nulls_c : (List (BoundedNat (2^256)))) (leaves_c : (List (BoundedNat (2^256)))) (encs_c : (List (List (BoundedNat (2^8))))) (delivery : (List (BoundedNat (2^256)))) (h1 : BoundedNat (2^256)) (p_down : BoundedNat (2^64)) (p_up_spot : BoundedNat (2^64)) (p_up_ema : BoundedNat (2^64)) (now_s : BoundedNat (2^64)) (blobs : (List (List (BoundedNat (2^8))))) (clock : _root_.Clock.Clock) (world : World) : essey_v4_loan_math_specs.Time_grid.act_correct t_tv0 t_tv1 book pool_l pool_c m r cfg_l cfg_c pass proof st_root st_null st_leaf root_l nulls_l leaves_l encs_l root_c nulls_c leaves_c encs_c delivery h1 p_down p_up_spot p_up_ema now_s blobs clock world :=
  by
  unfold essey_v4_loan_math_specs.Time_grid.act_correct
  intro hna
  have hno : essey_v4.Action.act.aborts t_tv0 t_tv1 book pool_l pool_c m r cfg_l cfg_c pass proof st_root st_null st_leaf root_l nulls_l leaves_l encs_l root_c nulls_c leaves_c encs_c delivery h1 p_down p_up_spot p_up_ema now_s blobs clock world = .NoAbort := by
    revert hna
    cases essey_v4.Action.act.aborts t_tv0 t_tv1 book pool_l pool_c m r cfg_l cfg_c pass proof st_root st_null st_leaf root_l nulls_l leaves_l encs_l root_c nulls_c leaves_c encs_c delivery h1 p_down p_up_spot p_up_ema now_s blobs clock world <;> simp
  obtain ⟨g1, g2, g3⟩ := (Proofs.TimeGrid.assert_now_returns_iff now_s clock).mp
    (Proofs.TimeGrid.act_checks_now _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hno)
  unfold Proofs.TimeGrid.clockS at g2 g3
  have v15 : (15 : BoundedNat (2^64)).val = 15 := rfl
  have v0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  have v1000 : (1000 : BoundedNat (2^64)).val = 1000 := rfl
  have v120 : (120 : BoundedNat (2^64)).val = 120 := rfl
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_loan_math_specs.Time_grid.act_now_spec.ensures
  generalize essey_v4.Action.act t_tv0 t_tv1 book pool_l pool_c m r cfg_l cfg_c pass proof st_root st_null st_leaf root_l nulls_l leaves_l encs_l root_c nulls_c leaves_c encs_c delivery h1 p_down p_up_spot p_up_ema now_s blobs clock world = res
  obtain ⟨o0, o1, o2, o3⟩ := res
  simp [BoundedNat.mod, BoundedNat.div, BoundedNat.sub, _root_.Clock.timestamp_ms, v15, v0, v1000, v120, g1, g2, g3]

end essey_v4_loan_math_specs.Time_grid_Proofs
export essey_v4_loan_math_specs.Time_grid_Proofs (act_correct)

