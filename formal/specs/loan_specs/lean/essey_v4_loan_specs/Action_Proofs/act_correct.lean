-- sui-lean:proof-source v1
import essey_v4_loan_specs.Action
import Proofs.LoanAct

-- sui-lean:obligation-fingerprint v1 name=act_correct sha256=42e5344bf6a326a4ac61c00c2291b33b73b3cd7f83f2ac9ca44efdd4d403461c
namespace essey_v4_loan_specs.Action_Proofs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem act_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (book : (Mutation _root_.essey_v4.State_book.StateBook)) (pool_l : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv1)))) (pool_c : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (m : (_root_.essey_v3_market.Market.Market t_tv0 t_tv1)) (r : _root_.essey_v3_market.Price.Reading) (cfg_l : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv1)) (cfg_c : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv0)) (pass : _root_.essey_v4_membership.Membership.Membership) (proof : (List (BoundedNat (2^8)))) (st_root : BoundedNat (2^256)) (st_null : BoundedNat (2^256)) (st_leaf : BoundedNat (2^256)) (root_l : BoundedNat (2^256)) (nulls_l : (List (BoundedNat (2^256)))) (leaves_l : (List (BoundedNat (2^256)))) (encs_l : (List (List (BoundedNat (2^8))))) (root_c : BoundedNat (2^256)) (nulls_c : (List (BoundedNat (2^256)))) (leaves_c : (List (BoundedNat (2^256)))) (encs_c : (List (List (BoundedNat (2^8))))) (delivery : (List (BoundedNat (2^256)))) (h1 : BoundedNat (2^256)) (p_down : BoundedNat (2^64)) (p_up_spot : BoundedNat (2^64)) (p_up_ema : BoundedNat (2^64)) (now_s : BoundedNat (2^64)) (blobs : (List (List (BoundedNat (2^8))))) (clock : _root_.Clock.Clock) (world : World) : essey_v4_loan_specs.Action.act_correct t_tv0 t_tv1 book pool_l pool_c m r cfg_l cfg_c pass proof st_root st_null st_leaf root_l nulls_l leaves_l encs_l root_c nulls_c leaves_c encs_c delivery h1 p_down p_up_spot p_up_ema now_s blobs clock world := by
  unfold essey_v4_loan_specs.Action.act_correct
  intro hna
  have hno : essey_v4.Action.act.aborts t_tv0 t_tv1 book pool_l pool_c m r cfg_l cfg_c pass proof st_root st_null st_leaf root_l nulls_l leaves_l encs_l root_c nulls_c leaves_c encs_c delivery h1 p_down p_up_spot p_up_ema now_s blobs clock world = .NoAbort := by
    revert hna
    cases essey_v4.Action.act.aborts t_tv0 t_tv1 book pool_l pool_c m r cfg_l cfg_c pass proof st_root st_null st_leaf root_l nulls_l leaves_l encs_l root_c nulls_c leaves_c encs_c delivery h1 p_down p_up_spot p_up_ema now_s blobs clock world <;> simp
  have hv := Proofs.LoanAct.Call.verified (⟨book, pool_l, pool_c, m, r, cfg_l, cfg_c, pass, proof, st_root, st_null, st_leaf, root_l, nulls_l, leaves_l, encs_l, root_c, nulls_c, leaves_c, encs_c, delivery, h1, p_down, p_up_spot, p_up_ema, now_s, blobs, clock, world⟩ : Proofs.LoanAct.Call t_tv0 t_tv1) hno
  obtain ⟨_, _, hsp, hlf, hrec⟩ := Proofs.LoanAct.Call.book_effect
    (⟨book, pool_l, pool_c, m, r, cfg_l, cfg_c, pass, proof, st_root, st_null, st_leaf, root_l, nulls_l, leaves_l, encs_l, root_c, nulls_c, leaves_c, encs_c, delivery, h1, p_down, p_up_spot, p_up_ema, now_s, blobs, clock, world⟩ : Proofs.LoanAct.Call t_tv0 t_tv1) hno
  obtain ⟨_, _, _, _, bl, bc, l0, l1, c0, c1⟩ := Proofs.LoanAct.Call.pools_effect
    (⟨book, pool_l, pool_c, m, r, cfg_l, cfg_c, pass, proof, st_root, st_null, st_leaf, root_l, nulls_l, leaves_l, encs_l, root_c, nulls_c, leaves_c, encs_c, delivery, h1, p_down, p_up_spot, p_up_ema, now_s, blobs, clock, world⟩ : Proofs.LoanAct.Call t_tv0 t_tv1) hno
  have hw := Proofs.LoanAct.Call.checked_publics_world
    (⟨book, pool_l, pool_c, m, r, cfg_l, cfg_c, pass, proof, st_root, st_null, st_leaf, root_l, nulls_l, leaves_l, encs_l, root_c, nulls_c, leaves_c, encs_c, delivery, h1, p_down, p_up_spot, p_up_ema, now_s, blobs, clock, world⟩ : Proofs.LoanAct.Call t_tv0 t_tv1)
  obtain ⟨rd, rh, ro, re, rwd, rf, _⟩ := Proofs.BookSpend.record_of_borrow _ st_leaf _ _ hrec
  unfold Proofs.BookSpend.Spent at hsp
  unfold Proofs.BookSpend.Leafed at hlf
  dsimp only [Proofs.LoanAct.Call.publics, Proofs.LoanAct.Call.run, Proofs.LoanAct.Call.outer] at hv hsp hlf hw
  dsimp only [Proofs.LoanAct.Call.publics, Proofs.LoanAct.Call.run, Proofs.LoanAct.Call.outer] at rd rh ro re rwd rf
  dsimp only [Proofs.LoanAct.Call.run] at bl bc l0 l1 c0 c1
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_loan_specs.Action.act_spec.ensures
  simp only [hw, Proofs.LoanAct.parse_for_world, Proofs.BookSpend.is_spent_world,
    Proofs.BookSpend.has_leaf_world, rwd]
  simp [hv, hsp, hlf, rd, rh, ro, re, rf, bl, bc, Proofs.BookSpend.recordOf,
    essey_v4_pool.Pool.balance_value_for_spec, BoundedNat.eq]
  exact ⟨⟨l0, l1⟩, c0, c1⟩

end essey_v4_loan_specs.Action_Proofs
export essey_v4_loan_specs.Action_Proofs (act_correct)
