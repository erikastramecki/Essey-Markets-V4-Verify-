-- sui-lean:proof-source v1
import essey_v4_loan_specs.Action_unpriced
import Proofs.LoanEntries

-- sui-lean:obligation-fingerprint v1 name=act_unpriced_standin_correct sha256=b9b6fe6a5b7688548dcd630cdcc803b824f84afde54bd79059a729e3b96eff15
namespace essey_v4_loan_specs.Action_unpriced_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem act_unpriced_standin_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (book : (Mutation _root_.essey_v4.State_book.StateBook)) (pool_l : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv1)))) (pool_c : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (m : (_root_.essey_v3_market.Market.Market t_tv0 t_tv1)) (price : _root_.essey_v3_oracle_local.Standin.PriceInfoObject) (cfg_l : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv1)) (cfg_c : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv0)) (pass : _root_.essey_v4_membership.Membership.Membership) (proof : (List (BoundedNat (2^8)))) (st_root : BoundedNat (2^256)) (st_null : BoundedNat (2^256)) (st_leaf : BoundedNat (2^256)) (root_l : BoundedNat (2^256)) (nulls_l : (List (BoundedNat (2^256)))) (leaves_l : (List (BoundedNat (2^256)))) (encs_l : (List (List (BoundedNat (2^8))))) (root_c : BoundedNat (2^256)) (nulls_c : (List (BoundedNat (2^256)))) (leaves_c : (List (BoundedNat (2^256)))) (encs_c : (List (List (BoundedNat (2^8))))) (delivery : (List (BoundedNat (2^256)))) (h1 : BoundedNat (2^256)) (now_s : BoundedNat (2^64)) (blobs : (List (List (BoundedNat (2^8))))) (clock : _root_.Clock.Clock) (world : World) : essey_v4_loan_specs.Action_unpriced.act_unpriced_standin_correct t_tv0 t_tv1 book pool_l pool_c m price cfg_l cfg_c pass proof st_root st_null st_leaf root_l nulls_l leaves_l encs_l root_c nulls_c leaves_c encs_c delivery h1 now_s blobs clock world :=
  by
  unfold essey_v4_loan_specs.Action_unpriced.act_unpriced_standin_correct
  intro hna
  have hno : essey_v4.Action.act_unpriced_standin.aborts t_tv0 t_tv1 book pool_l pool_c m price cfg_l cfg_c pass proof st_root st_null st_leaf root_l nulls_l leaves_l encs_l root_c nulls_c leaves_c encs_c delivery h1 now_s blobs clock world = .NoAbort := by
    revert hna
    cases essey_v4.Action.act_unpriced_standin.aborts t_tv0 t_tv1 book pool_l pool_c m price cfg_l cfg_c pass proof st_root st_null st_leaf root_l nulls_l leaves_l encs_l root_c nulls_c leaves_c encs_c delivery h1 now_s blobs clock world <;> simp
  obtain ⟨hp, hv, hr⟩ := Proofs.LoanEntries.UnpricedCall.standin_ran (⟨book, pool_l, pool_c, m, price, cfg_l, cfg_c, pass, proof, st_root, st_null, st_leaf, root_l, nulls_l, leaves_l, encs_l, root_c, nulls_c, leaves_c, encs_c, delivery, h1, now_s, blobs, clock, world⟩ : Proofs.LoanEntries.UnpricedCall t_tv0 t_tv1 _root_.essey_v3_oracle_local.Standin.PriceInfoObject) hno
  have door := Proofs.LoanEntries.UnpricedCall.standin_open (⟨book, pool_l, pool_c, m, price, cfg_l, cfg_c, pass, proof, st_root, st_null, st_leaf, root_l, nulls_l, leaves_l, encs_l, root_c, nulls_c, leaves_c, encs_c, delivery, h1, now_s, blobs, clock, world⟩ : Proofs.LoanEntries.UnpricedCall t_tv0 t_tv1 _root_.essey_v3_oracle_local.Standin.PriceInfoObject) hno
  obtain ⟨_, _, hsp, hlf, hrec⟩ := Proofs.LoanEntries.Writes.book_effect hr
  obtain ⟨_, _, bl, bc, l0, l1, c0, c1⟩ := Proofs.LoanEntries.Writes.pools_effect hr
  obtain ⟨n1, n2, n3⟩ := Proofs.LoanEntries.assert_now_tests now_s clock
    (Proofs.LoanEntries.publics_of_checks_now _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp)
  have hw := Proofs.LoanEntries.UnpricedCall.publics_world (⟨book, pool_l, pool_c, m, price, cfg_l, cfg_c, pass, proof, st_root, st_null, st_leaf, root_l, nulls_l, leaves_l, encs_l, root_c, nulls_c, leaves_c, encs_c, delivery, h1, now_s, blobs, clock, world⟩ : Proofs.LoanEntries.UnpricedCall t_tv0 t_tv1 _root_.essey_v3_oracle_local.Standin.PriceInfoObject)
  obtain ⟨rd, rh, ro, re, rwd, rf, _⟩ := Proofs.BookSpend.record_of_borrow _ st_leaf _ _ hrec
  unfold Proofs.BookSpend.Spent at hsp
  unfold Proofs.BookSpend.Leafed at hlf
  dsimp only [Proofs.LoanEntries.UnpricedCall.publics, Proofs.LoanEntries.UnpricedCall.standinRun,
    Proofs.LoanEntries.UnpricedCall.outer, Proofs.LoanEntries.UnpricedCall.writes,
    Proofs.LoanEntries.UnpricedCall.hDir] at hv hsp hlf hw rd rh ro re rwd rf bl bc l0 l1 c0 c1
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_loan_specs.Action_unpriced.act_unpriced_standin_spec.ensures
  simp only [hw, Proofs.LoanAct.parse_for_world, Proofs.LoanEntries.in_reserve_world,
    Proofs.BookSpend.is_spent_world, Proofs.BookSpend.has_leaf_world, rwd]
  simp [hv, hsp, hlf, rd, rh, ro, re, rf, bl, bc, n1, n2, n3, Proofs.BookSpend.recordOf,
    essey_v4_pool.Pool.balance_value_for_spec, BoundedNat.eq]
  exact ⟨⟨⟨l0, l1⟩, c0, c1⟩, door⟩

end essey_v4_loan_specs.Action_unpriced_Proofs
export essey_v4_loan_specs.Action_unpriced_Proofs (act_unpriced_standin_correct)

