-- sui-lean:proof-source v1
import essey_v4_loan_specs.Action_pair
import Proofs.LoanEntries

-- sui-lean:obligation-fingerprint v1 name=act_pair_correct sha256=1b15f70cc56c0cf32637df5df571d9f8e05363a00f91d53c8e73f60beadf5e7a
namespace essey_v4_loan_specs.Action_pair_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem act_pair_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (book : (Mutation _root_.essey_v4.State_book.StateBook)) (pool_a : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (pool_b : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv1)))) (m_ab : (_root_.essey_v3_market.Market.Market t_tv0 t_tv1)) (m_ba : (_root_.essey_v3_market.Market.Market t_tv1 t_tv0)) (r_ab : _root_.essey_v3_market.Price.Reading) (r_ba : _root_.essey_v3_market.Price.Reading) (cfg_a : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv0)) (cfg_b : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv1)) (pass : _root_.essey_v4_membership.Membership.Membership) (proof : (List (BoundedNat (2^8)))) (st_root : BoundedNat (2^256)) (fault_root : BoundedNat (2^256)) (st_null : BoundedNat (2^256)) (st_leaf : BoundedNat (2^256)) (root_a : BoundedNat (2^256)) (nulls_a : (List (BoundedNat (2^256)))) (leaves_a : (List (BoundedNat (2^256)))) (encs_a : (List (List (BoundedNat (2^8))))) (root_b : BoundedNat (2^256)) (nulls_b : (List (BoundedNat (2^256)))) (leaves_b : (List (BoundedNat (2^256)))) (encs_b : (List (List (BoundedNat (2^8))))) (delivery : (List (BoundedNat (2^256)))) (h1 : BoundedNat (2^256)) (prices_ab : (List (BoundedNat (2^64)))) (prices_ba : (List (BoundedNat (2^64)))) (now_s : BoundedNat (2^64)) (blobs : (List (List (BoundedNat (2^8))))) (clock : _root_.Clock.Clock) (world : World) : essey_v4_loan_specs.Action_pair.act_pair_correct t_tv0 t_tv1 book pool_a pool_b m_ab m_ba r_ab r_ba cfg_a cfg_b pass proof st_root fault_root st_null st_leaf root_a nulls_a leaves_a encs_a root_b nulls_b leaves_b encs_b delivery h1 prices_ab prices_ba now_s blobs clock world :=
  by
  unfold essey_v4_loan_specs.Action_pair.act_pair_correct
  intro hna
  have hno : essey_v4.Action.act_pair.aborts t_tv0 t_tv1 book pool_a pool_b m_ab m_ba r_ab r_ba cfg_a cfg_b pass proof st_root fault_root st_null st_leaf root_a nulls_a leaves_a encs_a root_b nulls_b leaves_b encs_b delivery h1 prices_ab prices_ba now_s blobs clock world = .NoAbort := by
    revert hna
    cases essey_v4.Action.act_pair.aborts t_tv0 t_tv1 book pool_a pool_b m_ab m_ba r_ab r_ba cfg_a cfg_b pass proof st_root fault_root st_null st_leaf root_a nulls_a leaves_a encs_a root_b nulls_b leaves_b encs_b delivery h1 prices_ab prices_ba now_s blobs clock world <;> simp
  obtain ⟨hk, hp, hv, hr⟩ := Proofs.LoanEntries.PairCall.ran (⟨book, pool_a, pool_b, m_ab, m_ba, r_ab, r_ba, cfg_a, cfg_b, pass, proof, st_root, fault_root, st_null, st_leaf, root_a, nulls_a, leaves_a, encs_a, root_b, nulls_b, leaves_b, encs_b, delivery, h1, prices_ab, prices_ba, now_s, blobs, clock, world⟩ : Proofs.LoanEntries.PairCall t_tv0 t_tv1) hno
  obtain ⟨_, _, hsp, hlf, hrec⟩ := Proofs.LoanEntries.Writes.book_effect hr
  obtain ⟨_, _, bl, bc, l0, l1, c0, c1⟩ := Proofs.LoanEntries.Writes.pools_effect hr
  obtain ⟨n1, n2, n3⟩ := Proofs.LoanEntries.assert_now_tests now_s clock
    (Proofs.LoanEntries.publics_of_checks_now _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp)
  have hw := Proofs.LoanEntries.PairCall.publics_world (⟨book, pool_a, pool_b, m_ab, m_ba, r_ab, r_ba, cfg_a, cfg_b, pass, proof, st_root, fault_root, st_null, st_leaf, root_a, nulls_a, leaves_a, encs_a, root_b, nulls_b, leaves_b, encs_b, delivery, h1, prices_ab, prices_ba, now_s, blobs, clock, world⟩ : Proofs.LoanEntries.PairCall t_tv0 t_tv1)
  have hf := Proofs.LoanEntries.is_known_fault_root_world book.val fault_root world
  obtain ⟨rd, rh, ro, re, rwd, rf, _⟩ := Proofs.BookSpend.record_of_borrow _ st_leaf _ _ hrec
  unfold Proofs.BookSpend.Spent at hsp
  unfold Proofs.BookSpend.Leafed at hlf
  dsimp only [Proofs.LoanEntries.PairCall.publics, Proofs.LoanEntries.PairCall.run, Proofs.LoanEntries.PairCall.outer,
    Proofs.LoanEntries.PairCall.writes, Proofs.LoanEntries.PairCall.dirAB, Proofs.LoanEntries.PairCall.dirBA]
    at hv hsp hlf hw rd rh ro re rwd rf bl bc l0 l1 c0 c1
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_loan_specs.Action_pair.act_pair_spec.ensures
  simp only [hw, Proofs.LoanAct.parse_for_world, hf, Proofs.BookSpend.is_spent_world,
    Proofs.BookSpend.has_leaf_world, rwd]
  simp [hv, hk, hsp, hlf, rd, rh, ro, re, rf, bl, bc, n1, n2, n3, Proofs.BookSpend.recordOf,
    essey_v4_pool.Pool.balance_value_for_spec, BoundedNat.eq]
  exact ⟨⟨l0, l1⟩, c0, c1⟩

end essey_v4_loan_specs.Action_pair_Proofs
export essey_v4_loan_specs.Action_pair_Proofs (act_pair_correct)

