-- sui-lean:proof-source v1
import essey_v4_pool_specs.Withdraw
import Proofs.PoolFrame
import Proofs.PoolSpend
import Proofs.PoolTree

-- sui-lean:obligation-fingerprint v1 name=withdraw_correct sha256=902f23c6837bab06c37a0c1696541cee094ab4a6e7499636fe0eb8c97a4461db
namespace essey_v4_pool_specs.Withdraw_Proofs

open essey_v4_pool.Pool Proofs.PoolFrame

/-- What a `withdraw` that returns passed: the denomination and solvency checks, `joinsplit`, and both `pay`s. -/
theorem withdraw_noabort (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (p : Mutation (Pool t_tv0)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t_tv0)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (amount : BoundedNat (2^64))
    (recipient relayer : Address) (relayer_fee : BoundedNat (2^64)) (encs : List (List (BoundedNat (2^8))))
    (clock : _root_.Clock.Clock) (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address)
    (ge : Bool)
    (h : withdraw.aborts t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient relayer
      relayer_fee encs clock ctx world ga ge = .NoAbort) :
    let js := joinsplit t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient
      relayer (public_amount_withdraw amount) encs 2 clock world
    let p1 := pay t_tv0 js.1 amount recipient ctx js.2 ga ge
    assert_denom.aborts t_tv0 p.val amount world = .NoAbort ∧
    BoundedNat.ge (_root_.Balance.value t_tv0 p.val.balance) amount = true ∧
    BoundedNat.ge (BoundedNat.sub (_root_.Balance.value t_tv0 p.val.balance) amount) relayer_fee = true ∧
    joinsplit.aborts t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient
      relayer (public_amount_withdraw amount) encs 2 clock world = .NoAbort ∧
    pay.aborts t_tv0 js.1 amount recipient ctx js.2 ga ge = .NoAbort ∧
    pay.aborts t_tv0 p1.1 relayer_fee relayer p1.2.1 p1.2.2.1 p1.2.2.2.1 p1.2.2.2.2 = .NoAbort := by
  intro js p1
  unfold withdraw.aborts at h
  obtain ⟨hden, h⟩ := ar_bind h
  simp only [assert_denom_world] at h
  obtain ⟨hge1, h⟩ := ar_if h
  obtain ⟨hsa, h⟩ := ar_unless h
  obtain ⟨hge2, h⟩ := ar_if h
  unfold withdraw.aborts.cont_0.cont_0 at h
  obtain ⟨hpa, h⟩ := ar_bind h
  obtain ⟨hjs, h⟩ := ar_bind h
  obtain ⟨hp1, h⟩ := ar_bind h
  exact ⟨hden, hge1, hge2, hjs, hp1, h⟩

/-- L1.13 for `withdraw`: a `withdraw` that returns on a pool whose test stub is off had its proof accepted by
`pool_vk::verify` under the pool's pinned JS4 key, over exactly the public inputs `joinsplit` builds. -/
theorem withdraw_proof_gate (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (p : Mutation (Pool t_tv0)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t_tv0)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (amount : BoundedNat (2^64))
    (recipient relayer : Address) (relayer_fee : BoundedNat (2^64)) (encs : List (List (BoundedNat (2^8))))
    (clock : _root_.Clock.Clock) (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address)
    (ge : Bool)
    (h : withdraw.aborts t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient relayer
      relayer_fee encs clock ctx world ga ge = .NoAbort)
    (hstub : p.val.stub = false) :
    prepared.aborts t_tv0 p.val essey_v4_pool.Pool_vk.kind_js4 world = .NoAbort ∧
    essey_v4_pool.Pool_vk.verify (prepared t_tv0 p.val essey_v4_pool.Pool_vk.kind_js4 world).1
      (js4_pubs t_tv0 p.val cfg root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient relayer
        (public_amount_withdraw amount) 2 clock world) proof = true := by
  obtain ⟨_, _, _, hjs, _, _⟩ := withdraw_noabort t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit
    amount recipient relayer relayer_fee encs clock ctx world ga ge h
  obtain ⟨_, _, _, _, _, _, _, hver, _⟩ := joinsplit_noabort t_tv0 p cfg proof root n0 n1 outs eph_x eph_y
    fee_ct fee_commit relayer_fee recipient relayer _ encs _ clock world hjs
  exact verify_noabort t_tv0 p.val _ _ proof world hver hstub

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem withdraw_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (cfg : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv0)) (proof : (List (BoundedNat (2^8)))) (root : BoundedNat (2^256)) (n0 : BoundedNat (2^256)) (n1 : BoundedNat (2^256)) (outs : (List (BoundedNat (2^256)))) (eph_x : BoundedNat (2^256)) (eph_y : BoundedNat (2^256)) (fee_ct : BoundedNat (2^256)) (fee_commit : BoundedNat (2^256)) (amount : BoundedNat (2^64)) (recipient : Address) (relayer : Address) (relayer_fee : BoundedNat (2^64)) (encs : (List (List (BoundedNat (2^8))))) (clock : _root_.Clock.Clock) (ctx : (Mutation _root_.Tx_context.TxContext)) (world : World) (__ghost_SuiSpecs__transfer_spec__SpecTransferAddress : Address) (__ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists : Bool) : essey_v4_pool_specs.Withdraw.withdraw_correct t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient relayer relayer_fee encs clock ctx world __ghost_SuiSpecs__transfer_spec__SpecTransferAddress __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists :=
  by
  unfold essey_v4_pool_specs.Withdraw.withdraw_correct
  intro hna
  have h : withdraw.aborts t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient
      relayer relayer_fee encs clock ctx world
        __ghost_SuiSpecs__transfer_spec__SpecTransferAddress 
        __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists = .NoAbort := by
    revert hna
    cases withdraw.aborts t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient
      relayer relayer_fee encs clock ctx world
        __ghost_SuiSpecs__transfer_spec__SpecTransferAddress 
        __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists <;> simp
  obtain ⟨hden, hge1, hge2, hjs, hp1, h⟩ := withdraw_noabort t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct
    fee_commit amount recipient relayer relayer_fee encs clock ctx world
    __ghost_SuiSpecs__transfer_spec__SpecTransferAddress __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists h
  obtain ⟨hl, _, hfee, hrel, _, _, hcs, _, _⟩ := joinsplit_noabort t_tv0 p cfg proof root n0 n1 outs eph_x eph_y
    fee_ct fee_commit relayer_fee recipient relayer _ encs _ clock world hjs
  obtain ⟨hjb, hjf⟩ := joinsplit_money t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee
    recipient relayer _ encs _ clock world hjs
  obtain ⟨hb1, hf1, hg1, hn1⟩ := pay_money t_tv0 _ _ _ _ _ _ _ hp1
  obtain ⟨hb2, hf2, hg2, hn2⟩ := pay_money t_tv0 _ _ _ _ _ _ _ h
  obtain ⟨hne, hu0, hu1⟩ := check_spend_noabort t_tv0 p.val root n0 n1 world hcs
  obtain ⟨t1, t2⟩ := Proofs.PoolTree.joinsplit_tree t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit
    relayer_fee recipient relayer _ encs _ clock world hjs
  obtain ⟨y1, y2, y3⟩ := Proofs.PoolTree.pay_same t_tv0 _ _ _ _ _ _ _ hp1
  obtain ⟨z1, z2, z3⟩ := Proofs.PoolTree.pay_same t_tv0 _ _ _ _ _ _ _ h
  have hjn := Proofs.PoolSpend.joinsplit_nul t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit
    relayer_fee recipient relayer _ encs _ clock world hjs
  have hms := Proofs.PoolSpend.mark_spent_both t_tv0 p root n0 n1 world
  unfold Proofs.PoolSpend.Spent at hms
  obtain ⟨hm0, hm1⟩ := hms
  have hmode := live_mode t_tv0 p.val hl
  have hden' := assert_denom_noabort t_tv0 p.val amount world hden
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Withdraw.withdraw_spec.ensures withdraw
  simp only [denominations_world, tree_no_world, Proofs.PoolTree.next_index_world, assert_denom_world, hge1, hge2,
    ↓reduceIte, Bool.and_eq_true]
  have hfe : relayer_fee = p.val.relayer_fee := (bn_eq_iff_eq _ _).mp hfee
  generalize joinsplit t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient
    relayer _ encs _ clock world = js at *
  generalize pay t_tv0 js.1 amount recipient ctx js.2
    __ghost_SuiSpecs__transfer_spec__SpecTransferAddress 
    __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists = p1 at *
  generalize pay t_tv0 p1.1 relayer_fee relayer p1.2.1 p1.2.2.1 p1.2.2.2.1 p1.2.2.2.2 = p2 at *
  have hjv : js.1.val.balance.value.val = p.val.balance.value.val := by rw [hjb]
  subst hfe
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp [_root_.Integer.from_u64, _root_.Integer.sub, balance_value_for_spec, essey_v4_pool.Pool.relayer_fee,
      _root_.Balance.value]
    show (_ : Int) = _
    omega
  · have hf : p2.1.val.faucet = p.val.faucet := hf2.trans (hf1.trans hjf)
    simp [faucet_value_for_spec, hf, BoundedNat.eq]
  · exact hden'
  · simp [essey_v4_pool.Pool.relayer_fee, BoundedNat.eq]
  · exact hrel
  · simpa [mode_for_spec] using hmode
  · simp only [essey_v4_pool.Pool.relayer_fee, hg2]
    cases BoundedNat.eq p.val.relayer_fee (0 : BoundedNat (2^64)) <;> simp
  · simp only [essey_v4_pool.Pool.relayer_fee, hg2, hg1]
    cases hz : BoundedNat.eq p.val.relayer_fee (0 : BoundedNat (2^64)) <;>
      cases BoundedNat.eq amount (0 : BoundedNat (2^64)) <;> simp [BoundedNat.neq, BoundedNat.eq] at hz ⊢
    exact Or.inl hz
  · simp [is_spent_for_spec, hu0, hu1]
  · simp [is_spent_for_spec, hn2, hn1, hjn, hm0, hm1]
  · exact hne
  · rw [Proofs.PoolTree.tree_no_df t_tv0 _ _ _ _ (z1.trans y1) (z3.trans y3), t1]
    simp [BoundedNat.eq]
  · have h4 : (4 : BoundedNat (2^64)).val = 4 := rfl
    simp [Proofs.PoolTree.next_index_fst, _root_.Integer.from_u64, _root_.Integer.add,
      Proofs.PoolTree.active_df t_tv0 _ _ _ _ (z1.trans y1) (z2.trans y2) (z3.trans y3), t2, h4]

end essey_v4_pool_specs.Withdraw_Proofs
export essey_v4_pool_specs.Withdraw_Proofs (withdraw_correct)
