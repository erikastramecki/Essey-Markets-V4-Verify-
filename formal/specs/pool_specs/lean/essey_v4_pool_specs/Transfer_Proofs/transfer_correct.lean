-- sui-lean:proof-source v1
import essey_v4_pool_specs.Transfer
import Proofs.PoolFrame
import Proofs.PoolSpend
import Proofs.PoolTree

-- sui-lean:obligation-fingerprint v1 name=transfer_correct sha256=decdd01558b9275e5b09129bba1b1da1ebd49937b860f2a9003d47a43e465ea2
namespace essey_v4_pool_specs.Transfer_Proofs

open essey_v4_pool.Pool Proofs.PoolFrame

/-- What a `transfer` that returns passed: `joinsplit` as a transfer (kind 1, no recipient, public amount 0),
then `pay`. -/
theorem transfer_noabort (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (p : Mutation (Pool t_tv0)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t_tv0)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer : Address) (relayer_fee : BoundedNat (2^64))
    (encs : List (List (BoundedNat (2^8)))) (clock : _root_.Clock.Clock)
    (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address) (ge : Bool)
    (h : transfer.aborts t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      clock ctx world ga ge = .NoAbort) :
    let js := joinsplit t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee
      (Address.ofNat 0) relayer 0 encs 1 clock world
    joinsplit.aborts t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee
      (Address.ofNat 0) relayer 0 encs 1 clock world = .NoAbort ∧
    pay.aborts t_tv0 js.1 relayer_fee relayer ctx js.2 ga ge = .NoAbort := by
  intro js
  unfold transfer.aborts at h
  obtain ⟨hjs, h⟩ := ar_bind h
  exact ⟨hjs, h⟩

/-- L1.13 for `transfer`: a `transfer` that returns on a pool whose test stub is off had its proof accepted by
`pool_vk::verify` under the pool's pinned JS4 key, over exactly the public inputs `joinsplit` builds. -/
theorem transfer_proof_gate (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (p : Mutation (Pool t_tv0)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t_tv0)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer : Address) (relayer_fee : BoundedNat (2^64))
    (encs : List (List (BoundedNat (2^8)))) (clock : _root_.Clock.Clock)
    (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address) (ge : Bool)
    (h : transfer.aborts t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      clock ctx world ga ge = .NoAbort)
    (hstub : p.val.stub = false) :
    prepared.aborts t_tv0 p.val essey_v4_pool.Pool_vk.kind_js4 world = .NoAbort ∧
    essey_v4_pool.Pool_vk.verify (prepared t_tv0 p.val essey_v4_pool.Pool_vk.kind_js4 world).1
      (js4_pubs t_tv0 p.val cfg root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee (Address.ofNat 0) relayer
        0 1 clock world) proof = true := by
  obtain ⟨hjs, _⟩ := transfer_noabort t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer
    relayer_fee encs clock ctx world ga ge h
  obtain ⟨_, _, _, _, _, _, _, hver, _⟩ := joinsplit_noabort t_tv0 p cfg proof root n0 n1 outs eph_x eph_y
    fee_ct fee_commit relayer_fee _ relayer _ encs _ clock world hjs
  exact verify_noabort t_tv0 p.val _ _ proof world hver hstub

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem transfer_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (cfg : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv0)) (proof : (List (BoundedNat (2^8)))) (root : BoundedNat (2^256)) (n0 : BoundedNat (2^256)) (n1 : BoundedNat (2^256)) (outs : (List (BoundedNat (2^256)))) (eph_x : BoundedNat (2^256)) (eph_y : BoundedNat (2^256)) (fee_ct : BoundedNat (2^256)) (fee_commit : BoundedNat (2^256)) (relayer : Address) (relayer_fee : BoundedNat (2^64)) (encs : (List (List (BoundedNat (2^8))))) (clock : _root_.Clock.Clock) (ctx : (Mutation _root_.Tx_context.TxContext)) (world : World) (__ghost_SuiSpecs__transfer_spec__SpecTransferAddress : Address) (__ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists : Bool) : essey_v4_pool_specs.Transfer.transfer_correct t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs clock ctx world __ghost_SuiSpecs__transfer_spec__SpecTransferAddress __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists :=
  by
  unfold essey_v4_pool_specs.Transfer.transfer_correct
  intro hna
  have h : transfer.aborts t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee
      encs clock ctx world
        __ghost_SuiSpecs__transfer_spec__SpecTransferAddress
        __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists = .NoAbort := by
    revert hna
    cases transfer.aborts t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee
      encs clock ctx world
        __ghost_SuiSpecs__transfer_spec__SpecTransferAddress
        __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists <;> simp
  obtain ⟨hjs, hp⟩ := transfer_noabort t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer
    relayer_fee encs clock ctx world
      __ghost_SuiSpecs__transfer_spec__SpecTransferAddress
      __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists h
  obtain ⟨_, hln, hfee, hrel, hlen, _, hcs, _, _⟩ := joinsplit_noabort t_tv0 p cfg proof root n0 n1 outs eph_x eph_y
    fee_ct fee_commit relayer_fee _ relayer _ encs _ clock world hjs
  obtain ⟨hjb, hjf⟩ := joinsplit_money t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee
    _ relayer _ encs _ clock world hjs
  obtain ⟨hb, hf, hg, hnul⟩ := pay_money t_tv0 _ _ _ _ _ _ _ hp
  obtain ⟨t1, t2⟩ := Proofs.PoolTree.joinsplit_tree t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit
    relayer_fee _ relayer _ encs _ clock world hjs
  obtain ⟨y1, y2, y3⟩ := Proofs.PoolTree.pay_same t_tv0 _ _ _ _ _ _ _ hp
  obtain ⟨hne, hu0, hu1⟩ := check_spend_noabort t_tv0 p.val root n0 n1 world hcs
  have hjn := Proofs.PoolSpend.joinsplit_nul t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit
    relayer_fee _ relayer _ encs _ clock world hjs
  have hms := Proofs.PoolSpend.mark_spent_both t_tv0 p root n0 n1 world
  unfold Proofs.PoolSpend.Spent at hms
  obtain ⟨hb0, hb1⟩ := hms
  have hmode := live_new_mode t_tv0 p.val (hln rfl)
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Transfer.transfer_spec.ensures transfer
  simp only [Bool.and_eq_true, tree_no_world, Proofs.PoolTree.next_index_world]
  have hfe : relayer_fee = p.val.relayer_fee := (bn_eq_iff_eq _ _).mp hfee
  generalize joinsplit t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee _ relayer _ encs
    _ clock world = js at *
  generalize pay t_tv0 js.1 relayer_fee relayer ctx js.2
    __ghost_SuiSpecs__transfer_spec__SpecTransferAddress
    __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists = p1 at *
  have hjv : js.1.val.balance.value.val = p.val.balance.value.val := by rw [hjb]
  subst hfe
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp [_root_.Integer.from_u64, _root_.Integer.sub, balance_value_for_spec, essey_v4_pool.Pool.relayer_fee,
      _root_.Balance.value]
    show (_ : Int) = _
    omega
  · have hf' : p1.1.val.faucet = p.val.faucet := hf.trans hjf
    simp [faucet_value_for_spec, hf', BoundedNat.eq]
  · simpa [mode_for_spec] using hmode
  · simp [essey_v4_pool.Pool.relayer_fee, BoundedNat.eq]
  · exact hrel
  · simp only [essey_v4_pool.Pool.relayer_fee, hg]
    cases BoundedNat.eq p.val.relayer_fee (0 : BoundedNat (2^64)) <;> simp
  · exact hlen
  · simp [is_spent_for_spec, hu0, hu1]
  · simp [is_spent_for_spec, hnul, hjn, hb0, hb1]
  · exact hne
  · rw [Proofs.PoolTree.tree_no_df t_tv0 _ _ _ _ y1 y3, t1]
    simp [BoundedNat.eq]
  · have h4 : (4 : BoundedNat (2^64)).val = 4 := rfl
    simp [Proofs.PoolTree.next_index_fst, _root_.Integer.from_u64, _root_.Integer.add,
      Proofs.PoolTree.active_df t_tv0 _ _ _ _ y1 y2 y3, t2, h4]

end essey_v4_pool_specs.Transfer_Proofs
export essey_v4_pool_specs.Transfer_Proofs (transfer_correct)
