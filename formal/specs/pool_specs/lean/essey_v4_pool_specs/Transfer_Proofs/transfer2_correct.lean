-- sui-lean:proof-source v1
import essey_v4_pool_specs.Transfer
import Proofs.PoolFrame
import Proofs.PoolTree

-- sui-lean:obligation-fingerprint v1 name=transfer2_correct sha256=d842ee885f8d6a271f84e57bfdbb5e41077776b1d1aebfb85a1ecc5bb4ae396e
namespace essey_v4_pool_specs.Transfer_Proofs

open essey_v4_pool.Pool Proofs.PoolFrame

/-- What a `transfer2` that returns passed: `joinsplit2`, then `pay`. -/
theorem transfer2_noabort (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (p : Mutation (Pool t_tv0)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t_tv0)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer : Address) (relayer_fee : BoundedNat (2^64))
    (encs : List (List (BoundedNat (2^8)))) (now_s : BoundedNat (2^64)) (cap_ct : List (BoundedNat (2^256)))
    (clock : _root_.Clock.Clock) (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address)
    (ge : Bool)
    (h : transfer2.aborts t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      now_s cap_ct clock ctx world ga ge = .NoAbort) :
    let js := joinsplit2 t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      now_s cap_ct clock world
    joinsplit2.aborts t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      now_s cap_ct clock world = .NoAbort ∧
    pay.aborts t_tv0 js.1 relayer_fee relayer ctx js.2 ga ge = .NoAbort := by
  intro js
  unfold transfer2.aborts at h
  obtain ⟨hjs, h⟩ := ar_bind h
  exact ⟨hjs, h⟩

/-- L1.13 and L1.28 for `transfer2`: a `transfer2` that returns on a pool whose test stub is off had its proof
accepted by `pool_vk::verify` under the key `prepared` selects for kind 12, over exactly the public inputs
`joinsplit2` builds (L1.29); that key is the `CapsPinKey` field's, and the field exists. -/
theorem transfer2_proof_gate (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (p : Mutation (Pool t_tv0)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t_tv0)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer : Address) (relayer_fee : BoundedNat (2^64))
    (encs : List (List (BoundedNat (2^8)))) (now_s : BoundedNat (2^64)) (cap_ct : List (BoundedNat (2^256)))
    (clock : _root_.Clock.Clock) (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address)
    (ge : Bool)
    (h : transfer2.aborts t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      now_s cap_ct clock ctx world ga ge = .NoAbort)
    (hstub : p.val.stub = false) :
    (caps_pinned t_tv0 p.val world).1 = true ∧
    (prepared t_tv0 p.val essey_v4_pool.Pool_vk.kind_js4c world).1 = (caps_vk t_tv0 p.val world).1.pvk ∧
    essey_v4_pool.Pool_vk.verify (prepared t_tv0 p.val essey_v4_pool.Pool_vk.kind_js4c world).1
      (js4c_pubs t_tv0 p.val cfg root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee now_s cap_ct
        clock world) proof = true := by
  obtain ⟨hjs, _⟩ := transfer2_noabort t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer
    relayer_fee encs now_s cap_ct clock ctx world ga ge h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hver, _, _⟩ := joinsplit2_noabort t_tv0 p cfg proof root n0 n1 outs eph_x
    eph_y fee_ct fee_commit relayer relayer_fee encs now_s cap_ct clock world hjs
  obtain ⟨hprep, hok⟩ := verify_noabort t_tv0 p.val _ _ proof world hver hstub
  obtain ⟨hpin, hkey⟩ := prepared_js4c t_tv0 p.val world hprep
  exact ⟨hpin, hkey, hok⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem transfer2_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (cfg : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv0)) (proof : (List (BoundedNat (2^8)))) (root : BoundedNat (2^256)) (n0 : BoundedNat (2^256)) (n1 : BoundedNat (2^256)) (outs : (List (BoundedNat (2^256)))) (eph_x : BoundedNat (2^256)) (eph_y : BoundedNat (2^256)) (fee_ct : BoundedNat (2^256)) (fee_commit : BoundedNat (2^256)) (relayer : Address) (relayer_fee : BoundedNat (2^64)) (encs : (List (List (BoundedNat (2^8))))) (now_s : BoundedNat (2^64)) (cap_ct : (List (BoundedNat (2^256)))) (clock : _root_.Clock.Clock) (ctx : (Mutation _root_.Tx_context.TxContext)) (world : World) (__ghost_SuiSpecs__transfer_spec__SpecTransferAddress : Address) (__ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists : Bool) : essey_v4_pool_specs.Transfer.transfer2_correct t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s cap_ct clock ctx world __ghost_SuiSpecs__transfer_spec__SpecTransferAddress __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists :=
  by
  unfold essey_v4_pool_specs.Transfer.transfer2_correct
  intro hna
  have h : transfer2.aborts t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee
      encs now_s cap_ct clock ctx world
        __ghost_SuiSpecs__transfer_spec__SpecTransferAddress
        __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists = .NoAbort := by
    revert hna
    cases transfer2.aborts t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee
      encs now_s cap_ct clock ctx world
        __ghost_SuiSpecs__transfer_spec__SpecTransferAddress
        __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists <;> simp
  obtain ⟨hjs, hp⟩ := transfer2_noabort t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer
    relayer_fee encs now_s cap_ct clock ctx world
      __ghost_SuiSpecs__transfer_spec__SpecTransferAddress
      __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists h
  obtain ⟨hln, hfee, hrel, hlen, hcap, hc0, hc1, hnow, _, hcs, _, _, _⟩ := joinsplit2_noabort t_tv0 p cfg proof root
    n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s cap_ct clock world hjs
  obtain ⟨hjb, hjf, hs0, hs1⟩ := joinsplit2_frame t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit
    relayer relayer_fee encs now_s cap_ct clock world hjs
  obtain ⟨hb, hf, hg, hnul⟩ := pay_money t_tv0 _ _ _ _ _ _ _ hp
  obtain ⟨t1, t2⟩ := Proofs.PoolTree.joinsplit2_tree t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit
    relayer relayer_fee encs now_s cap_ct clock world hjs
  obtain ⟨y1, y2, y3⟩ := Proofs.PoolTree.pay_same t_tv0 _ _ _ _ _ _ _ hp
  have hmode := live_new_mode t_tv0 p.val hln
  have hlt0 := in_field_noabort _ hc0
  have hlt1 := in_field_noabort _ hc1
  obtain ⟨hstep, hle, hwin⟩ := assert_now_noabort now_s clock hnow
  obtain ⟨hne, hu0, hu1⟩ := check_spend_noabort t_tv0 p.val root n0 n1 world hcs
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Transfer.transfer2_spec.ensures transfer2
  simp only [Bool.and_eq_true, tree_no_world, Proofs.PoolTree.next_index_world]
  have hfe : relayer_fee = p.val.relayer_fee := (bn_eq_iff_eq _ _).mp hfee
  generalize joinsplit2 t_tv0 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
    now_s cap_ct clock world = js at *
  generalize pay t_tv0 js.1 relayer_fee relayer ctx js.2
    __ghost_SuiSpecs__transfer_spec__SpecTransferAddress
    __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists = p1 at *
  have hjv : js.1.val.balance.value.val = p.val.balance.value.val := by rw [hjb]
  subst hfe
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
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
  · exact hcap
  · simp only [hlt0, hlt1, ↓reduceIte]
  · simp [hstep, hle, hwin]
  · simp [is_spent_for_spec, hu0, hu1]
  · simp [is_spent_for_spec, hnul, hs0, hs1]
  · exact hne
  · rw [Proofs.PoolTree.tree_no_df t_tv0 _ _ _ _ y1 y3, t1]
    simp [BoundedNat.eq]
  · have h4 : (4 : BoundedNat (2^64)).val = 4 := rfl
    simp [Proofs.PoolTree.next_index_fst, _root_.Integer.from_u64, _root_.Integer.add,
      Proofs.PoolTree.active_df t_tv0 _ _ _ _ y1 y2 y3, t2, h4]

end essey_v4_pool_specs.Transfer_Proofs
export essey_v4_pool_specs.Transfer_Proofs (transfer2_correct)
