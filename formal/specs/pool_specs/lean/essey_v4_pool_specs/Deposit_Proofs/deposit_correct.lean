-- sui-lean:proof-source v1
import essey_v4_pool_specs.Deposit
import Proofs.PoolFrame
import Proofs.PoolTree

-- sui-lean:obligation-fingerprint v1 name=deposit_correct sha256=1448ba2fa4d76c28fc8e656cfd78579d2b7d72c664d25a1f908407a4eb972e43
namespace essey_v4_pool_specs.Deposit_Proofs

open essey_v4_pool.Pool Proofs.PoolFrame

/-- What a `deposit` that returns passed: the mode, denomination and capacity checks, `verify`, and a `join`
that did not overflow. Its last step is an `insert_leaves` of two leaves that returned, on a pool with the `id`
and `tree` of `p` in a world with the dynamic fields of `world`. -/
theorem deposit_noabort (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (p : Mutation (Pool t_tv0)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t_tv0)
    (coin : _root_.Coin.Coin t_tv0) (proof : List (BoundedNat (2^8)))
    (note fee_note eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (enc_note enc_fee : List (BoundedNat (2^8)))
    (clock : _root_.Clock.Clock) (ctx : Mutation _root_.Tx_context.TxContext) (world : World)
    (h : deposit.aborts t_tv0 p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock
      ctx world = .NoAbort) :
    live_new.aborts t_tv0 p.val = .NoAbort ∧
    assert_denom.aborts t_tv0 p.val (_root_.Coin.value t_tv0 coin) world = .NoAbort ∧
    (room_for t_tv0 p.val ((BoundedNat.convert p.val.reserved_pairs) : BoundedU128) (1 : BoundedNat (2^128)) true
      world).1 = true ∧
    verify.aborts t_tv0 p.val essey_v4_pool.Pool_vk.kind_dep
      (dep_pubs t_tv0 p.val cfg (_root_.Coin.value t_tv0 coin) false note fee_note eph_x eph_y fee_ct fee_commit
        clock world) proof world = .NoAbort ∧
    p.val.balance.value.val + coin.balance.value.val < 2^64 ∧
    BoundedNat.eq p.val.version (2 : BoundedNat (2^16)) = true ∧
    ∃ (q : Mutation (Pool t_tv0)) (ls : List (BoundedNat (2^256))) (es : List (List (BoundedNat (2^8))))
      (w : World), q.val.id = p.val.id ∧ q.val.tree = p.val.tree ∧ w.df_entries = world.df_entries ∧
      (_root_.MoveVector.length (BoundedNat (2^256)) ls).val = 2 ∧
      insert_leaves.aborts t_tv0 q ls es w = .NoAbort ∧
      (deposit t_tv0 p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock ctx
        world).1 = (insert_leaves t_tv0 q ls es w).1 ∧
      (deposit t_tv0 p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock ctx
        world).2.2 = (insert_leaves t_tv0 q ls es w).2 := by
  unfold deposit.aborts at h
  obtain ⟨hln, h⟩ := ar_bind h
  obtain ⟨hden, h⟩ := ar_bind h
  simp only [assert_denom_world] at h
  obtain ⟨hlo, h⟩ := ar_bind h
  obtain ⟨hx, h⟩ := ar_bind h
  obtain ⟨hy, h⟩ := ar_bind h
  obtain ⟨hc, h⟩ := ar_bind h
  obtain ⟨hrfa, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  unfold deposit.aborts.cont_0 at h
  simp only [accept_fee_world] at h
  obtain ⟨haf, h⟩ := ar_bind h
  obtain ⟨hhc, h⟩ := ar_bind h
  obtain ⟨hpk, h⟩ := ar_bind h
  obtain ⟨(hver : verify.aborts t_tv0 p.val _ _ proof world = .NoAbort), h⟩ := ar_bind h
  obtain ⟨(hjoin : _root_.Balance.join.aborts t_tv0 _ _ = .NoAbort), h⟩ := ar_bind h
  have hv := insert_leaves_version t_tv0 _ _ _ _ h
  unfold _root_.Balance.join.aborts at hjoin
  have hadd := (bn_add_aborts_eq_false_iff _ _).mp (ar_unless hjoin).1
  refine ⟨hln, hden, hroom, ?_, ?_, ?_, _, _, _, _, ?_, ?_, ?_, ?_, h, ?_, ?_⟩
  · simpa [dep_pubs, _root_.MoveVector.push_back, _root_.MoveVector.empty] using hver
  · simpa [_root_.Coin.into_balance] using hadd
  · simpa using hv
  · rfl
  · rfl
  · simp [verify_world, _root_.Coin.into_balance]
  · simp [_root_.MoveVector.length, _root_.MoveVector.push_back, _root_.MoveVector.empty]
  · unfold deposit
    simp only [assert_denom_world, room_for_world, accept_fee_world, hroom, ↓reduceIte]
  · unfold deposit
    simp only [assert_denom_world, room_for_world, accept_fee_world, hroom, ↓reduceIte]

/-- L1.13 for `deposit`: a `deposit` that returns on a pool whose test stub is off had its proof accepted by
`pool_vk::verify` under the pool's pinned DEP key, over exactly the public inputs `deposit` builds. -/
theorem deposit_proof_gate (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (p : Mutation (Pool t_tv0)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t_tv0)
    (coin : _root_.Coin.Coin t_tv0) (proof : List (BoundedNat (2^8)))
    (note fee_note eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (enc_note enc_fee : List (BoundedNat (2^8)))
    (clock : _root_.Clock.Clock) (ctx : Mutation _root_.Tx_context.TxContext) (world : World)
    (h : deposit.aborts t_tv0 p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock
      ctx world = .NoAbort)
    (hstub : p.val.stub = false) :
    prepared.aborts t_tv0 p.val essey_v4_pool.Pool_vk.kind_dep world = .NoAbort ∧
    essey_v4_pool.Pool_vk.verify (prepared t_tv0 p.val essey_v4_pool.Pool_vk.kind_dep world).1
      (dep_pubs t_tv0 p.val cfg (_root_.Coin.value t_tv0 coin) false note fee_note eph_x eph_y fee_ct fee_commit
        clock world) proof = true := by
  obtain ⟨_, _, _, hver, _, _, _⟩ := deposit_noabort t_tv0 p cfg coin proof note fee_note eph_x eph_y fee_ct
    fee_commit enc_note enc_fee clock ctx world h
  exact verify_noabort t_tv0 p.val _ _ proof world hver hstub

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem deposit_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (cfg : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv0)) (coin : (_root_.Coin.Coin t_tv0)) (proof : (List (BoundedNat (2^8)))) (note : BoundedNat (2^256)) (fee_note : BoundedNat (2^256)) (eph_x : BoundedNat (2^256)) (eph_y : BoundedNat (2^256)) (fee_ct : BoundedNat (2^256)) (fee_commit : BoundedNat (2^256)) (enc_note : (List (BoundedNat (2^8)))) (enc_fee : (List (BoundedNat (2^8)))) (clock : _root_.Clock.Clock) (_ctx : (Mutation _root_.Tx_context.TxContext)) (world : World) : essey_v4_pool_specs.Deposit.deposit_correct t_tv0 p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock _ctx world :=
  by
  unfold essey_v4_pool_specs.Deposit.deposit_correct
  intro hna
  have h : deposit.aborts t_tv0 p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee
      clock _ctx world = .NoAbort := by
    revert hna
    cases deposit.aborts t_tv0 p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee
      clock _ctx world <;> simp
  obtain ⟨hln, hden, hroom, _, hsum, hv, q, ls, es, w, hid, htr, hdf, hl2, hins, e1, e2⟩ := deposit_noabort t_tv0 p
    cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock _ctx world h
  obtain ⟨r1, r2, _⟩ := Proofs.PoolTree.insert_leaves_tree t_tv0 q ls es w hins (by rw [hl2]; decide) (by rw [hl2])
  rw [← e1, ← e2, Proofs.PoolTree.tree_no_df t_tv0 _ _ _ _ hid hdf] at r1
  rw [← e1, ← e2, Proofs.PoolTree.active_df t_tv0 _ _ _ _ hid htr hdf, hl2] at r2
  have hmode := live_new_mode t_tv0 p.val hln
  have hden' := assert_denom_noabort t_tv0 p.val _ world hden
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Deposit.deposit_spec.ensures
  simp only [denominations_world, tree_no_world, Proofs.PoolTree.next_index_world, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · unfold deposit
    simp only [assert_denom_world, room_for_world, hroom, ↓reduceIte, balance_value_for_spec]
    rw [(insert_leaves_money t_tv0 _ _ _ _ ?_ (len_pair _ _ _)).1]
    · simp [_root_.Integer.from_u64, _root_.Integer.add, _root_.Balance.value, _root_.Balance.join,
        _root_.Coin.into_balance, _root_.Coin.value]
      rw [bn_add_val_of_lt _ _ hsum]
      exact Int.natCast_add _ _
    · simpa using hv
  · unfold deposit
    simp only [assert_denom_world, room_for_world, hroom, ↓reduceIte, faucet_value_for_spec]
    rw [(insert_leaves_money t_tv0 _ _ _ _ ?_ (len_pair _ _ _)).2.1]
    · simp [BoundedNat.eq]
    · simpa using hv
  · exact hden'
  · simpa [mode_for_spec] using hmode
  · simp [BoundedNat.eq, r1]
  · have h2 : (2 : BoundedNat (2^64)).val = 2 := rfl
    simp [Proofs.PoolTree.next_index_fst, _root_.Integer.from_u64, _root_.Integer.add, r2, h2]

end essey_v4_pool_specs.Deposit_Proofs
export essey_v4_pool_specs.Deposit_Proofs (deposit_correct)
