-- sui-lean:proof-source v1
import essey_v4_pool_specs.Deposit
import Proofs.PoolFrame
import Proofs.PoolTree

-- sui-lean:obligation-fingerprint v1 name=faucet_grant_correct sha256=83859e5e7fbafa08ff8355290970e1d5be0571fbd5173ab895006dd1f3d4d30f
namespace essey_v4_pool_specs.Deposit_Proofs

open essey_v4_pool.Pool Proofs.PoolFrame

/-- What a `faucet_grant` that returns passed: the mode check, a faucet reserve holding the configured grant,
the capacity check, `verify`, and a `join` that did not overflow. Its last step is an `insert_leaves` of two
leaves that returned, on a pool with the `id` and `tree` of `p` in a world with the dynamic fields of `world`. -/
theorem faucet_grant_noabort (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (p : Mutation (Pool t_tv0)) (cap : FaucetCap) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t_tv0)
    (proof : List (BoundedNat (2^8))) (note fee_note eph_x eph_y fee_ct fee_commit : BoundedNat (2^256))
    (enc_note enc_fee : List (BoundedNat (2^8))) (clock : _root_.Clock.Clock) (world : World)
    (h : faucet_grant.aborts t_tv0 p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee
      clock world = .NoAbort) :
    live_new.aborts t_tv0 p.val = .NoAbort ∧
    BoundedNat.ge (_root_.Balance.value t_tv0 p.val.faucet) (faucet_grant_value t_tv0 p.val world).1 = true ∧
    (room_for t_tv0 p.val ((BoundedNat.convert p.val.reserved_pairs) : BoundedU128) (1 : BoundedNat (2^128)) true
      world).1 = true ∧
    verify.aborts t_tv0 p.val essey_v4_pool.Pool_vk.kind_dep
      (dep_pubs t_tv0 p.val cfg (faucet_grant_value t_tv0 p.val world).1 true note fee_note eph_x eph_y fee_ct
        fee_commit clock world) proof world = .NoAbort ∧
    p.val.balance.value.val + (faucet_grant_value t_tv0 p.val world).1.val < 2^64 ∧
    BoundedNat.eq p.val.version (2 : BoundedNat (2^16)) = true ∧
    ∃ (q : Mutation (Pool t_tv0)) (ls : List (BoundedNat (2^256))) (es : List (List (BoundedNat (2^8))))
      (w : World), q.val.id = p.val.id ∧ q.val.tree = p.val.tree ∧ w.df_entries = world.df_entries ∧
      (_root_.MoveVector.length (BoundedNat (2^256)) ls).val = 2 ∧
      insert_leaves.aborts t_tv0 q ls es w = .NoAbort ∧
      (faucet_grant t_tv0 p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock
        world).1 = (insert_leaves t_tv0 q ls es w).1 ∧
      (faucet_grant t_tv0 p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock
        world).2 = (insert_leaves t_tv0 q ls es w).2 := by
  unfold faucet_grant.aborts at h
  obtain ⟨hln, h⟩ := ar_bind h
  obtain ⟨hgv, h⟩ := ar_bind h
  simp only [faucet_grant_value_world] at h
  obtain ⟨hge, h⟩ := ar_if h
  unfold faucet_grant.aborts.cont_0 at h
  obtain ⟨hlo, h⟩ := ar_bind h
  obtain ⟨hx, h⟩ := ar_bind h
  obtain ⟨hy, h⟩ := ar_bind h
  obtain ⟨hc, h⟩ := ar_bind h
  obtain ⟨hrfa, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  unfold faucet_grant.aborts.cont_0.cont_0 at h
  simp only [accept_fee_world] at h
  obtain ⟨haf, h⟩ := ar_bind h
  obtain ⟨hhc, h⟩ := ar_bind h
  obtain ⟨hpk, h⟩ := ar_bind h
  obtain ⟨(hver : verify.aborts t_tv0 p.val _ _ proof world = .NoAbort), h⟩ := ar_bind h
  obtain ⟨(hsplit : _root_.Balance.split.aborts t_tv0 _ _ = .NoAbort), h⟩ := ar_bind h
  obtain ⟨(hjoin : _root_.Balance.join.aborts t_tv0 _ _ = .NoAbort), h⟩ := ar_bind h
  have hv := insert_leaves_version t_tv0 _ _ _ _ h
  unfold _root_.Balance.join.aborts at hjoin
  have hadd := (bn_add_aborts_eq_false_iff _ _).mp (ar_unless hjoin).1
  have hge' : BoundedNat.ge p.val.faucet.value (faucet_grant_value t_tv0 p.val world).1 = true := by
    simpa [_root_.Balance.value] using hge
  refine ⟨hln, hge, hroom, ?_, ?_, ?_, _, _, _, _, ?_, ?_, ?_, ?_, h, ?_, ?_⟩
  · simpa [dep_pubs, _root_.MoveVector.push_back, _root_.MoveVector.empty] using hver
  · simpa [_root_.Balance.split, hge'] using hadd
  · simpa using hv
  · rfl
  · rfl
  · simp [verify_world]
  · simp [_root_.MoveVector.length, _root_.MoveVector.push_back, _root_.MoveVector.empty]
  · unfold faucet_grant
    simp only [faucet_grant_value_world, room_for_world, accept_fee_world, hge, hroom, ↓reduceIte]
  · unfold faucet_grant
    simp only [faucet_grant_value_world, room_for_world, accept_fee_world, hge, hroom, ↓reduceIte]

/-- L1.13 for `faucet_grant`: a `faucet_grant` that returns on a pool whose test stub is off had its proof
accepted by `pool_vk::verify` under the pool's pinned DEP key, over exactly the public inputs it builds. -/
theorem faucet_grant_proof_gate (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (p : Mutation (Pool t_tv0)) (cap : FaucetCap) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t_tv0)
    (proof : List (BoundedNat (2^8))) (note fee_note eph_x eph_y fee_ct fee_commit : BoundedNat (2^256))
    (enc_note enc_fee : List (BoundedNat (2^8))) (clock : _root_.Clock.Clock) (world : World)
    (h : faucet_grant.aborts t_tv0 p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee
      clock world = .NoAbort)
    (hstub : p.val.stub = false) :
    prepared.aborts t_tv0 p.val essey_v4_pool.Pool_vk.kind_dep world = .NoAbort ∧
    essey_v4_pool.Pool_vk.verify (prepared t_tv0 p.val essey_v4_pool.Pool_vk.kind_dep world).1
      (dep_pubs t_tv0 p.val cfg (faucet_grant_value t_tv0 p.val world).1 true note fee_note eph_x eph_y fee_ct
        fee_commit clock world) proof = true := by
  obtain ⟨_, _, _, hver, _, _, _⟩ := faucet_grant_noabort t_tv0 p cap cfg proof note fee_note eph_x eph_y fee_ct
    fee_commit enc_note enc_fee clock world h
  exact verify_noabort t_tv0 p.val _ _ proof world hver hstub

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem faucet_grant_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (_cap : _root_.essey_v4_pool.Pool.FaucetCap) (cfg : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv0)) (proof : (List (BoundedNat (2^8)))) (note : BoundedNat (2^256)) (fee_note : BoundedNat (2^256)) (eph_x : BoundedNat (2^256)) (eph_y : BoundedNat (2^256)) (fee_ct : BoundedNat (2^256)) (fee_commit : BoundedNat (2^256)) (enc_note : (List (BoundedNat (2^8)))) (enc_fee : (List (BoundedNat (2^8)))) (clock : _root_.Clock.Clock) (world : World) : essey_v4_pool_specs.Deposit.faucet_grant_correct t_tv0 p _cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock world :=
  by
  unfold essey_v4_pool_specs.Deposit.faucet_grant_correct
  intro hna
  have h : faucet_grant.aborts t_tv0 p _cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee
      clock world = .NoAbort := by
    revert hna
    cases faucet_grant.aborts t_tv0 p _cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee
      clock world <;> simp
  obtain ⟨hln, hge, hroom, _, hsum, hv, q, ls, es, w, hid, htr, hdf, hl2, hins, e1, e2⟩ := faucet_grant_noabort
    t_tv0 p _cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock world h
  obtain ⟨r1, r2, _⟩ := Proofs.PoolTree.insert_leaves_tree t_tv0 q ls es w hins (by rw [hl2]; decide) (by rw [hl2])
  rw [← e1, ← e2, Proofs.PoolTree.tree_no_df t_tv0 _ _ _ _ hid hdf] at r1
  rw [← e1, ← e2, Proofs.PoolTree.active_df t_tv0 _ _ _ _ hid htr hdf, hl2] at r2
  have hmode := live_new_mode t_tv0 p.val hln
  have hge' : BoundedNat.ge p.val.faucet.value (faucet_grant_value t_tv0 p.val world).1 = true := by
    simpa [_root_.Balance.value] using hge
  have hle := (bn_ge_iff _ _).mp hge'
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Deposit.faucet_grant_spec.ensures
  simp only [faucet_grant_value_world, tree_no_world, Proofs.PoolTree.next_index_world, Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · unfold faucet_grant
    simp only [faucet_grant_value_world, room_for_world, hge, hroom, ↓reduceIte, balance_value_for_spec]
    rw [(insert_leaves_money t_tv0 _ _ _ _ ?_ (len_pair _ _ _)).1]
    · simp [_root_.Integer.from_u64, _root_.Integer.add, _root_.Balance.value, _root_.Balance.join,
        _root_.Balance.split, hge']
      rw [bn_add_val_of_lt _ _ hsum]
      exact Int.natCast_add _ _
    · simpa using hv
  · unfold faucet_grant
    simp only [faucet_grant_value_world, room_for_world, hge, hroom, ↓reduceIte, faucet_value_for_spec]
    rw [(insert_leaves_money t_tv0 _ _ _ _ ?_ (len_pair _ _ _)).2.1]
    · simp [_root_.Integer.from_u64, _root_.Integer.sub, _root_.Balance.value, _root_.Balance.split, hge',
        BoundedNat.sub]
      exact Int.ofNat_sub hle
    · simpa using hv
  · simpa [mode_for_spec] using hmode
  · simp [BoundedNat.eq, r1]
  · have h2 : (2 : BoundedNat (2^64)).val = 2 := rfl
    simp [Proofs.PoolTree.next_index_fst, _root_.Integer.from_u64, _root_.Integer.add, r2, h2]

end essey_v4_pool_specs.Deposit_Proofs
export essey_v4_pool_specs.Deposit_Proofs (faucet_grant_correct)
