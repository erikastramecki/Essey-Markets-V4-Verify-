import essey_v4_pool.Pool

/-! Frame facts shared by the pool entry proofs: the join-split helpers write neither `balance` nor `faucet`. -/
namespace Proofs.PoolFrame

open essey_v4_pool.Pool

variable (t : Type) [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t]

theorem active_mut_pool (p : Mutation (Pool t)) (world : World) :
    (active_mut t p world).2.1 = p := by
  unfold active_mut
  split <;> rfl

theorem mark_spent_money (p : Mutation (Pool t)) (root n0 n1 : BoundedNat (2^256)) (world : World) :
    (mark_spent t p root n0 n1 world).1.val.balance = p.val.balance ∧
    (mark_spent t p root n0 n1 world).1.val.faucet = p.val.faucet := by
  unfold mark_spent
  simp

theorem add_two_val (i n : BoundedNat (2^64)) (hlt : i.val < n.val) (hn : n.val + 2 < 2^64) :
    (BoundedNat.add i (2 : BoundedNat (2^64))).val = i.val + 2 := by
  have h2 : (2 : BoundedNat (2^64)).val = 2 := rfl
  simp only [BoundedNat.add, h2]
  simp only [show (2:Nat)^64 > 0 by decide, dite_true]
  exact Nat.mod_eq_of_lt (by omega)

theorem insert_loop_money (bal fau : _root_.Balance.Balance t)
    (nul : _root_.Table.Table (BoundedNat (2^256)) Bool) : ∀ (k : Nat) (p : Mutation (Pool t))
    (i : BoundedNat (2^64)) (w : World) (pid : _root_.Object.ID) (n base : BoundedNat (2^64))
    (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8)))) (w0 : World),
    n.val - i.val ≤ k → n.val + 2 < 2^64 → p.val.balance = bal → p.val.faucet = fau → p.val.nullifiers = nul →
    (insert_leaves.while_0 t p i w pid n base leaves encs w0).1.val.balance = bal ∧
    (insert_leaves.while_0 t p i w pid n base leaves encs w0).1.val.faucet = fau ∧
    (insert_leaves.while_0 t p i w pid n base leaves encs w0).1.val.nullifiers = nul := by
  intro k
  induction k with
  | zero =>
    intro p i w pid n base leaves encs w0 hk hn hb hf hu
    have hlt : BoundedNat.lt i n = false := by
      unfold BoundedNat.lt
      cases h : Nat.blt i.val n.val
      · rfl
      · rw [Nat.blt_eq] at h; omega
    rw [insert_leaves.while_0.eq_1]
    simp [hlt, insert_leaves.while_0.after, hb, hf, hu]
  | succ k ih =>
    intro p i w pid n base leaves encs w0 hk hn hb hf hu
    rw [insert_leaves.while_0.eq_1]
    by_cases hlt : BoundedNat.lt i n = true
    · have hiv : i.val < n.val := by
        simpa [BoundedNat.lt] using hlt
      have hadd := add_two_val i n hiv hn
      rcases hA : active_mut t p w with ⟨tm, p2, w3⟩
      have hp2 : p2 = p := by
        have h := active_mut_pool t p w
        rw [hA] at h
        exact h
      subst hp2
      simp only [hlt, if_true]
      refine ih _ _ _ _ _ _ _ _ _ ?_ hn ?_ ?_ ?_
      · rw [hadd]; omega
      · repeat' split
        all_goals simp [hb]
      · repeat' split
        all_goals simp [hf]
      · repeat' split
        all_goals simp [hu]
    · simp only [Bool.not_eq_true] at hlt
      simp [hlt, insert_leaves.while_0.after, hb, hf, hu]

theorem insert_leaves_money (p : Mutation (Pool t)) (leaves : List (BoundedNat (2^256)))
    (encs : List (List (BoundedNat (2^8)))) (world : World)
    (hv : BoundedNat.eq p.val.version (2 : BoundedNat (2^16)) = true)
    (hn : (_root_.MoveVector.length (BoundedNat (2^256)) leaves).val + 2 < 2^64) :
    (insert_leaves t p leaves encs world).1.val.balance = p.val.balance ∧
    (insert_leaves t p leaves encs world).1.val.faucet = p.val.faucet ∧
    (insert_leaves t p leaves encs world).1.val.nullifiers = p.val.nullifiers := by
  unfold insert_leaves
  simp only [hv, if_true]
  exact insert_loop_money t _ _ _ _ p _ _ _ _ _ _ _ _ (Nat.le_refl _) hn rfl rfl rfl

theorem tree_no_world (p : Pool t) (world : World) : (tree_no t p world).2 = world := by
  unfold tree_no
  simp [_root_.Dynamic_field.has, _root_.Dynamic_field.borrow]
  split <;> rfl

theorem active_world (p : Pool t) (world : World) : (active t p world).2 = world := by
  unfold active
  have h := tree_no_world t p world
  rcases hT : tree_no t p world with ⟨n, w1⟩
  rw [hT] at h
  simp only at h
  subst h
  simp [_root_.Dynamic_field.borrow]
  split <;> rfl

theorem room_for_world (p : Pool t) (a b : BoundedNat (2^128)) (nb : Bool) (world : World) :
    (room_for t p a b nb world).2 = world := by
  unfold room_for
  have h := active_world t p world
  rcases hT : active t p world with ⟨n, w1⟩
  rw [hT] at h
  exact h

theorem known_root_world (p : Pool t) (r : BoundedNat (2^256)) (world : World) :
    (known_root t p r world).2 = world := by
  unfold known_root
  simp [_root_.Dynamic_field.has]
  repeat' split
  all_goals simp [tree_no_world, active_world]

theorem check_spend_world (p : Pool t) (root n0 n1 : BoundedNat (2^256)) (world : World) :
    check_spend t p root n0 n1 world = world := by
  unfold check_spend
  simp
  repeat' split
  all_goals simp [known_root_world]

theorem accept_fee_world (p : Pool t) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (claimed : BoundedNat (2^256)) (clock : _root_.Clock.Clock) (world : World) :
    (accept_fee t p cfg claimed clock world).2.2 = world := by
  unfold accept_fee edge_fee_cfg_id
  simp [_root_.Dynamic_field.has, _root_.Dynamic_field.borrow]
  repeat' split
  all_goals rfl

theorem ext_hash_world (fee : BoundedNat (2^64)) (recipient relayer : Address) (nonce : BoundedNat (2^64))
    (kind : BoundedNat (2^8)) (world : World) : (ext_hash fee recipient relayer nonce kind world).2 = world := by
  unfold ext_hash
  simp [_root_.Hash.keccak256]

theorem prepared_world (p : Pool t) (kind : BoundedNat (2^8)) (world : World) :
    (prepared t p kind world).2 = world := by
  unfold prepared caps_pinned caps_vk
  simp [_root_.Dynamic_field.has, _root_.Dynamic_field.borrow]
  repeat' split
  all_goals rfl

theorem verify_world (p : Pool t) (kind : BoundedNat (2^8)) (pubs proof : List (BoundedNat (2^8)))
    (world : World) : verify t p kind pubs proof world = world := by
  unfold verify
  simp
  repeat' split
  all_goals simp [prepared_world]

/-- The public inputs `joinsplit` hands to `verify`, as bytes. -/
noncomputable def js4_pubs (p : Pool t) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer_fee : BoundedNat (2^64))
    (recipient relayer : Address) (public_amount : BoundedNat (2^256)) (kind : BoundedNat (2^8))
    (clock : _root_.Clock.Clock) (world : World) : List (BoundedNat (2^8)) :=
  pack [root, n0, n1,
    h_out_js (_root_.MoveVector.borrow (BoundedNat (2^256)) outs 0)
      (_root_.MoveVector.borrow (BoundedNat (2^256)) outs 1)
      (_root_.MoveVector.borrow (BoundedNat (2^256)) outs 2)
      (_root_.MoveVector.borrow (BoundedNat (2^256)) outs 3),
    h_ctx_js public_amount (ext_hash relayer_fee recipient relayer 0 kind world).1
      (accept_fee t p cfg fee_commit clock world).1 eph_x eph_y fee_ct
      (accept_fee t p cfg fee_commit clock world).2.1 ((BoundedNat.convert relayer_fee) : BoundedU256)]

theorem mark_spent_version (p : Mutation (Pool t)) (root n0 n1 : BoundedNat (2^256)) (world : World) :
    (mark_spent t p root n0 n1 world).1.val.version = p.val.version := by
  unfold mark_spent
  simp

theorem insert_leaves_version (p : Mutation (Pool t)) (leaves : List (BoundedNat (2^256)))
    (encs : List (List (BoundedNat (2^8)))) (world : World)
    (h : insert_leaves.aborts t p leaves encs world = .NoAbort) :
    BoundedNat.eq p.val.version (2 : BoundedNat (2^16)) = true := by
  cases hv : BoundedNat.eq p.val.version (2 : BoundedNat (2^16))
  · exfalso
    revert h
    unfold insert_leaves.aborts
    simp [hv]
  · rfl

/-- The generated abort models chain checks as `match e with | .NoAbort => rest | .Aborted c => .Aborted c`.
If the chain does not abort, neither does `e`, nor the rest. -/
theorem ar_bind {e rest : _root_.Abort.AbortResult _root_.Abort.AbortCode}
    (h : (match e with
      | .NoAbort => rest
      | .Aborted c => .Aborted c) = .NoAbort) : e = .NoAbort ∧ rest = .NoAbort := by
  cases e with
  | NoAbort => exact ⟨rfl, h⟩
  | Aborted c => cases h

/-- An `assert!(c, code)` step: if the chain does not abort, `c` held. -/
theorem ar_if {c : Bool} {rest : _root_.Abort.AbortResult _root_.Abort.AbortCode} {code : _root_.Abort.AbortCode}
    (h : (if c then rest else .Aborted code) = .NoAbort) : c = true ∧ rest = .NoAbort := by
  cases c with
  | true => exact ⟨rfl, h⟩
  | false => cases h

/-- A native's abort flag: if the chain does not abort, the flag was off. -/
theorem ar_unless {c : Bool} {rest : _root_.Abort.AbortResult _root_.Abort.AbortCode}
    {code : _root_.Abort.AbortCode}
    (h : (if c then .Aborted code else rest) = .NoAbort) : c = false ∧ rest = .NoAbort := by
  cases c with
  | true => cases h
  | false => exact ⟨rfl, h⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem joinsplit_noabort (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer_fee : BoundedNat (2^64))
    (recipient relayer : Address) (public_amount : BoundedNat (2^256)) (encs : List (List (BoundedNat (2^8))))
    (kind : BoundedNat (2^8)) (clock : _root_.Clock.Clock) (world : World)
    (h : joinsplit.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient
      relayer public_amount encs kind clock world = .NoAbort) :
    live.aborts t p.val = .NoAbort ∧
    (BoundedNat.eq kind (1 : BoundedNat (2^8)) = true → live_new.aborts t p.val = .NoAbort) ∧
    BoundedNat.eq relayer_fee p.val.relayer_fee = true ∧
    (if (relayer != (Address.ofNat 0)) then true else BoundedNat.eq relayer_fee (0 : BoundedNat (2^64))) = true ∧
    BoundedNat.eq (_root_.MoveVector.length (BoundedNat (2^256)) outs) (4 : BoundedNat (2^64)) = true ∧
    (room_for t p.val ((BoundedNat.convert p.val.reserved_pairs) : BoundedU128) (2 : BoundedNat (2^128))
      (BoundedNat.eq kind (1 : BoundedNat (2^8))) world).1 = true ∧
    check_spend.aborts t p.val root n0 n1 world = .NoAbort ∧
    verify.aborts t p.val essey_v4_pool.Pool_vk.kind_js4
      (js4_pubs t p.val cfg root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient relayer
        public_amount kind clock world) proof world = .NoAbort ∧
    BoundedNat.eq p.val.version (2 : BoundedNat (2^16)) = true ∧
    insert_leaves.aborts t (mark_spent t p root n0 n1 world).1 outs encs (mark_spent t p root n0 n1 world).2 =
      .NoAbort := by
  have hlive : live.aborts t p.val = .NoAbort ∧
      (BoundedNat.eq kind (1 : BoundedNat (2^8)) = true → live_new.aborts t p.val = .NoAbort) ∧
      joinsplit.aborts.cont_0 t p fee_commit relayer_fee recipient relayer public_amount encs kind clock cfg
        proof root n0 n1 outs eph_x eph_y fee_ct world = .NoAbort := by
    unfold joinsplit.aborts at h
    by_cases hk : BoundedNat.eq kind (1 : BoundedNat (2^8)) = true
    · simp only [hk, ↓reduceIte] at h
      obtain ⟨hln, h⟩ := ar_bind h
      have hln' := hln
      unfold live_new.aborts at hln'
      exact ⟨(ar_bind hln').1, fun _ => hln, h⟩
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hl, h⟩ := ar_bind h
      exact ⟨hl, fun hk' => absurd hk' hk, h⟩
  obtain ⟨hl, hln, h⟩ := hlive
  unfold joinsplit.aborts.cont_0 at h
  obtain ⟨hfee, h⟩ := ar_if h
  obtain ⟨hrel, h⟩ := ar_if h
  obtain ⟨hlen, h⟩ := ar_if h
  unfold joinsplit.aborts.cont_0.cont_0.cont_0.cont_0 at h
  obtain ⟨hlo, h⟩ := ar_bind h
  obtain ⟨hx, h⟩ := ar_bind h
  obtain ⟨hy, h⟩ := ar_bind h
  obtain ⟨hc, h⟩ := ar_bind h
  obtain ⟨hpa, h⟩ := ar_bind h
  obtain ⟨hrfa, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  unfold joinsplit.aborts.cont_0.cont_0.cont_0.cont_0.cont_0 at h
  simp only [check_spend_world, accept_fee_world, ext_hash_world] at h
  obtain ⟨hcs, h⟩ := ar_bind h
  obtain ⟨haf, h⟩ := ar_bind h
  obtain ⟨hext, h⟩ := ar_bind h
  obtain ⟨hb0, h⟩ := ar_unless h
  obtain ⟨hb1, h⟩ := ar_unless h
  obtain ⟨hb2, h⟩ := ar_unless h
  obtain ⟨hb3, h⟩ := ar_unless h
  obtain ⟨hho, h⟩ := ar_bind h
  obtain ⟨hhc, h⟩ := ar_bind h
  obtain ⟨hpk, h⟩ := ar_bind h
  obtain ⟨hver, h⟩ := ar_bind h
  obtain ⟨hms, h⟩ := ar_bind h
  have hv := insert_leaves_version t _ _ _ _ h
  refine ⟨hl, hln, hfee, hrel, hlen, hroom, hcs, ?_, ?_, ?_⟩
  · simpa [js4_pubs, _root_.MoveVector.push_back, _root_.MoveVector.empty] using hver
  · rw [mark_spent_version] at hv
    exact hv
  · simpa only [verify_world] using h

theorem len_small (outs : List (BoundedNat (2^256))) (k : BoundedNat (2^64)) (hk : k.val ≤ 4)
    (h : BoundedNat.eq (_root_.MoveVector.length (BoundedNat (2^256)) outs) k = true) :
    (_root_.MoveVector.length (BoundedNat (2^256)) outs).val + 2 < 2^64 := by
  have hv : (_root_.MoveVector.length (BoundedNat (2^256)) outs).val = k.val := by
    simpa [BoundedNat.eq] using h
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem joinsplit_money (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer_fee : BoundedNat (2^64))
    (recipient relayer : Address) (public_amount : BoundedNat (2^256)) (encs : List (List (BoundedNat (2^8))))
    (kind : BoundedNat (2^8)) (clock : _root_.Clock.Clock) (world : World)
    (h : joinsplit.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient
      relayer public_amount encs kind clock world = .NoAbort) :
    (joinsplit t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient relayer
      public_amount encs kind clock world).1.val.balance = p.val.balance ∧
    (joinsplit t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient relayer
      public_amount encs kind clock world).1.val.faucet = p.val.faucet := by
  obtain ⟨_, _, hfee, hrel, hlen, hroom, _, _, hv, _⟩ := joinsplit_noabort t p cfg proof root n0 n1 outs eph_x
    eph_y fee_ct fee_commit relayer_fee recipient relayer public_amount encs kind clock world h
  have hlen' := len_small outs 4 (by decide) hlen
  unfold joinsplit
  simp only [hfee, hrel, hlen, hroom, ↓reduceIte]
  have hm := mark_spent_money t p root n0 n1
  have hi := fun w w' => insert_leaves_money t (mark_spent t p root n0 n1 w).1 outs encs w'
    (by rw [mark_spent_version]; exact hv) hlen'
  exact ⟨((hi _ _).1).trans (hm _).1, ((hi _ _).2.1).trans (hm _).2⟩

theorem denominations_world (p : Pool t) (world : World) : (denominations t p world).2 = world := by
  unfold denominations
  simp [_root_.Dynamic_field.borrow]

theorem assert_denom_world (p : Pool t) (amount : BoundedNat (2^64)) (world : World) :
    assert_denom t p amount world = world := by
  unfold assert_denom
  simp [denominations_world]

theorem assert_denom_noabort (p : Pool t) (amount : BoundedNat (2^64)) (world : World)
    (h : assert_denom.aborts t p amount world = .NoAbort) :
    _root_.MoveVector.contains (BoundedNat (2^64)) (denominations t p world).1 amount = true := by
  unfold assert_denom.aborts at h
  obtain ⟨hd, h⟩ := ar_bind h
  obtain ⟨hc, h⟩ := ar_unless h
  obtain ⟨hin, h⟩ := ar_if h
  exact hin

/-- What a `pay` that returns does: the balance drops by `amount`, the faucet and the nullifier table are
untouched, and a non-zero payment sets the transfer ghost to the payee. -/
theorem pay_money (p : Mutation (Pool t)) (amount : BoundedNat (2^64)) (to : Address)
    (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address) (ge : Bool)
    (h : pay.aborts t p amount to ctx world ga ge = .NoAbort) :
    (pay t p amount to ctx world ga ge).1.val.balance.value.val + amount.val = p.val.balance.value.val ∧
    (pay t p amount to ctx world ga ge).1.val.faucet = p.val.faucet ∧
    (pay t p amount to ctx world ga ge).2.2.2.1 =
      (if BoundedNat.eq amount (0 : BoundedNat (2^64)) then ga else to) ∧
    (pay t p amount to ctx world ga ge).1.val.nullifiers = p.val.nullifiers := by
  cases h0 : BoundedNat.eq amount (0 : BoundedNat (2^64))
  · have hge : BoundedNat.ge (_root_.Balance.value t p.val.balance) amount = true := by
      unfold pay.aborts at h
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      exact (ar_if h).1
    have hle : amount.val ≤ p.val.balance.value.val := by
      unfold BoundedNat.ge at hge
      exact nat_le_of_bnot_blt_eq_true hge
    have hge' : BoundedNat.ge p.val.balance.value amount = true := by
      simpa [_root_.Balance.value] using hge
    unfold pay
    simp [h0, hge', _root_.Balance.split, _root_.Balance.value, BoundedNat.sub, _root_.Transfer.public_transfer]
    omega
  · have hz' : amount.val = (0 : BoundedNat (2^64)).val := by
      simpa [BoundedNat.eq] using h0
    have hz : amount.val = 0 := hz'.trans rfl
    unfold pay
    simp [h0, hz]

theorem live_mode (p : Pool t) (h : live.aborts t p = .NoAbort) :
    BoundedNat.neq p.mode (2 : BoundedNat (2^8)) = true := by
  unfold live.aborts at h
  obtain ⟨hv, h⟩ := ar_bind h
  obtain ⟨hm, h⟩ := ar_if h
  exact hm

theorem live_new_mode (p : Pool t) (h : live_new.aborts t p = .NoAbort) :
    BoundedNat.eq p.mode (0 : BoundedNat (2^8)) = true := by
  unfold live_new.aborts at h
  obtain ⟨hl, h⟩ := ar_bind h
  obtain ⟨hm, h⟩ := ar_if h
  exact hm

/-- A `verify` that returns on a pool whose test stub is off checked the proof against the pinned key. -/
theorem verify_noabort (p : Pool t) (kind : BoundedNat (2^8)) (pubs proof : List (BoundedNat (2^8)))
    (world : World) (h : verify.aborts t p kind pubs proof world = .NoAbort) (hstub : p.stub = false) :
    prepared.aborts t p kind world = .NoAbort ∧
    essey_v4_pool.Pool_vk.verify (prepared t p kind world).1 pubs proof = true := by
  unfold verify.aborts at h
  simp only [hstub, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨hp, h⟩ := ar_bind h
  obtain ⟨hva, h⟩ := ar_bind h
  obtain ⟨hok, h⟩ := ar_if h
  exact ⟨hp, hok⟩

theorem faucet_grant_value_world (p : Pool t) (world : World) : (faucet_grant_value t p world).2 = world := by
  unfold faucet_grant_value
  simp [_root_.Dynamic_field.has, _root_.Dynamic_field.borrow]
  split <;> rfl

/-- The public inputs `deposit` (`is_faucet = false`) and `faucet_grant` (`is_faucet = true`) hand to `verify`,
as bytes. -/
noncomputable def dep_pubs (p : Pool t) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (value : BoundedNat (2^64)) (is_faucet : Bool) (note fee_note eph_x eph_y fee_ct fee_commit : BoundedNat (2^256))
    (clock : _root_.Clock.Clock) (world : World) : List (BoundedNat (2^8)) :=
  pack [note, fee_note,
    h_ctx_dep ((BoundedNat.convert value) : BoundedU256) (dep_fee_base is_faucet value)
      (accept_fee t p cfg fee_commit clock world).1 eph_x eph_y fee_ct
      (accept_fee t p cfg fee_commit clock world).2.1]

theorem len_pair (i : Nat) (a b : BoundedNat (2^256)) :
    (_root_.MoveVector.length (BoundedNat (2^256))
      (_root_.MoveVector.push_back (BoundedNat (2^256))
        (_root_.MoveVector.push_back (BoundedNat (2^256))
          (@Prover.Mutation.Mutation.ofLocal AnyKey _ i (_root_.MoveVector.empty (BoundedNat (2^256)))).val a)
        b)).val + 2 < 2^64 := by
  simp [_root_.MoveVector.length, _root_.MoveVector.push_back, _root_.MoveVector.empty]

theorem in_field_noabort (x : BoundedNat (2^256)) (h : in_field.aborts x = .NoAbort) :
    BoundedNat.lt x _root_.essey_v3_config.Domains.r = true := by
  unfold in_field.aborts at h
  exact (ar_if h).1

/-- A `check_spend` that returns saw two different nullifiers, neither in the table. -/
theorem check_spend_noabort (p : Pool t) (root n0 n1 : BoundedNat (2^256)) (world : World)
    (h : check_spend.aborts t p root n0 n1 world = .NoAbort) :
    BoundedNat.neq n0 n1 = true ∧
    _root_.Table.contains (BoundedNat (2^256)) Bool p.nullifiers n0 = false ∧
    _root_.Table.contains (BoundedNat (2^256)) Bool p.nullifiers n1 = false := by
  unfold check_spend.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_if h
  obtain ⟨hne, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_unless h
  cases h0 : _root_.Table.contains (BoundedNat (2^256)) Bool p.nullifiers n0
  · simp only [h0, Bool.not_false, ↓reduceIte] at h
    obtain ⟨_, h⟩ := ar_unless h
    unfold check_spend.aborts.cont_0.cont_0.cont_0 at h
    have h1 := (ar_if h).1
    exact ⟨hne, rfl, by simpa using h1⟩
  · simp only [h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    unfold check_spend.aborts.cont_0.cont_0.cont_0 at h
    exact absurd (ar_if h).1 (by simp)

/-- After a `mark_spent` that returns, both nullifiers are in the table. -/
theorem mark_spent_spent (p : Mutation (Pool t)) (root n0 n1 : BoundedNat (2^256)) (world : World)
    (h : mark_spent.aborts t p root n0 n1 world = .NoAbort) :
    _root_.Table.contains (BoundedNat (2^256)) Bool (mark_spent t p root n0 n1 world).1.val.nullifiers n0 = true ∧
    _root_.Table.contains (BoundedNat (2^256)) Bool (mark_spent t p root n0 n1 world).1.val.nullifiers n1 = true := by
  unfold mark_spent.aborts at h
  obtain ⟨hne, _, _⟩ := check_spend_noabort t p.val root n0 n1 world (ar_bind h).1
  have hne' : n0 ≠ n1 := fun e => (bn_neq_iff n0 n1).mp hne (e ▸ rfl)
  unfold mark_spent
  simp [table_contains_add_same, table_contains_add_ne _ _ _ _ _ _ hne']

/-- An `assert_now` that returns saw `now_s` on the 15 s grid, not after the clock, and at most 120 s behind. -/
theorem assert_now_noabort (now_s : BoundedNat (2^64)) (clock : _root_.Clock.Clock)
    (h : assert_now.aborts now_s clock = .NoAbort) :
    BoundedNat.eq (BoundedNat.mod now_s (15 : BoundedNat (2^64))) (0 : BoundedNat (2^64)) = true ∧
    BoundedNat.le now_s (BoundedNat.div (_root_.Clock.timestamp_ms clock) (1000 : BoundedNat (2^64))) = true ∧
    BoundedNat.le (BoundedNat.sub (BoundedNat.div (_root_.Clock.timestamp_ms clock) (1000 : BoundedNat (2^64)))
      now_s) (120 : BoundedNat (2^64)) = true := by
  unfold assert_now.aborts at h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨hstep, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_unless h
  cases hle : BoundedNat.le now_s (BoundedNat.div (_root_.Clock.timestamp_ms clock) (1000 : BoundedNat (2^64)))
  · simp only [hle, Bool.false_eq_true, ↓reduceIte] at h
    unfold assert_now.aborts.cont_0.cont_0 at h
    exact absurd (ar_if h).1 (by simp)
  · simp only [hle, ↓reduceIte] at h
    obtain ⟨_, h⟩ := ar_unless h
    unfold assert_now.aborts.cont_0.cont_0 at h
    exact ⟨hstep, rfl, (ar_if h).1⟩

/-- The public inputs `joinsplit2` hands to `verify`, as bytes. -/
noncomputable def js4c_pubs (p : Pool t) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer : Address) (relayer_fee now_s : BoundedNat (2^64))
    (cap_ct : List (BoundedNat (2^256))) (clock : _root_.Clock.Clock) (world : World) : List (BoundedNat (2^8)) :=
  pack [root, n0, n1,
    h_out_js (_root_.MoveVector.borrow (BoundedNat (2^256)) outs 0)
      (_root_.MoveVector.borrow (BoundedNat (2^256)) outs 1)
      (_root_.MoveVector.borrow (BoundedNat (2^256)) outs 2)
      (_root_.MoveVector.borrow (BoundedNat (2^256)) outs 3),
    h_ctx_js2 0 (ext_hash relayer_fee (Address.ofNat 0) relayer 0 1 world).1
      (accept_fee t p cfg fee_commit clock world).1 eph_x eph_y fee_ct
      (accept_fee t p cfg fee_commit clock world).2.1 ((BoundedNat.convert relayer_fee) : BoundedU256)
      ((BoundedNat.convert now_s) : BoundedU256) (_root_.MoveVector.borrow (BoundedNat (2^256)) cap_ct 0)
      (_root_.MoveVector.borrow (BoundedNat (2^256)) cap_ct 1)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- What a `joinsplit2` that returns passed (pool.move `joinsplit2`), check by check. -/
theorem joinsplit2_noabort (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer : Address) (relayer_fee : BoundedNat (2^64))
    (encs : List (List (BoundedNat (2^8)))) (now_s : BoundedNat (2^64)) (cap_ct : List (BoundedNat (2^256)))
    (clock : _root_.Clock.Clock) (world : World)
    (h : joinsplit2.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      now_s cap_ct clock world = .NoAbort) :
    live_new.aborts t p.val = .NoAbort ∧
    BoundedNat.eq relayer_fee p.val.relayer_fee = true ∧
    (if (relayer != (Address.ofNat 0)) then true else BoundedNat.eq relayer_fee (0 : BoundedNat (2^64))) = true ∧
    BoundedNat.eq (_root_.MoveVector.length (BoundedNat (2^256)) outs) (4 : BoundedNat (2^64)) = true ∧
    BoundedNat.eq (_root_.MoveVector.length (BoundedNat (2^256)) cap_ct) (2 : BoundedNat (2^64)) = true ∧
    in_field.aborts (_root_.MoveVector.borrow (BoundedNat (2^256)) cap_ct 0) = .NoAbort ∧
    in_field.aborts (_root_.MoveVector.borrow (BoundedNat (2^256)) cap_ct 1) = .NoAbort ∧
    assert_now.aborts now_s clock = .NoAbort ∧
    (room_for t p.val ((BoundedNat.convert p.val.reserved_pairs) : BoundedU128) (2 : BoundedNat (2^128)) true
      world).1 = true ∧
    check_spend.aborts t p.val root n0 n1 world = .NoAbort ∧
    verify.aborts t p.val essey_v4_pool.Pool_vk.kind_js4c
      (js4c_pubs t p.val cfg root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee now_s cap_ct clock
        world) proof world = .NoAbort ∧
    mark_spent.aborts t p root n0 n1 world = .NoAbort ∧
    BoundedNat.eq p.val.version (2 : BoundedNat (2^16)) = true ∧
    insert_leaves.aborts t (mark_spent t p root n0 n1 world).1 outs encs (mark_spent t p root n0 n1 world).2 =
      .NoAbort := by
  unfold joinsplit2.aborts at h
  obtain ⟨hln, h⟩ := ar_bind h
  obtain ⟨hfee, h⟩ := ar_if h
  obtain ⟨hrel, h⟩ := ar_if h
  obtain ⟨hlen, h⟩ := ar_if h
  obtain ⟨hlo, h⟩ := ar_bind h
  obtain ⟨hx, h⟩ := ar_bind h
  obtain ⟨hy, h⟩ := ar_bind h
  obtain ⟨hc, h⟩ := ar_bind h
  obtain ⟨hcap, h⟩ := ar_if h
  unfold joinsplit2.aborts.cont_0.cont_0.cont_0.cont_0 at h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨hc0, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨hc1, h⟩ := ar_bind h
  obtain ⟨hnow, h⟩ := ar_bind h
  obtain ⟨hrfa, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  unfold joinsplit2.aborts.cont_0.cont_0.cont_0.cont_0.cont_0 at h
  simp only [check_spend_world, accept_fee_world, ext_hash_world] at h
  obtain ⟨hcs, h⟩ := ar_bind h
  obtain ⟨haf, h⟩ := ar_bind h
  obtain ⟨hext, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨hho, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨hhc, h⟩ := ar_bind h
  obtain ⟨hpk, h⟩ := ar_bind h
  obtain ⟨(hver : verify.aborts t p.val _ _ proof world = .NoAbort), h⟩ := ar_bind h
  obtain ⟨(hms : mark_spent.aborts t p root n0 n1 _ = .NoAbort), h⟩ := ar_bind h
  have hv := insert_leaves_version t _ _ _ _ h
  refine ⟨hln, hfee, hrel, hlen, hcap, hc0, hc1, hnow, hroom, hcs, ?_, ?_, ?_, ?_⟩
  · simpa [js4c_pubs, _root_.MoveVector.push_back, _root_.MoveVector.empty] using hver
  · rw [verify_world] at hms
    exact hms
  · rw [mark_spent_version] at hv
    exact hv
  · simpa only [verify_world] using h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- A `joinsplit2` that returns leaves `balance` and `faucet` as they were and both nullifiers spent. -/
theorem joinsplit2_frame (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer : Address) (relayer_fee : BoundedNat (2^64))
    (encs : List (List (BoundedNat (2^8)))) (now_s : BoundedNat (2^64)) (cap_ct : List (BoundedNat (2^256)))
    (clock : _root_.Clock.Clock) (world : World)
    (h : joinsplit2.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      now_s cap_ct clock world = .NoAbort) :
    (joinsplit2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s cap_ct
      clock world).1.val.balance = p.val.balance ∧
    (joinsplit2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s cap_ct
      clock world).1.val.faucet = p.val.faucet ∧
    _root_.Table.contains (BoundedNat (2^256)) Bool (joinsplit2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct
      fee_commit relayer relayer_fee encs now_s cap_ct clock world).1.val.nullifiers n0 = true ∧
    _root_.Table.contains (BoundedNat (2^256)) Bool (joinsplit2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct
      fee_commit relayer relayer_fee encs now_s cap_ct clock world).1.val.nullifiers n1 = true := by
  obtain ⟨_, hfee, hrel, hlen, hcap, _, _, _, hroom, _, _, hms, hv, _⟩ := joinsplit2_noabort t p cfg proof root n0 n1
    outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s cap_ct clock world h
  have hlen' := len_small outs 4 (by decide) hlen
  unfold joinsplit2
  simp only [hfee, hrel, hlen, hcap, hroom, ↓reduceIte, room_for_world, check_spend_world, accept_fee_world,
    ext_hash_world, verify_world]
  have hm := mark_spent_money t p root n0 n1 world
  have hs := mark_spent_spent t p root n0 n1 world hms
  have hi := fun w => insert_leaves_money t (mark_spent t p root n0 n1 world).1 outs encs w
    (by rw [mark_spent_version]; exact hv) hlen'
  refine ⟨((hi _).1).trans hm.1, ((hi _).2.1).trans hm.2, ?_, ?_⟩
  · rw [(hi _).2.2]; exact hs.1
  · rw [(hi _).2.2]; exact hs.2

theorem caps_pinned_world (p : Pool t) (world : World) : (caps_pinned t p world).2 = world := by
  unfold caps_pinned
  simp [_root_.Dynamic_field.has]

/-- Kind 12 has one key source: the `CapsPinKey` dynamic field. `prepared` aborts unless it exists. -/
theorem prepared_js4c (p : Pool t) (world : World)
    (h : prepared.aborts t p essey_v4_pool.Pool_vk.kind_js4c world = .NoAbort) :
    (caps_pinned t p world).1 = true ∧
    (prepared t p essey_v4_pool.Pool_vk.kind_js4c world).1 = (caps_vk t p world).1.pvk := by
  have e1 : BoundedNat.eq essey_v4_pool.Pool_vk.kind_js4c essey_v4_pool.Pool_vk.kind_js4 = false := by decide
  have e2 : BoundedNat.eq essey_v4_pool.Pool_vk.kind_js4c essey_v4_pool.Pool_vk.kind_dep = false := by decide
  have e3 : BoundedNat.eq essey_v4_pool.Pool_vk.kind_js4c essey_v4_pool.Pool_vk.kind_js4c = true := by decide
  unfold prepared.aborts at h
  simp only [e1, e2, e3, Bool.false_eq_true, ↓reduceIte, essey_v4_pool.Pool_vk.kind_js4.aborts,
    essey_v4_pool.Pool_vk.kind_dep.aborts, essey_v4_pool.Pool_vk.kind_js4c.aborts] at h
  have hpin := (ar_if h).1
  refine ⟨hpin, ?_⟩
  unfold prepared
  simp [e1, e2, hpin, caps_pinned_world]

end Proofs.PoolFrame
