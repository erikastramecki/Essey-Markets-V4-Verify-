import essey_v4_pool.Pool
import Proofs.PoolFrame

/-! Spend-once frame of `pool.move` (L1.10): no function that takes `&mut Pool` removes a key from the nullifier
table. One lemma per function, each over the generated model and each for a call that returns. -/
namespace Proofs.PoolSpend

open essey_v4_pool.Pool Proofs.PoolFrame

variable (t : Type) [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t]

/-- `n` is a key of the pool's nullifier table (`pool::is_spent`, pool.move `is_spent`). -/
def Spent (p : Pool t) (n : BoundedNat (2^256)) : Prop :=
  _root_.Table.contains (BoundedNat (2^256)) Bool p.nullifiers n = true

/-- Every nullifier spent in `a` is spent in `b`. -/
def Kept (a b : Pool t) : Prop := ∀ n, Spent t a n → Spent t b n

omit [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t] in
theorem kept_refl (a : Pool t) : Kept t a a := fun _ h => h

omit [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t] in
theorem kept_trans {a b c : Pool t} (h1 : Kept t a b) (h2 : Kept t b c) : Kept t a c :=
  fun n h => h2 n (h1 n h)

omit [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t] in
theorem kept_of_nul {a b : Pool t} (h : b.nullifiers = a.nullifiers) : Kept t a b := by
  intro n hs
  unfold Spent at *
  rw [h]
  exact hs

/-- `table::add` keeps every key the table had. -/
theorem contains_add (tbl : _root_.Table.Table (BoundedNat (2^256)) Bool) (k n : BoundedNat (2^256)) (v : Bool)
    (h : _root_.Table.contains (BoundedNat (2^256)) Bool tbl n = true) :
    _root_.Table.contains (BoundedNat (2^256)) Bool (_root_.Table.add (BoundedNat (2^256)) Bool tbl k v) n = true := by
  unfold _root_.Table.contains _root_.Table.add at *
  simp only [List.find?_append]
  cases hf : List.find? (fun kv => kv.1 == n) tbl.dynamic_fields with
  | some kv => simp
  | none =>
    rw [hf] at h
    cases h

/-- `mark_spent` only adds keys. -/
theorem mark_spent_kept (p : Mutation (Pool t)) (root n0 n1 : BoundedNat (2^256)) (world : World) :
    Kept t p.val (mark_spent t p root n0 n1 world).1.val := by
  intro n hs
  unfold Spent at *
  unfold mark_spent
  simp
  exact contains_add _ _ _ _ (contains_add _ _ _ _ hs)

theorem allow_room_nul (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (cap : PoolAdminCap)
    (p : Mutation (Pool t)) : (allow_room t w cap p).val.nullifiers = p.val.nullifiers := by
  unfold allow_room
  simp only []
  split <;> simp

theorem deny_room_nul (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (cap : PoolAdminCap)
    (p : Mutation (Pool t)) : (deny_room t w cap p).val.nullifiers = p.val.nullifiers := by
  unfold deny_room
  simp only []
  split <;> simp

theorem migrate_nul (cap : PoolAdminCap) (p : Mutation (Pool t)) (h : migrate.aborts t cap p = .NoAbort) :
    (migrate t cap p).val.nullifiers = p.val.nullifiers := by
  unfold migrate.aborts at h
  obtain ⟨hc, _⟩ := ar_if h
  unfold migrate
  simp [hc]

theorem set_mode_nul (cap : PoolAdminCap) (p : Mutation (Pool t)) (mode : BoundedNat (2^8))
    (h : set_mode.aborts t cap p mode = .NoAbort) : (set_mode t cap p mode).val.nullifiers = p.val.nullifiers := by
  unfold set_mode.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hc, _⟩ := ar_if h
  unfold set_mode
  simp [hc]

theorem fund_faucet_nul (cap : PoolAdminCap) (p : Mutation (Pool t)) (c : _root_.Coin.Coin t) (world : World) :
    (fund_faucet t cap p c world).1.val.nullifiers = p.val.nullifiers := by
  unfold fund_faucet
  simp

theorem credit_reserved_nul (p : Mutation (Pool t)) (room : _root_.Object.ID) (pairs : BoundedNat (2^64)) :
    (credit_reserved t p room pairs).val.nullifiers = p.val.nullifiers := by
  unfold credit_reserved
  simp only []
  split <;> simp

theorem debit_reserved_nul (p : Mutation (Pool t)) (room : _root_.Object.ID) (pairs : BoundedNat (2^64)) :
    (debit_reserved t p room pairs).val.nullifiers = p.val.nullifiers := by
  unfold debit_reserved
  by_cases hz : BoundedNat.eq pairs (0 : BoundedNat (2^64)) = true <;> simp [hz]

/-- After `mark_spent`, both nullifiers are keys of the table. -/
theorem mark_spent_both (p : Mutation (Pool t)) (root n0 n1 : BoundedNat (2^256)) (world : World) :
    Spent t (mark_spent t p root n0 n1 world).1.val n0 ∧ Spent t (mark_spent t p root n0 n1 world).1.val n1 := by
  unfold Spent mark_spent
  simp
  exact ⟨contains_add _ _ _ _ (table_contains_add_same _ _ _ _ _), table_contains_add_same _ _ _ _ _⟩

/-- A `check_spend` that returns saw two different nullifiers, neither a key of the table. -/
theorem check_spend_fresh (p : Pool t) (root n0 n1 : BoundedNat (2^256)) (world : World)
    (h : check_spend.aborts t p root n0 n1 world = .NoAbort) : n0 ≠ n1 ∧ ¬ Spent t p n0 ∧ ¬ Spent t p n1 := by
  obtain ⟨hne, h0, h1⟩ := check_spend_noabort t p root n0 n1 world h
  refine ⟨fun e => (bn_neq_iff n0 n1).mp hne (e ▸ rfl), ?_, ?_⟩
  · unfold Spent
    simp [h0]
  · unfold Spent
    simp [h1]

/-- L1.8, root clause: a `check_spend` that returns saw a root the pool knows (`known_root`). -/
theorem check_spend_known_root (p : Pool t) (root n0 n1 : BoundedNat (2^256)) (world : World)
    (h : check_spend.aborts t p root n0 n1 world = .NoAbort) : (known_root t p root world).1 = true := by
  unfold check_spend.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  exact (ar_if h).1

/-- `mark_spent` runs `check_spend` first (pool.move `mark_spent`). -/
theorem mark_spent_checks (p : Mutation (Pool t)) (root n0 n1 : BoundedNat (2^256)) (world : World)
    (h : mark_spent.aborts t p root n0 n1 world = .NoAbort) :
    check_spend.aborts t p.val root n0 n1 world = .NoAbort := by
  unfold mark_spent.aborts at h
  exact (ar_bind h).1

theorem take_faucet_nul (cap : PoolAdminCap) (p : Mutation (Pool t)) (ctx : Mutation _root_.Tx_context.TxContext)
    (world : World) (h : take_faucet.aborts t cap p ctx world = .NoAbort) :
    (take_faucet t cap p ctx world).2.1.val.nullifiers = p.val.nullifiers := by
  unfold take_faucet.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hc, _⟩ := ar_if h
  unfold take_faucet
  simp [hc]

theorem set_faucet_grant_nul (cap : PoolAdminCap) (p : Mutation (Pool t)) (value : BoundedNat (2^64))
    (world : World) (h : set_faucet_grant.aborts t cap p value world = .NoAbort) :
    (set_faucet_grant t cap p value world).1.val.nullifiers = p.val.nullifiers := by
  unfold set_faucet_grant.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hc, _⟩ := ar_if h
  unfold set_faucet_grant
  simp only [hc, ↓reduceIte]
  repeat' split
  all_goals simp

theorem set_edge_fee_cfg_nul (cap : PoolAdminCap) (p : Mutation (Pool t))
    (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t) (world : World)
    (h : set_edge_fee_cfg.aborts t cap p cfg world = .NoAbort) :
    (set_edge_fee_cfg t cap p cfg world).1.val.nullifiers = p.val.nullifiers := by
  unfold set_edge_fee_cfg.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hc, _⟩ := ar_if h
  unfold set_edge_fee_cfg
  simp only [hc, ↓reduceIte]
  repeat' split
  all_goals simp

theorem pin_caps_vk_nul (p : Mutation (Pool t)) (vk : _root_.essey_v4_pool.Pool_vk.VerifyingKey) (world : World) :
    (pin_caps_vk t p vk world).1.val.nullifiers = p.val.nullifiers := by
  unfold pin_caps_vk
  simp only []
  repeat' split
  all_goals first
    | (simp; done)
    | (rename_i heq
       repeat' split at heq
       all_goals first
         | (cases heq; simp; done)
         | (cases heq; repeat' split; all_goals simp; done)
         | cases heq)

theorem pin_vk_nul (cap : PoolAdminCap) (p : Mutation (Pool t)) (vk : _root_.essey_v4_pool.Pool_vk.VerifyingKey)
    (world : World) (h : pin_vk.aborts t cap p vk world = .NoAbort) :
    (pin_vk t cap p vk world).1.val.nullifiers = p.val.nullifiers := by
  unfold pin_vk.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hk, _⟩ := ar_if h
  unfold pin_vk
  simp only [hk, ↓reduceIte]
  repeat' split
  all_goals simp [pin_caps_vk_nul]

/-- `keep_roots` writes dynamic fields under the pool's id and nothing in the nullifier table. -/
theorem keep_roots_loop_nul (nul : _root_.Table.Table (BoundedNat (2^256)) Bool) : ∀ (k : Nat)
    (p : Mutation (Pool t)) (i : BoundedNat (2^64)) (w : World) (roots : List (BoundedNat (2^256))) (w0 : World),
    (_root_.MoveVector.length (BoundedNat (2^256)) roots).val - i.val ≤ k → p.val.nullifiers = nul →
    (keep_roots.while_0 t p i w roots w0).1.val.nullifiers = nul := by
  intro k
  induction k with
  | zero =>
    intro p i w roots w0 hk hu
    have hlt : BoundedNat.lt i (_root_.MoveVector.length (BoundedNat (2^256)) roots) = false := by
      unfold BoundedNat.lt
      cases h : Nat.blt i.val (_root_.MoveVector.length (BoundedNat (2^256)) roots).val
      · rfl
      · rw [Nat.blt_eq] at h; omega
    rw [keep_roots.while_0.eq_1]
    simp [hlt, keep_roots.while_0.after, hu]
  | succ k ih =>
    intro p i w roots w0 hk hu
    rw [keep_roots.while_0.eq_1]
    by_cases hlt : BoundedNat.lt i (_root_.MoveVector.length (BoundedNat (2^256)) roots) = true
    · have hiv : i.val < (_root_.MoveVector.length (BoundedNat (2^256)) roots).val := by
        simpa [BoundedNat.lt] using hlt
      have hb := (_root_.MoveVector.length (BoundedNat (2^256)) roots).property
      have hadd : (BoundedNat.add i (1 : BoundedNat (2^64))).val = i.val + 1 := by
        have h1 : (1 : BoundedNat (2^64)).val = 1 := rfl
        simp only [BoundedNat.add, h1]
        simp only [show (2:Nat)^64 > 0 by decide, dite_true]
        exact Nat.mod_eq_of_lt (by omega)
      simp only [hlt, if_true]
      refine ih _ _ _ _ _ ?_ ?_
      · rw [hadd]; omega
      · repeat' split
        all_goals simp [hu]
    · simp only [Bool.not_eq_true] at hlt
      simp [hlt, keep_roots.while_0.after, hu]

theorem keep_roots_nul (p : Mutation (Pool t)) (tree : _root_.essey_v4_pool.Merkle_tree.Tree) (world : World) :
    (keep_roots t p tree world).1.val.nullifiers = p.val.nullifiers := by
  unfold keep_roots
  exact keep_roots_loop_nul t _ _ p _ _ _ _ (Nat.le_refl _) rfl

theorem roll_tree_nul (p : Mutation (Pool t)) (world : World) (h : roll_tree.aborts t p world = .NoAbort) :
    (roll_tree t p world).1.val.nullifiers = p.val.nullifiers := by
  unfold roll_tree.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, _⟩ := ar_if h
  unfold roll_tree
  simp only [room_for_world, hroom, ↓reduceIte]
  repeat' split
  all_goals simp [keep_roots_nul]

theorem room_release_nul (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (pairs : BoundedNat (2^64)) (h : room_release.aborts t w p x room pairs = .NoAbort) :
    (room_release t w p x room pairs).val.nullifiers = p.val.nullifiers := by
  unfold room_release.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hge, _⟩ := ar_if h
  unfold room_release
  simp only [hge, ↓reduceIte]
  by_cases hz : BoundedNat.eq pairs (0 : BoundedNat (2^64)) = true <;> simp [hz, debit_reserved_nul]

theorem room_reserve_nul (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (pairs : BoundedNat (2^64)) (world : World) (h : room_reserve.aborts t w p x room pairs world = .NoAbort) :
    (room_reserve t w p x room pairs world).1.val.nullifiers = p.val.nullifiers := by
  unfold room_reserve.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  have hroom : (room_for t p.val (BoundedNat.add ((BoundedNat.convert p.val.reserved_pairs) : BoundedU128)
      ((BoundedNat.convert pairs) : BoundedU128)) (0 : BoundedNat (2^128)) true world).1 = true := (ar_if h).1
  unfold room_reserve
  simp only [room_for_world, hroom, ↓reduceIte]
  exact credit_reserved_nul t _ _ _

theorem room_pay_relayer_nul (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (fee : BoundedNat (2^64))
    (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address) (ge : Bool)
    (h : room_pay_relayer.aborts t w p x fee ctx world ga ge = .NoAbort) :
    (room_pay_relayer t w p x fee ctx world ga ge).1.val.nullifiers = p.val.nullifiers := by
  unfold room_pay_relayer.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hfee, hp⟩ := ar_if h
  unfold room_pay_relayer
  simp only [hfee, ↓reduceIte]
  exact (pay_money t _ _ _ _ _ _ _ hp).2.2.2

/-- A `leaves_ok` that returns saw an even number of leaves. -/
theorem leaves_ok_even (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8))))
    (h : leaves_ok.aborts leaves encs = .NoAbort) :
    (_root_.MoveVector.length (BoundedNat (2^256)) leaves).val % 2 = 0 := by
  unfold leaves_ok.aborts at h
  obtain ⟨_, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨hm, _⟩ := ar_if h
  have hv : (BoundedNat.mod (_root_.MoveVector.length (BoundedNat (2^256)) leaves) (2 : BoundedNat (2^64))).val =
      (0 : BoundedNat (2^64)).val := by
    simpa [BoundedNat.eq] using hm
  exact hv

/-- The insert loop over an even leaf count, from an even index: the nullifier table is not written. -/
theorem insert_loop_nul (nul : _root_.Table.Table (BoundedNat (2^256)) Bool) : ∀ (k : Nat) (p : Mutation (Pool t))
    (i : BoundedNat (2^64)) (w : World) (pid : _root_.Object.ID) (n base : BoundedNat (2^64))
    (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8)))) (w0 : World),
    n.val - i.val ≤ k → n.val % 2 = 0 → i.val % 2 = 0 → p.val.nullifiers = nul →
    (insert_leaves.while_0 t p i w pid n base leaves encs w0).1.val.nullifiers = nul := by
  intro k
  induction k with
  | zero =>
    intro p i w pid n base leaves encs w0 hk hn hi hu
    have hlt : BoundedNat.lt i n = false := by
      unfold BoundedNat.lt
      cases h : Nat.blt i.val n.val
      · rfl
      · rw [Nat.blt_eq] at h; omega
    rw [insert_leaves.while_0.eq_1]
    simp [hlt, insert_leaves.while_0.after, hu]
  | succ k ih =>
    intro p i w pid n base leaves encs w0 hk hn hi hu
    rw [insert_leaves.while_0.eq_1]
    by_cases hlt : BoundedNat.lt i n = true
    · have hiv : i.val < n.val := by
        simpa [BoundedNat.lt] using hlt
      have hb := n.property
      have hadd : (BoundedNat.add i (2 : BoundedNat (2^64))).val = i.val + 2 := by
        have h2 : (2 : BoundedNat (2^64)).val = 2 := rfl
        simp only [BoundedNat.add, h2]
        simp only [show (2:Nat)^64 > 0 by decide, dite_true]
        exact Nat.mod_eq_of_lt (by omega)
      rcases hA : active_mut t p w with ⟨tm, p2, w3⟩
      have hp2 : p2 = p := by
        have h := active_mut_pool t p w
        rw [hA] at h
        exact h
      subst hp2
      simp only [hlt, if_true]
      refine ih _ _ _ _ _ _ _ _ _ ?_ hn ?_ ?_
      · rw [hadd]; omega
      · rw [hadd]; omega
      · repeat' split
        all_goals simp [hu]
    · simp only [Bool.not_eq_true] at hlt
      simp [hlt, insert_leaves.while_0.after, hu]

theorem insert_leaves_nul (p : Mutation (Pool t)) (leaves : List (BoundedNat (2^256)))
    (encs : List (List (BoundedNat (2^8)))) (world : World)
    (hv : BoundedNat.eq p.val.version (2 : BoundedNat (2^16)) = true)
    (hn : (_root_.MoveVector.length (BoundedNat (2^256)) leaves).val % 2 = 0) :
    (insert_leaves t p leaves encs world).1.val.nullifiers = p.val.nullifiers := by
  unfold insert_leaves
  simp only [hv, if_true]
  exact insert_loop_nul t _ _ p _ _ _ _ _ _ _ _ (Nat.le_refl _) hn rfl rfl

/-- A `room_spend` that returns ran `mark_spent` on its two nullifiers, and its table is the one `mark_spent`
left. -/
theorem room_spend_nul (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (root n0 n1 : BoundedNat (2^256))
    (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8)))) (world : World)
    (h : room_spend.aborts t w p x root n0 n1 leaves encs world = .NoAbort) :
    mark_spent.aborts t p root n0 n1 world = .NoAbort ∧
    (room_spend t w p x root n0 n1 leaves encs world).1.val.nullifiers =
      (mark_spent t p root n0 n1 world).1.val.nullifiers := by
  unfold room_spend.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hlo, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  obtain ⟨hms, hil⟩ := ar_bind h
  have hv := insert_leaves_version t _ _ _ _ hil
  refine ⟨hms, ?_⟩
  unfold room_spend
  simp only [room_for_world, hroom, ↓reduceIte]
  exact insert_leaves_nul t _ leaves encs _ hv (leaves_ok_even leaves encs hlo)

/-- A `room_apply` that returns ran `mark_spent` on `nulls[0]` and `nulls[1]`. -/
theorem room_apply_nul (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (root : BoundedNat (2^256))
    (nulls leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8)))) (world : World)
    (h : room_apply.aborts t w p x root nulls leaves encs world = .NoAbort) :
    mark_spent.aborts t p root (_root_.MoveVector.borrow (BoundedNat (2^256)) nulls (0 : BoundedNat (2^64)))
      (_root_.MoveVector.borrow (BoundedNat (2^256)) nulls (1 : BoundedNat (2^64))) world = .NoAbort ∧
    (room_apply t w p x root nulls leaves encs world).1.val.nullifiers =
      (mark_spent t p root (_root_.MoveVector.borrow (BoundedNat (2^256)) nulls (0 : BoundedNat (2^64)))
        (_root_.MoveVector.borrow (BoundedNat (2^256)) nulls (1 : BoundedNat (2^64))) world).1.val.nullifiers := by
  unfold room_apply.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hn2, h⟩ := ar_if h
  obtain ⟨hl4, h⟩ := ar_if h
  obtain ⟨hlo, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨hms, hil⟩ := ar_bind h
  have hv := insert_leaves_version t _ _ _ _ hil
  refine ⟨hms, ?_⟩
  unfold room_apply
  simp only [hn2, hl4, room_for_world, hroom, ↓reduceIte]
  exact insert_leaves_nul t _ leaves encs _ hv (leaves_ok_even leaves encs hlo)

/-- A `room_lock_spend` that returns ran `mark_spent` on its two nullifiers. -/
theorem room_lock_spend_nul (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (root n0 n1 change fee_note : BoundedNat (2^256)) (enc_change enc_fee : List (BoundedNat (2^8)))
    (world : World)
    (h : room_lock_spend.aborts t w p x room root n0 n1 change fee_note enc_change enc_fee world = .NoAbort) :
    mark_spent.aborts t p root n0 n1 world = .NoAbort ∧
    (room_lock_spend t w p x room root n0 n1 change fee_note enc_change enc_fee world).1.val.nullifiers =
      (mark_spent t p root n0 n1 world).1.val.nullifiers := by
  unfold room_lock_spend.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hlo, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  obtain ⟨hms, h⟩ := ar_bind h
  obtain ⟨hil, _⟩ := ar_bind h
  have hv := insert_leaves_version t _ _ _ _ hil
  refine ⟨hms, ?_⟩
  unfold room_lock_spend
  simp only [room_for_world, hroom, ↓reduceIte]
  exact (credit_reserved_nul t _ _ _).trans (insert_leaves_nul t _ _ _ _ hv (leaves_ok_even _ _ hlo))

theorem room_insert_nul (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8)))) (from_reserved : BoundedNat (2^64))
    (world : World) (h : room_insert.aborts t w p x room leaves encs from_reserved world = .NoAbort) :
    (room_insert t w p x room leaves encs from_reserved world).1.val.nullifiers = p.val.nullifiers := by
  unfold room_insert.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hlo, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hres, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  obtain ⟨hil, _⟩ := ar_bind h
  have hv := insert_leaves_version t _ _ _ _ hil
  unfold room_insert
  simp only [hres, room_for_world, hroom, ↓reduceIte]
  exact (debit_reserved_nul t _ _ _).trans (insert_leaves_nul t _ leaves encs _ hv (leaves_ok_even leaves encs hlo))

theorem room_heartbeat_nul (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8)))) (world : World)
    (h : room_heartbeat.aborts t w p x room leaves encs world = .NoAbort) :
    (room_heartbeat t w p x room leaves encs world).1.val.nullifiers = p.val.nullifiers := by
  unfold room_heartbeat.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hlo, h⟩ := ar_bind h
  obtain ⟨hl2, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hge, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hil, _⟩ := ar_bind h
  have hv := insert_leaves_version t _ _ _ _ hil
  unfold room_heartbeat
  simp only [hl2, hge, room_for_world, hroom, ↓reduceIte]
  exact (credit_reserved_nul t _ _ _).trans
    ((insert_leaves_nul t _ leaves encs _ hv (leaves_ok_even leaves encs hlo)).trans (debit_reserved_nul t _ _ _))

/-- A `joinsplit` that returns leaves the table `mark_spent` left. -/
theorem joinsplit_nul (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer_fee : BoundedNat (2^64))
    (recipient relayer : Address) (public_amount : BoundedNat (2^256)) (encs : List (List (BoundedNat (2^8))))
    (kind : BoundedNat (2^8)) (clock : _root_.Clock.Clock) (world : World)
    (h : joinsplit.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient
      relayer public_amount encs kind clock world = .NoAbort) :
    (joinsplit t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient relayer
      public_amount encs kind clock world).1.val.nullifiers = (mark_spent t p root n0 n1 world).1.val.nullifiers := by
  obtain ⟨_, _, hfee, hrel, hlen, hroom, _, _, hv, _⟩ := joinsplit_noabort t p cfg proof root n0 n1 outs eph_x
    eph_y fee_ct fee_commit relayer_fee recipient relayer public_amount encs kind clock world h
  have hlen' := len_small outs 4 (by decide) hlen
  unfold joinsplit
  simp only [hfee, hrel, hlen, hroom, ↓reduceIte, room_for_world, check_spend_world, accept_fee_world,
    ext_hash_world, verify_world]
  exact (insert_leaves_money t (mark_spent t p root n0 n1 world).1 outs encs _
    (by rw [mark_spent_version]; exact hv) hlen').2.2

/-- A `joinsplit2` that returns leaves the table `mark_spent` left. -/
theorem joinsplit2_nul (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer : Address) (relayer_fee : BoundedNat (2^64))
    (encs : List (List (BoundedNat (2^8)))) (now_s : BoundedNat (2^64)) (cap_ct : List (BoundedNat (2^256)))
    (clock : _root_.Clock.Clock) (world : World)
    (h : joinsplit2.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      now_s cap_ct clock world = .NoAbort) :
    (joinsplit2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s cap_ct
      clock world).1.val.nullifiers = (mark_spent t p root n0 n1 world).1.val.nullifiers := by
  obtain ⟨_, hfee, hrel, hlen, hcap, _, _, _, hroom, _, _, _, hv, _⟩ := joinsplit2_noabort t p cfg proof root n0 n1
    outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s cap_ct clock world h
  have hlen' := len_small outs 4 (by decide) hlen
  unfold joinsplit2
  simp only [hfee, hrel, hlen, hcap, hroom, ↓reduceIte, room_for_world, check_spend_world, accept_fee_world,
    ext_hash_world, verify_world]
  exact (insert_leaves_money t (mark_spent t p root n0 n1 world).1 outs encs _
    (by rw [mark_spent_version]; exact hv) hlen').2.2

/-- A `transfer` that returns passed `check_spend` on its two nullifiers and leaves the table `mark_spent`
left. -/
theorem transfer_nul (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer : Address) (relayer_fee : BoundedNat (2^64))
    (encs : List (List (BoundedNat (2^8)))) (clock : _root_.Clock.Clock)
    (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address) (ge : Bool)
    (h : transfer.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      clock ctx world ga ge = .NoAbort) :
    check_spend.aborts t p.val root n0 n1 world = .NoAbort ∧
    (transfer t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs clock ctx world
      ga ge).1.val.nullifiers = (mark_spent t p root n0 n1 world).1.val.nullifiers := by
  unfold transfer.aborts at h
  obtain ⟨hjs, hp⟩ := ar_bind h
  obtain ⟨_, _, _, _, _, _, hcs, _, _⟩ := joinsplit_noabort t p cfg proof root n0 n1 outs eph_x eph_y fee_ct
    fee_commit relayer_fee _ relayer _ encs _ clock world hjs
  refine ⟨hcs, ?_⟩
  unfold transfer
  exact ((pay_money t _ _ _ _ _ _ _ hp).2.2.2).trans
    (joinsplit_nul t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee _ relayer _ encs _ clock
      world hjs)

/-- The same for `transfer2`. -/
theorem transfer2_nul (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer : Address) (relayer_fee : BoundedNat (2^64))
    (encs : List (List (BoundedNat (2^8)))) (now_s : BoundedNat (2^64)) (cap_ct : List (BoundedNat (2^256)))
    (clock : _root_.Clock.Clock) (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address)
    (ge : Bool)
    (h : transfer2.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      now_s cap_ct clock ctx world ga ge = .NoAbort) :
    check_spend.aborts t p.val root n0 n1 world = .NoAbort ∧
    (transfer2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s cap_ct
      clock ctx world ga ge).1.val.nullifiers = (mark_spent t p root n0 n1 world).1.val.nullifiers := by
  unfold transfer2.aborts at h
  obtain ⟨hjs, hp⟩ := ar_bind h
  obtain ⟨_, _, _, _, _, _, _, _, _, hcs, _, _, _⟩ := joinsplit2_noabort t p cfg proof root n0 n1 outs eph_x eph_y
    fee_ct fee_commit relayer relayer_fee encs now_s cap_ct clock world hjs
  refine ⟨hcs, ?_⟩
  unfold transfer2
  exact ((pay_money t _ _ _ _ _ _ _ hp).2.2.2).trans
    (joinsplit2_nul t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s
      cap_ct clock world hjs)

/-- The same for `withdraw`. -/
theorem withdraw_nul (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (amount : BoundedNat (2^64))
    (recipient relayer : Address) (relayer_fee : BoundedNat (2^64)) (encs : List (List (BoundedNat (2^8))))
    (clock : _root_.Clock.Clock) (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address)
    (ge : Bool)
    (h : withdraw.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient relayer
      relayer_fee encs clock ctx world ga ge = .NoAbort) :
    check_spend.aborts t p.val root n0 n1 world = .NoAbort ∧
    (withdraw t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient relayer relayer_fee
      encs clock ctx world ga ge).1.val.nullifiers = (mark_spent t p root n0 n1 world).1.val.nullifiers := by
  unfold withdraw.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [assert_denom_world] at h
  obtain ⟨hge1, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨hge2, h⟩ := ar_if h
  unfold withdraw.aborts.cont_0.cont_0 at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hjs, h⟩ := ar_bind h
  obtain ⟨hp1, hp2⟩ := ar_bind h
  obtain ⟨_, _, _, _, _, _, hcs, _, _⟩ := joinsplit_noabort t p cfg proof root n0 n1 outs eph_x eph_y fee_ct
    fee_commit relayer_fee recipient relayer _ encs _ clock world hjs
  refine ⟨hcs, ?_⟩
  unfold withdraw
  simp only [assert_denom_world, hge1, hge2, ↓reduceIte]
  exact ((pay_money t _ _ _ _ _ _ _ hp2).2.2.2).trans (((pay_money t _ _ _ _ _ _ _ hp1).2.2.2).trans
    (joinsplit_nul t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient relayer _ encs
      _ clock world hjs))

theorem deposit_nul (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (coin : _root_.Coin.Coin t) (proof : List (BoundedNat (2^8)))
    (note fee_note eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (enc_note enc_fee : List (BoundedNat (2^8)))
    (clock : _root_.Clock.Clock) (ctx : Mutation _root_.Tx_context.TxContext) (world : World)
    (h : deposit.aborts t p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock ctx
      world = .NoAbort) :
    (deposit t p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock ctx
      world).1.val.nullifiers = p.val.nullifiers := by
  unfold deposit.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [assert_denom_world] at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  unfold deposit.aborts.cont_0 at h
  simp only [accept_fee_world] at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  have hv := insert_leaves_version t _ _ _ _ h
  unfold deposit
  simp only [assert_denom_world, room_for_world, hroom, ↓reduceIte]
  rw [(insert_leaves_money t _ _ _ _ ?_ (len_pair _ _ _)).2.2]
  · simp
  · simpa using hv

theorem faucet_grant_nul (p : Mutation (Pool t)) (cap : FaucetCap)
    (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t) (proof : List (BoundedNat (2^8)))
    (note fee_note eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (enc_note enc_fee : List (BoundedNat (2^8)))
    (clock : _root_.Clock.Clock) (world : World)
    (h : faucet_grant.aborts t p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock
      world = .NoAbort) :
    (faucet_grant t p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock
      world).1.val.nullifiers = p.val.nullifiers := by
  unfold faucet_grant.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [faucet_grant_value_world] at h
  obtain ⟨hge, h⟩ := ar_if h
  unfold faucet_grant.aborts.cont_0 at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  unfold faucet_grant.aborts.cont_0.cont_0 at h
  simp only [accept_fee_world] at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  have hv := insert_leaves_version t _ _ _ _ h
  unfold faucet_grant
  simp only [faucet_grant_value_world, room_for_world, hge, hroom, ↓reduceIte]
  rw [(insert_leaves_money t _ _ _ _ ?_ (len_pair _ _ _)).2.2]
  · simp
  · simpa using hv

/-- One call that returns, of a function in `pool.move` that takes `&mut Pool` and is not `#[test_only]`:
`Step a w b w'` holds when some such function, on some arguments, takes a pool with value `a` in world `w` to one
with value `b` in world `w'`. A function that has no world effect keeps `w`.
The 23 constructors are those functions (pool.move `allow_room` to `roll_tree`). -/
inductive Step : Pool t → World → Pool t → World → Prop
  | allow_room (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (cap : PoolAdminCap)
      (p : Mutation (Pool t)) (world : World)
      (h : allow_room.aborts t w cap p = .NoAbort) :
      Step p.val world (allow_room t w cap p).val world
  | deny_room (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (cap : PoolAdminCap)
      (p : Mutation (Pool t)) (world : World)
      (h : deny_room.aborts t w cap p = .NoAbort) :
      Step p.val world (deny_room t w cap p).val world
  | migrate (cap : PoolAdminCap) (p : Mutation (Pool t)) (world : World)
      (h : migrate.aborts t cap p = .NoAbort) :
      Step p.val world (migrate t cap p).val world
  | set_faucet_grant (cap : PoolAdminCap) (p : Mutation (Pool t)) (value : BoundedNat (2^64)) (world : World)
      (h : set_faucet_grant.aborts t cap p value world = .NoAbort) :
      Step p.val world (set_faucet_grant t cap p value world).1.val (set_faucet_grant t cap p value world).2
  | set_edge_fee_cfg (cap : PoolAdminCap) (p : Mutation (Pool t))
      (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
      (world : World)
      (h : set_edge_fee_cfg.aborts t cap p cfg world = .NoAbort) :
      Step p.val world (set_edge_fee_cfg t cap p cfg world).1.val (set_edge_fee_cfg t cap p cfg world).2
  | set_mode (cap : PoolAdminCap) (p : Mutation (Pool t)) (world : World) (mode : BoundedNat (2^8))
      (h : set_mode.aborts t cap p mode = .NoAbort) :
      Step p.val world (set_mode t cap p mode).val world
  | fund_faucet (cap : PoolAdminCap) (p : Mutation (Pool t)) (c : _root_.Coin.Coin t) (world : World)
      (h : fund_faucet.aborts t cap p c world = .NoAbort) :
      Step p.val world (fund_faucet t cap p c world).1.val (fund_faucet t cap p c world).2
  | take_faucet (cap : PoolAdminCap) (p : Mutation (Pool t)) (ctx : Mutation _root_.Tx_context.TxContext)
      (world : World)
      (h : take_faucet.aborts t cap p ctx world = .NoAbort) :
      Step p.val world (take_faucet t cap p ctx world).2.1.val (take_faucet t cap p ctx world).2.2.2
  | pin_vk (cap : PoolAdminCap) (p : Mutation (Pool t)) (vk : _root_.essey_v4_pool.Pool_vk.VerifyingKey)
      (world : World)
      (h : pin_vk.aborts t cap p vk world = .NoAbort) :
      Step p.val world (pin_vk t cap p vk world).1.val (pin_vk t cap p vk world).2
  | deposit (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t) (coin : _root_.Coin.Coin t)
      (proof : List (BoundedNat (2^8)))
      (note fee_note eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (enc_note enc_fee : List (BoundedNat (2^8)))
      (clock : _root_.Clock.Clock) (ctx : Mutation _root_.Tx_context.TxContext) (world : World)
      (h : deposit.aborts t p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock ctx
          world = .NoAbort) :
      Step p.val world
        (deposit t p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock ctx
          world).1.val
        (deposit t p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock ctx
          world).2.2
  | faucet_grant (p : Mutation (Pool t)) (cap : FaucetCap) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
      (proof : List (BoundedNat (2^8)))
      (note fee_note eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (enc_note enc_fee : List (BoundedNat (2^8)))
      (clock : _root_.Clock.Clock) (world : World)
      (h : faucet_grant.aborts t p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock
          world = .NoAbort) :
      Step p.val world
        (faucet_grant t p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock
          world).1.val
        (faucet_grant t p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock
          world).2
  | transfer (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
      (proof : List (BoundedNat (2^8)))
      (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
        (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256))
      (relayer : Address) (relayer_fee : BoundedNat (2^64)) (encs : List (List (BoundedNat (2^8))))
        (clock : _root_.Clock.Clock)
      (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address) (ge : Bool)
      (h : transfer.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs clock
          ctx world ga ge = .NoAbort) :
      Step p.val world
        (transfer t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs clock ctx
          world ga ge).1.val
        (transfer t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs clock ctx
          world ga ge).2.2.1
  | transfer2 (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
      (proof : List (BoundedNat (2^8)))
      (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
        (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256))
      (relayer : Address) (relayer_fee : BoundedNat (2^64)) (encs : List (List (BoundedNat (2^8))))
        (now_s : BoundedNat (2^64))
      (cap_ct : List (BoundedNat (2^256))) (clock : _root_.Clock.Clock) (ctx : Mutation _root_.Tx_context.TxContext)
      (world : World) (ga : Address) (ge : Bool)
      (h : transfer2.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
          now_s cap_ct clock ctx world ga ge = .NoAbort) :
      Step p.val world
        (transfer2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s cap_ct
          clock ctx world ga ge).1.val
        (transfer2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s cap_ct
          clock ctx world ga ge).2.2.1
  | withdraw (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
      (proof : List (BoundedNat (2^8)))
      (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
        (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256))
      (amount : BoundedNat (2^64)) (recipient relayer : Address) (relayer_fee : BoundedNat (2^64))
      (encs : List (List (BoundedNat (2^8)))) (clock : _root_.Clock.Clock)
        (ctx : Mutation _root_.Tx_context.TxContext)
      (world : World) (ga : Address) (ge : Bool)
      (h : withdraw.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient relayer
          relayer_fee encs clock ctx world ga ge = .NoAbort) :
      Step p.val world
        (withdraw t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient relayer relayer_fee
          encs clock ctx world ga ge).1.val
        (withdraw t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient relayer relayer_fee
          encs clock ctx world ga ge).2.2.1
  | room_lock_spend (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (p : Mutation (Pool t)) (x : w)
      (room : _root_.Object.ID) (root n0 n1 change fee_note : BoundedNat (2^256))
      (enc_change enc_fee : List (BoundedNat (2^8))) (world : World)
      (h : room_lock_spend.aborts t w p x room root n0 n1 change fee_note enc_change enc_fee world = .NoAbort) :
      Step p.val world (room_lock_spend t w p x room root n0 n1 change fee_note enc_change enc_fee world).1.val
        (room_lock_spend t w p x room root n0 n1 change fee_note enc_change enc_fee world).2
  | room_spend (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (p : Mutation (Pool t)) (x : w)
      (root n0 n1 : BoundedNat (2^256)) (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8))))
        (world : World)
      (h : room_spend.aborts t w p x root n0 n1 leaves encs world = .NoAbort) :
      Step p.val world (room_spend t w p x root n0 n1 leaves encs world).1.val
        (room_spend t w p x root n0 n1 leaves encs world).2
  | room_apply (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (p : Mutation (Pool t)) (x : w)
      (root : BoundedNat (2^256)) (nulls : List (BoundedNat (2^256))) (leaves : List (BoundedNat (2^256)))
        (encs : List (List (BoundedNat (2^8)))) (world : World)
      (h : room_apply.aborts t w p x root nulls leaves encs world = .NoAbort) :
      Step p.val world (room_apply t w p x root nulls leaves encs world).1.val
        (room_apply t w p x root nulls leaves encs world).2
  | room_insert (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (p : Mutation (Pool t)) (x : w)
      (room : _root_.Object.ID) (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8))))
        (from_reserved : BoundedNat (2^64)) (world : World)
      (h : room_insert.aborts t w p x room leaves encs from_reserved world = .NoAbort) :
      Step p.val world (room_insert t w p x room leaves encs from_reserved world).1.val
        (room_insert t w p x room leaves encs from_reserved world).2
  | room_heartbeat (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (p : Mutation (Pool t)) (x : w)
      (room : _root_.Object.ID) (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8))))
        (world : World)
      (h : room_heartbeat.aborts t w p x room leaves encs world = .NoAbort) :
      Step p.val world (room_heartbeat t w p x room leaves encs world).1.val
        (room_heartbeat t w p x room leaves encs world).2
  | room_reserve (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (p : Mutation (Pool t)) (x : w)
      (room : _root_.Object.ID) (pairs : BoundedNat (2^64)) (world : World)
      (h : room_reserve.aborts t w p x room pairs world = .NoAbort) :
      Step p.val world (room_reserve t w p x room pairs world).1.val (room_reserve t w p x room pairs world).2
  | room_release (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (p : Mutation (Pool t))
      (world : World) (x : w) (room : _root_.Object.ID) (pairs : BoundedNat (2^64))
      (h : room_release.aborts t w p x room pairs = .NoAbort) :
      Step p.val world (room_release t w p x room pairs).val world
  | room_pay_relayer (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (p : Mutation (Pool t))
      (x : w)
      (fee : BoundedNat (2^64)) (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address)
        (ge : Bool)
      (h : room_pay_relayer.aborts t w p x fee ctx world ga ge = .NoAbort) :
      Step p.val world (room_pay_relayer t w p x fee ctx world ga ge).1.val
        (room_pay_relayer t w p x fee ctx world ga ge).2.2.1
  | roll_tree (p : Mutation (Pool t)) (world : World)
      (h : roll_tree.aborts t p world = .NoAbort) :
      Step p.val world (roll_tree t p world).1.val (roll_tree t p world).2
/-- L1.10: no step removes a key from the nullifier table. -/
theorem step_kept {a b : Pool t} {w w' : World} (h : Step t a w b w') : Kept t a b := by
  cases h
  · exact kept_of_nul t (allow_room_nul t _ _ _)
  · exact kept_of_nul t (deny_room_nul t _ _ _)
  · exact kept_of_nul t (migrate_nul t _ _ (by assumption))
  · exact kept_of_nul t (set_faucet_grant_nul t _ _ _ _ (by assumption))
  · exact kept_of_nul t (set_edge_fee_cfg_nul t _ _ _ _ (by assumption))
  · exact kept_of_nul t (set_mode_nul t _ _ _ (by assumption))
  · exact kept_of_nul t (fund_faucet_nul t _ _ _ _)
  · exact kept_of_nul t (take_faucet_nul t _ _ _ _ (by assumption))
  · exact kept_of_nul t (pin_vk_nul t _ _ _ _ (by assumption))
  · exact kept_of_nul t (deposit_nul t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption))
  · exact kept_of_nul t (faucet_grant_nul t _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption))
  · exact kept_trans t (mark_spent_kept t _ _ _ _ _)
      (kept_of_nul t (transfer_nul t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)).2)
  · exact kept_trans t (mark_spent_kept t _ _ _ _ _)
      (kept_of_nul t (transfer2_nul t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)).2)
  · exact kept_trans t (mark_spent_kept t _ _ _ _ _)
      (kept_of_nul t (withdraw_nul t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)).2)
  · exact kept_trans t (mark_spent_kept t _ _ _ _ _)
      (kept_of_nul t (room_lock_spend_nul t _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)).2)
  · exact kept_trans t (mark_spent_kept t _ _ _ _ _)
      (kept_of_nul t (room_spend_nul t _ _ _ _ _ _ _ _ _ (by assumption)).2)
  · exact kept_trans t (mark_spent_kept t _ _ _ _ _)
      (kept_of_nul t (room_apply_nul t _ _ _ _ _ _ _ _ (by assumption)).2)
  · exact kept_of_nul t (room_insert_nul t _ _ _ _ _ _ _ _ (by assumption))
  · exact kept_of_nul t (room_heartbeat_nul t _ _ _ _ _ _ _ (by assumption))
  · exact kept_of_nul t (room_reserve_nul t _ _ _ _ _ _ (by assumption))
  · exact kept_of_nul t (room_release_nul t _ _ _ _ _ (by assumption))
  · exact kept_of_nul t (room_pay_relayer_nul t _ _ _ _ _ _ _ _ (by assumption))
  · exact kept_of_nul t (roll_tree_nul t _ _ (by assumption))

/-- Any finite sequence of steps on one pool, with any change to the world between them (`outside`: whatever other
transactions do, with no condition). The pool value changes only by a step. -/
inductive Steps : Pool t → World → Pool t → World → Prop
  | refl (a : Pool t) (w : World) : Steps a w a w
  | tail {a b c : Pool t} {w w1 w2 : World} : Steps a w b w1 → Step t b w1 c w2 → Steps a w c w2
  | outside {a b : Pool t} {w w1 : World} (w2 : World) : Steps a w b w1 → Steps a w b w2

/-- L1.10 over call sequences: a spent nullifier stays spent, whatever calls and outside changes follow. -/
theorem spent_stays_spent {a b : Pool t} {w w' : World} (h : Steps t a w b w') : Kept t a b := by
  induction h with
  | refl => exact kept_refl t _
  | tail _ hs ih => exact kept_trans t ih (step_kept t hs)
  | outside _ _ ih => exact ih

/-- The six functions that consume notes, each on a call that returns: `Spends a n0 n1 b` holds when one of them,
presenting the nullifiers `n0` and `n1`, takes a pool with value `a` to one with value `b`. `room_apply` presents
`nulls[0]` and `nulls[1]`. -/
inductive Spends : Pool t → BoundedNat (2^256) → BoundedNat (2^256) → Pool t → Prop
  | transfer (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
      (proof : List (BoundedNat (2^8)))
      (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
        (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256))
      (relayer : Address) (relayer_fee : BoundedNat (2^64)) (encs : List (List (BoundedNat (2^8))))
        (clock : _root_.Clock.Clock)
      (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address) (ge : Bool)
      (h : transfer.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs clock
          ctx world ga ge = .NoAbort) :
      Spends p.val n0 n1
        (transfer t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs clock ctx
          world ga ge).1.val
  | transfer2 (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
      (proof : List (BoundedNat (2^8)))
      (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
        (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256))
      (relayer : Address) (relayer_fee : BoundedNat (2^64)) (encs : List (List (BoundedNat (2^8))))
        (now_s : BoundedNat (2^64))
      (cap_ct : List (BoundedNat (2^256))) (clock : _root_.Clock.Clock) (ctx : Mutation _root_.Tx_context.TxContext)
      (world : World) (ga : Address) (ge : Bool)
      (h : transfer2.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
          now_s cap_ct clock ctx world ga ge = .NoAbort) :
      Spends p.val n0 n1
        (transfer2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s cap_ct
          clock ctx world ga ge).1.val
  | withdraw (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
      (proof : List (BoundedNat (2^8)))
      (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
        (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256))
      (amount : BoundedNat (2^64)) (recipient relayer : Address) (relayer_fee : BoundedNat (2^64))
      (encs : List (List (BoundedNat (2^8)))) (clock : _root_.Clock.Clock)
        (ctx : Mutation _root_.Tx_context.TxContext)
      (world : World) (ga : Address) (ge : Bool)
      (h : withdraw.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient relayer
          relayer_fee encs clock ctx world ga ge = .NoAbort) :
      Spends p.val n0 n1
        (withdraw t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient relayer relayer_fee
          encs clock ctx world ga ge).1.val
  | room_lock_spend (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (p : Mutation (Pool t)) (x : w)
      (room : _root_.Object.ID) (root n0 n1 change fee_note : BoundedNat (2^256))
      (enc_change enc_fee : List (BoundedNat (2^8))) (world : World)
      (h : room_lock_spend.aborts t w p x room root n0 n1 change fee_note enc_change enc_fee world = .NoAbort) :
      Spends p.val n0 n1 (room_lock_spend t w p x room root n0 n1 change fee_note enc_change enc_fee world).1.val
  | room_spend (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (p : Mutation (Pool t)) (x : w)
      (root n0 n1 : BoundedNat (2^256)) (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8))))
        (world : World)
      (h : room_spend.aborts t w p x root n0 n1 leaves encs world = .NoAbort) :
      Spends p.val n0 n1 (room_spend t w p x root n0 n1 leaves encs world).1.val
  | room_apply (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (p : Mutation (Pool t)) (x : w)
      (root : BoundedNat (2^256)) (nulls : List (BoundedNat (2^256))) (leaves : List (BoundedNat (2^256)))
        (encs : List (List (BoundedNat (2^8)))) (world : World)
      (h : room_apply.aborts t w p x root nulls leaves encs world = .NoAbort) :
      Spends p.val (_root_.MoveVector.borrow (BoundedNat (2^256)) nulls (0 : BoundedNat (2^64)))
        (_root_.MoveVector.borrow (BoundedNat (2^256)) nulls (1 : BoundedNat (2^64)))
        (room_apply t w p x root nulls leaves encs world).1.val

theorem spends_step {a b : Pool t} {n0 n1 : BoundedNat (2^256)} (h : Spends t a n0 n1 b) :
    ∃ w w', Step t a w b w' := by
  cases h
  · exact ⟨_, _, Step.transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)⟩
  · exact ⟨_, _, Step.transfer2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)⟩
  · exact ⟨_, _, Step.withdraw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)⟩
  · exact ⟨_, _, Step.room_lock_spend _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)⟩
  · exact ⟨_, _, Step.room_spend _ _ _ _ _ _ _ _ _ (by assumption)⟩
  · exact ⟨_, _, Step.room_apply _ _ _ _ _ _ _ _ (by assumption)⟩

/-- L1.8, L1.9 and L1.11 for the six: a spending call returns only if its two nullifiers differ and neither was
spent, and after it both are spent. -/
theorem spends_once {a b : Pool t} {n0 n1 : BoundedNat (2^256)} (h : Spends t a n0 n1 b) :
    n0 ≠ n1 ∧ ¬ Spent t a n0 ∧ ¬ Spent t a n1 ∧ Spent t b n0 ∧ Spent t b n1 := by
  cases h with
  | transfer p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs clock ctx world ga
      ge h =>
    obtain ⟨hcs, hnul⟩ := transfer_nul t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer
      relayer_fee encs clock ctx world ga ge h
    obtain ⟨hne, h0, h1⟩ := check_spend_fresh t p.val root n0 n1 world hcs
    have hb := mark_spent_both t p root n0 n1 world
    unfold Spent at hb ⊢
    rw [hnul]
    exact ⟨hne, h0, h1, hb.1, hb.2⟩
  | transfer2 p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s cap_ct clock
      ctx world ga ge h =>
    obtain ⟨hcs, hnul⟩ := transfer2_nul t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer
      relayer_fee encs now_s cap_ct clock ctx world ga ge h
    obtain ⟨hne, h0, h1⟩ := check_spend_fresh t p.val root n0 n1 world hcs
    have hb := mark_spent_both t p root n0 n1 world
    unfold Spent at hb ⊢
    rw [hnul]
    exact ⟨hne, h0, h1, hb.1, hb.2⟩
  | withdraw p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient relayer relayer_fee encs
      clock ctx world ga ge h =>
    obtain ⟨hcs, hnul⟩ := withdraw_nul t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient
      relayer relayer_fee encs clock ctx world ga ge h
    obtain ⟨hne, h0, h1⟩ := check_spend_fresh t p.val root n0 n1 world hcs
    have hb := mark_spent_both t p root n0 n1 world
    unfold Spent at hb ⊢
    rw [hnul]
    exact ⟨hne, h0, h1, hb.1, hb.2⟩
  | room_lock_spend w p x room root n0 n1 change fee_note enc_change enc_fee world h =>
    obtain ⟨hms, hnul⟩ := room_lock_spend_nul t w p x room root n0 n1 change fee_note enc_change enc_fee world h
    obtain ⟨hne, h0, h1⟩ := check_spend_fresh t p.val root n0 n1 world (mark_spent_checks t p root n0 n1 world hms)
    have hb := mark_spent_both t p root n0 n1 world
    unfold Spent at hb ⊢
    rw [hnul]
    exact ⟨hne, h0, h1, hb.1, hb.2⟩
  | room_spend w p x root n0 n1 leaves encs world h =>
    obtain ⟨hms, hnul⟩ := room_spend_nul t w p x root n0 n1 leaves encs world h
    obtain ⟨hne, h0, h1⟩ := check_spend_fresh t p.val root n0 n1 world (mark_spent_checks t p root n0 n1 world hms)
    have hb := mark_spent_both t p root n0 n1 world
    unfold Spent at hb ⊢
    rw [hnul]
    exact ⟨hne, h0, h1, hb.1, hb.2⟩
  | room_apply w p x root nulls leaves encs world h =>
    obtain ⟨hms, hnul⟩ := room_apply_nul t w p x root nulls leaves encs world h
    obtain ⟨hne, h0, h1⟩ := check_spend_fresh t p.val root _ _ world (mark_spent_checks t p root _ _ world hms)
    have hb := mark_spent_both t p root (_root_.MoveVector.borrow (BoundedNat (2^256)) nulls (0 : BoundedNat (2^64)))
      (_root_.MoveVector.borrow (BoundedNat (2^256)) nulls (1 : BoundedNat (2^64))) world
    unfold Spent at hb ⊢
    rw [hnul]
    exact ⟨hne, h0, h1, hb.1, hb.2⟩

/-- Spend once over call sequences: after a spending call that returns, no later spending call that returns
presents either of its nullifiers, whatever calls and changes to the world run in between. No assumption on those
changes is used. -/
theorem no_second_spend {a b c d : Pool t} {w w' : World} {n0 n1 m0 m1 : BoundedNat (2^256)}
    (h1 : Spends t a n0 n1 b) (hs : Steps t b w c w') (h2 : Spends t c m0 m1 d) :
    m0 ≠ n0 ∧ m0 ≠ n1 ∧ m1 ≠ n0 ∧ m1 ≠ n1 := by
  obtain ⟨_, _, _, hb0, hb1⟩ := spends_once t h1
  obtain ⟨_, hc0, hc1, _, _⟩ := spends_once t h2
  have k := spent_stays_spent t hs
  exact ⟨fun e => hc0 (e ▸ k n0 hb0), fun e => hc0 (e ▸ k n1 hb1), fun e => hc1 (e ▸ k n0 hb0),
    fun e => hc1 (e ▸ k n1 hb1)⟩

end Proofs.PoolSpend
