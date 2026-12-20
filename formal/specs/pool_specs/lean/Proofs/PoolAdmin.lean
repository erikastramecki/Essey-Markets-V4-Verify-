import essey_v4_pool.Pool
import Proofs.PoolFrame
import Proofs.PoolSpend

/-! Key-pin authority of `pool.move` (L1.15, L1.28): which calls can change the verifying keys a pool checks proofs
against. Kinds 10 and 11 are `Pool` fields; kind 12 is the dynamic field `CapsPinKey` under the pool's id, held in
the model's `World`. -/
namespace Proofs.PoolAdmin

open essey_v4_pool.Pool Proofs.PoolFrame Proofs.PoolSpend

variable (t : Type) [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t]

theorem filter_filter_of_imp {α : Type} (p q : α → Bool) (h : ∀ a, p a = true → q a = true) (l : List α) :
    (l.filter q).filter p = l.filter p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases hq : q a = true
    · by_cases hp : p a = true <;> simp [hq, hp, ih]
    · have hp : p a = false := by
        cases hpa : p a
        · rfl
        · exact absurd (h a hpa) hq
      simp [hq, hp, ih]

theorem any_filter_of_imp {α : Type} (f c : α → Bool) (h : ∀ a, f a = true → c a = true) (l : List α) :
    l.any f = (l.filter c).any f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases hc : c a = true
    · simp [hc, ih]
    · have hf : f a = false := by
        cases hfa : f a
        · rfl
        · exact absurd (h a hfa) hc
      simp [hc, hf, ih]

theorem findSome_filter_of_imp {α β : Type} (f : α → Option β) (c : α → Bool) (h : ∀ a, c a = false → f a = none)
    (l : List α) : l.findSome? f = (l.filter c).findSome? f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hc : c a
    · simp [hc, h a hc, ih]
    · simp only [List.filter_cons, hc, if_true]
      rw [List.findSome?_cons, List.findSome?_cons, ih]

/-- A dynamic-field entry filed under the key `CapsPinKey {}`, whatever its parent. -/
def isCaps (e : Nat × Bag.Entry _root_.TyCode) : Bool :=
  Bag.Entry.keyMatches e.2 ({ dummy_field := false } : CapsPinKey)

/-- The world's `CapsPinKey` entries, in order: every pool's pinned kind-12 key. -/
def capsOf (w : World) : List (Nat × Bag.Entry _root_.TyCode) := w.df_entries.filter isCaps

theorem keyMatches_kc {K : Type} [hk : HasCode _root_.TyCode K] [DecidableEq K] (e : Bag.Entry _root_.TyCode) (k : K)
    (h : Bag.Entry.keyMatches e k = true) : e.kc = hk.code := by
  unfold Bag.Entry.keyMatches at h
  split at h
  · assumption
  · cases h

/-- Writing a dynamic field under a key of another type leaves every `CapsPinKey` entry as it was. -/
theorem capsOf_set {K V : Type} [hk : HasCode _root_.TyCode K] [hv : HasCode _root_.TyCode V] [DecidableEq K]
    (hne : hk.code ≠ _root_.TyCode.essey_v4_pool__pool__CapsPinKey) (uid : _root_.Object.UID) (k : K) (v : V)
    (w : World) : capsOf (_root_.Dynamic_field.set K V uid k v w) = capsOf w := by
  unfold capsOf _root_.Dynamic_field.set
  have hhead : isCaps (_root_.Dynamic_field.uidKey uid,
      ({ kc := hk.code, k := hk.proof.symm ▸ k, vc := hv.code, v := hv.proof.symm ▸ v } :
        Bag.Entry _root_.TyCode)) = false := by
    cases hc : isCaps (_root_.Dynamic_field.uidKey uid,
      ({ kc := hk.code, k := hk.proof.symm ▸ k, vc := hv.code, v := hv.proof.symm ▸ v } :
        Bag.Entry _root_.TyCode))
    · rfl
    · exact absurd (keyMatches_kc _ _ hc) hne
  simp only [List.filter_cons, hhead, Bool.false_eq_true, ↓reduceIte]
  apply filter_filter_of_imp
  intro e he
  have hkc := keyMatches_kc _ _ he
  cases hm : Bag.Entry.keyMatches e.2 k
  · simp
  · exact absurd ((keyMatches_kc _ _ hm).symm.trans hkc) hne

theorem capsOf_add {K V : Type} [hk : HasCode _root_.TyCode K] [hv : HasCode _root_.TyCode V] [DecidableEq K]
    (hne : hk.code ≠ _root_.TyCode.essey_v4_pool__pool__CapsPinKey) (uid : _root_.Object.UID) (k : K) (v : V)
    (w : World) : capsOf (_root_.Dynamic_field.add K V uid k v w) = capsOf w :=
  capsOf_set hne uid k v w

theorem capsOf_remove {K V : Type} [hk : HasCode _root_.TyCode K] [hv : HasCode _root_.TyCode V] [DecidableEq K]
    [Inhabited V] (hne : hk.code ≠ _root_.TyCode.essey_v4_pool__pool__CapsPinKey) (uid : _root_.Object.UID) (k : K)
    (w : World) : capsOf (_root_.Dynamic_field.remove K V uid k w).2 = capsOf w := by
  unfold capsOf _root_.Dynamic_field.remove
  apply filter_filter_of_imp
  intro e he
  have hkc := keyMatches_kc _ _ he
  cases hm : Bag.Entry.keyMatches e.2 k
  · simp
  · exact absurd ((keyMatches_kc _ _ hm).symm.trans hkc) hne

theorem capsOf_emit (E : Type) [BEq E] [Inhabited E] (e : E) (w : World) :
    capsOf (_root_.Event.emit E e w) = capsOf w := by
  unfold capsOf _root_.Event.emit
  simp

theorem capsOf_object_new (ctx : _root_.Tx_context.TxContext) (w : World) :
    capsOf (_root_.Object.new ctx w).2.2 = capsOf w := by
  unfold capsOf
  simp

omit [HasCode _root_.TyCode t] in
theorem capsOf_from_balance (b : _root_.Balance.Balance t) (ctx : Mutation _root_.Tx_context.TxContext) (w : World) :
    capsOf (_root_.Coin.from_balance t b ctx w).2.2 = capsOf w := by
  unfold capsOf _root_.Coin.from_balance
  simp

theorem capsOf_transfer_impl (c : _root_.Coin.Coin t) (to : Address) (w : World) :
    capsOf (_root_.Transfer.transfer_impl (_root_.Coin.Coin t) c to w) = capsOf w := by
  unfold capsOf
  simp

theorem capsOf_set_active (uid : _root_.Object.UID) (k : ActiveTreeKey) (v : _root_.essey_v4_pool.Merkle_tree.Tree)
    (w : World) :
    capsOf (_root_.Dynamic_field.set ActiveTreeKey _root_.essey_v4_pool.Merkle_tree.Tree uid k v w) = capsOf w :=
  capsOf_set (by decide) uid k v w

theorem capsOf_set_old_root (uid : _root_.Object.UID) (k : OldRootKey) (v : Bool) (w : World) :
    capsOf (_root_.Dynamic_field.set OldRootKey Bool uid k v w) = capsOf w :=
  capsOf_set (by decide) uid k v w

/-- The pool fields `verify` reads a key from or is switched by, with the id the kind-12 key is filed under:
`(id, pvk_js, pvk_dep, vk_js_version, vk_dep_version, vk_js_hash, vk_dep_hash, stub)`. -/
def vkOf (p : Pool t) := (p.id, p.pvk_js, p.pvk_dep, p.vk_js_version, p.vk_dep_version, p.vk_js_hash, p.vk_dep_hash,
  p.stub)

theorem active_mut_world (p : Mutation (Pool t)) (world : World) : (active_mut t p world).2.2 = world := by
  unfold active_mut
  have h := tree_no_world t p.val world
  rcases hT : tree_no t p.val world with ⟨n, w1⟩
  rw [hT] at h
  simp only at h
  subst h
  simp [_root_.Dynamic_field.borrow]
  split <;> rfl

theorem mark_spent_vk (p : Mutation (Pool t)) (root n0 n1 : BoundedNat (2^256)) (world : World) :
    vkOf t (mark_spent t p root n0 n1 world).1.val = vkOf t p.val ∧
    capsOf (mark_spent t p root n0 n1 world).2 = capsOf world := by
  unfold mark_spent vkOf
  simp [check_spend_world, capsOf_emit]

/-- The insert loop over an even leaf count, from an even index, writes no key field and no `CapsPinKey` entry. -/
theorem insert_loop_vk (V : _) (C : List (Nat × Bag.Entry _root_.TyCode)) : ∀ (k : Nat) (p : Mutation (Pool t))
    (i : BoundedNat (2^64)) (w : World) (pid : _root_.Object.ID) (n base : BoundedNat (2^64))
    (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8)))) (w0 : World),
    n.val - i.val ≤ k → n.val % 2 = 0 → i.val % 2 = 0 → vkOf t p.val = V → capsOf w = C →
    vkOf t (insert_leaves.while_0 t p i w pid n base leaves encs w0).1.val = V ∧
    capsOf (insert_leaves.while_0 t p i w pid n base leaves encs w0).2 = C := by
  intro k
  induction k with
  | zero =>
    intro p i w pid n base leaves encs w0 hk hn hi hu hw
    have hlt : BoundedNat.lt i n = false := by
      unfold BoundedNat.lt
      cases h : Nat.blt i.val n.val
      · rfl
      · rw [Nat.blt_eq] at h; omega
    rw [insert_leaves.while_0.eq_1]
    simp [hlt, insert_leaves.while_0.after, hu, hw]
  | succ k ih =>
    intro p i w pid n base leaves encs w0 hk hn hi hu hw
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
      have hw3 := active_mut_world t p w
      rcases hA : active_mut t p w with ⟨tm, p2, w3⟩
      have hp2 : p2 = p := by
        have h := active_mut_pool t p w
        rw [hA] at h
        exact h
      rw [hA] at hw3
      simp only at hw3
      subst hp2
      subst hw3
      subst hu
      subst hw
      simp only [hlt, if_true]
      refine ih _ _ _ _ _ _ _ _ _ ?_ hn ?_ ?_ ?_
      · rw [hadd]; omega
      · rw [hadd]; omega
      · repeat' split
        all_goals simp [vkOf]
      · repeat' split
        all_goals simp [capsOf_emit, capsOf_set_active]
    · simp only [Bool.not_eq_true] at hlt
      simp [hlt, insert_leaves.while_0.after, hu, hw]

theorem insert_leaves_vk (p : Mutation (Pool t)) (leaves : List (BoundedNat (2^256)))
    (encs : List (List (BoundedNat (2^8)))) (world : World)
    (hv : BoundedNat.eq p.val.version (2 : BoundedNat (2^16)) = true)
    (hn : (_root_.MoveVector.length (BoundedNat (2^256)) leaves).val % 2 = 0) :
    vkOf t (insert_leaves t p leaves encs world).1.val = vkOf t p.val ∧
    capsOf (insert_leaves t p leaves encs world).2 = capsOf world := by
  unfold insert_leaves
  simp only [hv, if_true]
  rw [tree_no_world]
  exact insert_loop_vk t _ _ _ p _ _ _ _ _ _ _ _ (Nat.le_refl _) hn rfl rfl rfl

theorem capsOf_remove_active (uid : _root_.Object.UID) (k : ActiveTreeKey) (w : World) :
    capsOf (_root_.Dynamic_field.remove ActiveTreeKey _root_.essey_v4_pool.Merkle_tree.Tree uid k w).2 = capsOf w :=
  capsOf_remove (by decide) uid k w

theorem capsOf_set_tree_no (uid : _root_.Object.UID) (k : TreeNoKey) (v : BoundedNat (2^64)) (w : World) :
    capsOf (_root_.Dynamic_field.set TreeNoKey (BoundedNat (2^64)) uid k v w) = capsOf w :=
  capsOf_set (by decide) uid k v w

theorem capsOf_set_grant (uid : _root_.Object.UID) (k : GrantKey) (v : BoundedNat (2^64)) (w : World) :
    capsOf (_root_.Dynamic_field.set GrantKey (BoundedNat (2^64)) uid k v w) = capsOf w :=
  capsOf_set (by decide) uid k v w

theorem capsOf_set_edge (uid : _root_.Object.UID) (k : EdgeFeeKey) (v : _root_.Object.ID) (w : World) :
    capsOf (_root_.Dynamic_field.set EdgeFeeKey _root_.Object.ID uid k v w) = capsOf w :=
  capsOf_set (by decide) uid k v w

/-- "The result carries world `w`" passes to the fixpoint of a loop that returns a tree and a world. -/
theorem world_kept_admissible {A B : Type} (w : World) :
    Lean.Order.admissible (fun (g : A → B →
      Prover.World.ReadOnlyWorldResult World _root_.essey_v4_pool.Merkle_tree.Tree w) => ∀ a b, (g a b).2 = w) := by
  apply Lean.Order.admissible_pi_apply (P := fun (_ : A) (ga : B →
    Prover.World.ReadOnlyWorldResult World _root_.essey_v4_pool.Merkle_tree.Tree w) => ∀ b, (ga b).2 = w)
  intro a
  apply Lean.Order.admissible_pi_apply (P := fun (_ : B)
    (r : Prover.World.ReadOnlyWorldResult World _root_.essey_v4_pool.Merkle_tree.Tree w) => r.2 = w)
  intro b
  exact Lean.Order.admissible_flatOrder _ rfl

/-- `merkle_tree::new` reads the world and returns it as it was: its three loops only build vectors. -/
theorem merkle_new_loop2_world (i : BoundedNat (2^64)) (roots : List (BoundedNat (2^256))) (lv : BoundedNat (2^64))
    (r : BoundedNat (2^256)) (f z : List (BoundedNat (2^256))) (w : World) :
    (_root_.essey_v4_pool.Merkle_tree.new.while_2 i roots lv r f z w).2 = w := by
  have h := _root_.essey_v4_pool.Merkle_tree.new.while_2.fixpoint_induct lv r f z w
    (motive := fun g => ∀ i roots, (g i roots).2 = w)
    (world_kept_admissible w)
    (by
      intro g ih i roots
      simp only []
      split
      · exact ih _ _
      · rfl)
  exact h i roots

theorem merkle_new_loop1_world (f : List (BoundedNat (2^256))) (i lv : BoundedNat (2^64)) (r : BoundedNat (2^256))
    (z : List (BoundedNat (2^256))) (w : World) :
    (_root_.essey_v4_pool.Merkle_tree.new.while_1 f i lv r z w).2 = w := by
  have h := _root_.essey_v4_pool.Merkle_tree.new.while_1.fixpoint_induct lv r z w
    (motive := fun g => ∀ f i, (g f i).2 = w)
    (world_kept_admissible w)
    (by
      intro g ih f i
      simp only []
      split
      · exact ih _ _
      · exact merkle_new_loop2_world _ _ _ _ _ _ _)
  exact h f i

theorem merkle_new_loop0_world (i : BoundedNat (2^64)) (z : List (BoundedNat (2^256))) (lv : BoundedNat (2^64))
    (w : World) : (_root_.essey_v4_pool.Merkle_tree.new.while_0 i z lv w).2 = w := by
  have h := _root_.essey_v4_pool.Merkle_tree.new.while_0.fixpoint_induct lv w
    (motive := fun g => ∀ i z, (g i z).2 = w)
    (world_kept_admissible w)
    (by
      intro g ih i z
      simp only []
      split
      · exact ih _ _
      · exact merkle_new_loop1_world _ _ _ _ _ _)
  exact h i z

theorem merkle_new_world (lv : BoundedNat (2^64)) (w : World) :
    (_root_.essey_v4_pool.Merkle_tree.new lv w).2 = w := by
  unfold _root_.essey_v4_pool.Merkle_tree.new
  have hz : (_root_.essey_v4_pool.Merkle_tree.zero_leaf w).2 = w := rfl
  rcases hZ : _root_.essey_v4_pool.Merkle_tree.zero_leaf w with ⟨a, w1⟩
  rw [hZ] at hz
  simp only at hz
  subst hz
  simp only []
  repeat' split
  all_goals first | exact merkle_new_loop0_world _ _ _ _ | rfl

/-- `keep_roots` files old roots under `OldRootKey`: no key field and no `CapsPinKey` entry is written. -/
theorem keep_roots_loop_vk (V : _) (C : List (Nat × Bag.Entry _root_.TyCode)) : ∀ (k : Nat)
    (p : Mutation (Pool t)) (i : BoundedNat (2^64)) (w : World) (roots : List (BoundedNat (2^256))) (w0 : World),
    (_root_.MoveVector.length (BoundedNat (2^256)) roots).val - i.val ≤ k → vkOf t p.val = V → capsOf w = C →
    vkOf t (keep_roots.while_0 t p i w roots w0).1.val = V ∧ capsOf (keep_roots.while_0 t p i w roots w0).2 = C := by
  intro k
  induction k with
  | zero =>
    intro p i w roots w0 hk hu hw
    have hlt : BoundedNat.lt i (_root_.MoveVector.length (BoundedNat (2^256)) roots) = false := by
      unfold BoundedNat.lt
      cases h : Nat.blt i.val (_root_.MoveVector.length (BoundedNat (2^256)) roots).val
      · rfl
      · rw [Nat.blt_eq] at h; omega
    rw [keep_roots.while_0.eq_1]
    simp [hlt, keep_roots.while_0.after, hu, hw]
  | succ k ih =>
    intro p i w roots w0 hk hu hw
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
      subst hu
      subst hw
      simp only [hlt, if_true]
      refine ih _ _ _ _ _ ?_ ?_ ?_
      · rw [hadd]; omega
      · repeat' split
        all_goals simp [vkOf]
      · repeat' split
        all_goals simp [capsOf_set_old_root, _root_.Dynamic_field.has]
    · simp only [Bool.not_eq_true] at hlt
      simp [hlt, keep_roots.while_0.after, hu, hw]

theorem keep_roots_vk (p : Mutation (Pool t)) (tree : _root_.essey_v4_pool.Merkle_tree.Tree) (world : World) :
    vkOf t (keep_roots t p tree world).1.val = vkOf t p.val ∧ capsOf (keep_roots t p tree world).2 = capsOf world := by
  unfold keep_roots
  exact keep_roots_loop_vk t _ _ _ p _ _ _ _ (Nat.le_refl _) rfl rfl

theorem pay_vk (p : Mutation (Pool t)) (amount : BoundedNat (2^64)) (to : Address)
    (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address) (ge : Bool)
    (h : pay.aborts t p amount to ctx world ga ge = .NoAbort) :
    vkOf t (pay t p amount to ctx world ga ge).1.val = vkOf t p.val ∧
    capsOf (pay t p amount to ctx world ga ge).2.2.1 = capsOf world := by
  cases h0 : BoundedNat.eq amount (0 : BoundedNat (2^64))
  · have hge : BoundedNat.ge (_root_.Balance.value t p.val.balance) amount = true := by
      unfold pay.aborts at h
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      exact (ar_if h).1
    have hge' : BoundedNat.ge p.val.balance.value amount = true := by
      simpa [_root_.Balance.value] using hge
    unfold pay
    simp [h0, hge', _root_.Balance.split, _root_.Balance.value, vkOf, capsOf_transfer_impl, capsOf_from_balance]
  · unfold pay
    simp [h0]

theorem len_even (outs : List (BoundedNat (2^256))) (k : BoundedNat (2^64)) (hk : k.val % 2 = 0)
    (h : BoundedNat.eq (_root_.MoveVector.length (BoundedNat (2^256)) outs) k = true) :
    (_root_.MoveVector.length (BoundedNat (2^256)) outs).val % 2 = 0 := by
  have hv : (_root_.MoveVector.length (BoundedNat (2^256)) outs).val = k.val := by
    simpa [BoundedNat.eq] using h
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem joinsplit_vk (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer_fee : BoundedNat (2^64))
    (recipient relayer : Address) (public_amount : BoundedNat (2^256)) (encs : List (List (BoundedNat (2^8))))
    (kind : BoundedNat (2^8)) (clock : _root_.Clock.Clock) (world : World)
    (h : joinsplit.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient
      relayer public_amount encs kind clock world = .NoAbort) :
    vkOf t (joinsplit t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient relayer
      public_amount encs kind clock world).1.val = vkOf t p.val ∧
    capsOf (joinsplit t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient relayer
      public_amount encs kind clock world).2 = capsOf world := by
  obtain ⟨_, _, hfee, hrel, hlen, hroom, _, _, hv, _⟩ := joinsplit_noabort t p cfg proof root n0 n1 outs eph_x
    eph_y fee_ct fee_commit relayer_fee recipient relayer public_amount encs kind clock world h
  have hlen' := len_even outs 4 (by decide) hlen
  unfold joinsplit
  simp only [hfee, hrel, hlen, hroom, ↓reduceIte, room_for_world, check_spend_world, accept_fee_world,
    ext_hash_world, verify_world]
  have hm := mark_spent_vk t p root n0 n1 world
  have hi := insert_leaves_vk t (mark_spent t p root n0 n1 world).1 outs encs (mark_spent t p root n0 n1 world).2
    (by rw [mark_spent_version]; exact hv) hlen'
  exact ⟨hi.1.trans hm.1, hi.2.trans hm.2⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem joinsplit2_vk (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer : Address) (relayer_fee : BoundedNat (2^64))
    (encs : List (List (BoundedNat (2^8)))) (now_s : BoundedNat (2^64)) (cap_ct : List (BoundedNat (2^256)))
    (clock : _root_.Clock.Clock) (world : World)
    (h : joinsplit2.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      now_s cap_ct clock world = .NoAbort) :
    vkOf t (joinsplit2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s
      cap_ct clock world).1.val = vkOf t p.val ∧
    capsOf (joinsplit2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s
      cap_ct clock world).2 = capsOf world := by
  obtain ⟨_, hfee, hrel, hlen, hcap, _, _, _, hroom, _, _, _, hv, _⟩ := joinsplit2_noabort t p cfg proof root n0 n1
    outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s cap_ct clock world h
  have hlen' := len_even outs 4 (by decide) hlen
  unfold joinsplit2
  simp only [hfee, hrel, hlen, hcap, hroom, ↓reduceIte, room_for_world, check_spend_world, accept_fee_world,
    ext_hash_world, verify_world]
  have hm := mark_spent_vk t p root n0 n1 world
  have hi := insert_leaves_vk t (mark_spent t p root n0 n1 world).1 outs encs (mark_spent t p root n0 n1 world).2
    (by rw [mark_spent_version]; exact hv) hlen'
  exact ⟨hi.1.trans hm.1, hi.2.trans hm.2⟩

theorem len_pair_even (i : Nat) (a b : BoundedNat (2^256)) :
    (_root_.MoveVector.length (BoundedNat (2^256))
      (_root_.MoveVector.push_back (BoundedNat (2^256))
        (_root_.MoveVector.push_back (BoundedNat (2^256))
          (@Prover.Mutation.Mutation.ofLocal AnyKey _ i (_root_.MoveVector.empty (BoundedNat (2^256)))).val a)
        b)).val % 2 = 0 := by
  simp [_root_.MoveVector.length, _root_.MoveVector.push_back, _root_.MoveVector.empty]

theorem credit_reserved_vk (p : Mutation (Pool t)) (room : _root_.Object.ID) (pairs : BoundedNat (2^64)) :
    vkOf t (credit_reserved t p room pairs).val = vkOf t p.val := by
  unfold credit_reserved vkOf
  simp only []
  split <;> simp

theorem debit_reserved_vk (p : Mutation (Pool t)) (room : _root_.Object.ID) (pairs : BoundedNat (2^64)) :
    vkOf t (debit_reserved t p room pairs).val = vkOf t p.val := by
  unfold debit_reserved vkOf
  by_cases hz : BoundedNat.eq pairs (0 : BoundedNat (2^64)) = true <;> simp [hz]

theorem allow_room_vk (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (cap : PoolAdminCap)
    (p : Mutation (Pool t)) : vkOf t (allow_room t w cap p).val = vkOf t p.val := by
  unfold allow_room vkOf
  simp only []
  split <;> simp

theorem deny_room_vk (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (cap : PoolAdminCap)
    (p : Mutation (Pool t)) : vkOf t (deny_room t w cap p).val = vkOf t p.val := by
  unfold deny_room vkOf
  simp only []
  split <;> simp

theorem migrate_vk (cap : PoolAdminCap) (p : Mutation (Pool t)) (h : migrate.aborts t cap p = .NoAbort) :
    vkOf t (migrate t cap p).val = vkOf t p.val := by
  unfold migrate.aborts at h
  obtain ⟨hc, _⟩ := ar_if h
  unfold migrate vkOf
  simp [hc]

theorem set_mode_vk (cap : PoolAdminCap) (p : Mutation (Pool t)) (mode : BoundedNat (2^8))
    (h : set_mode.aborts t cap p mode = .NoAbort) : vkOf t (set_mode t cap p mode).val = vkOf t p.val := by
  unfold set_mode.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hc, _⟩ := ar_if h
  unfold set_mode vkOf
  simp [hc]

theorem fund_faucet_vk (cap : PoolAdminCap) (p : Mutation (Pool t)) (c : _root_.Coin.Coin t) (world : World) :
    vkOf t (fund_faucet t cap p c world).1.val = vkOf t p.val ∧
    capsOf (fund_faucet t cap p c world).2 = capsOf world := by
  unfold fund_faucet vkOf
  simp [_root_.Coin.into_balance]

theorem take_faucet_vk (cap : PoolAdminCap) (p : Mutation (Pool t)) (ctx : Mutation _root_.Tx_context.TxContext)
    (world : World) (h : take_faucet.aborts t cap p ctx world = .NoAbort) :
    vkOf t (take_faucet t cap p ctx world).2.1.val = vkOf t p.val ∧
    capsOf (take_faucet t cap p ctx world).2.2.2 = capsOf world := by
  unfold take_faucet.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hc, _⟩ := ar_if h
  unfold take_faucet vkOf
  simp [hc, capsOf_from_balance]

theorem set_faucet_grant_vk (cap : PoolAdminCap) (p : Mutation (Pool t)) (value : BoundedNat (2^64))
    (world : World) (h : set_faucet_grant.aborts t cap p value world = .NoAbort) :
    vkOf t (set_faucet_grant t cap p value world).1.val = vkOf t p.val ∧
    capsOf (set_faucet_grant t cap p value world).2 = capsOf world := by
  unfold set_faucet_grant.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hc, _⟩ := ar_if h
  unfold set_faucet_grant vkOf
  simp only [hc, ↓reduceIte]
  repeat' split
  all_goals simp_all [-Nat.reducePow, capsOf_set_grant, _root_.Dynamic_field.has, _root_.Dynamic_field.borrow]

theorem set_edge_fee_cfg_vk (cap : PoolAdminCap) (p : Mutation (Pool t))
    (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t) (world : World)
    (h : set_edge_fee_cfg.aborts t cap p cfg world = .NoAbort) :
    vkOf t (set_edge_fee_cfg t cap p cfg world).1.val = vkOf t p.val ∧
    capsOf (set_edge_fee_cfg t cap p cfg world).2 = capsOf world := by
  unfold set_edge_fee_cfg.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hc, _⟩ := ar_if h
  unfold set_edge_fee_cfg vkOf
  simp only [hc, ↓reduceIte]
  repeat' split
  all_goals simp_all [capsOf_set_edge, _root_.Dynamic_field.has, _root_.Dynamic_field.borrow]

/-- Each key field `keep_roots` leaves, one equation a field. -/
theorem keep_roots_fields (p : Mutation (Pool t)) (tree : _root_.essey_v4_pool.Merkle_tree.Tree) (world : World) :
    (keep_roots t p tree world).1.val.id = p.val.id ∧
    (keep_roots t p tree world).1.val.pvk_js = p.val.pvk_js ∧
    (keep_roots t p tree world).1.val.pvk_dep = p.val.pvk_dep ∧
    (keep_roots t p tree world).1.val.vk_js_version = p.val.vk_js_version ∧
    (keep_roots t p tree world).1.val.vk_dep_version = p.val.vk_dep_version ∧
    (keep_roots t p tree world).1.val.vk_js_hash = p.val.vk_js_hash ∧
    (keep_roots t p tree world).1.val.vk_dep_hash = p.val.vk_dep_hash ∧
    (keep_roots t p tree world).1.val.stub = p.val.stub := by
  have h := (keep_roots_vk t p tree world).1
  simpa [vkOf] using h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem roll_tree_vk (p : Mutation (Pool t)) (world : World) (h : roll_tree.aborts t p world = .NoAbort) :
    vkOf t (roll_tree t p world).1.val = vkOf t p.val ∧ capsOf (roll_tree t p world).2 = capsOf world := by
  unfold roll_tree.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, _⟩ := ar_if h
  unfold roll_tree vkOf
  simp only [room_for_world, hroom, ↓reduceIte]
  repeat' split
  all_goals simp [-Nat.reducePow, keep_roots_fields, (keep_roots_vk t _ _ _).2, capsOf_emit, capsOf_set_active,
    capsOf_set_tree_no, capsOf_remove_active, merkle_new_world, tree_no_world, _root_.Dynamic_field.borrow]

theorem room_release_vk (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (pairs : BoundedNat (2^64)) (h : room_release.aborts t w p x room pairs = .NoAbort) :
    vkOf t (room_release t w p x room pairs).val = vkOf t p.val := by
  unfold room_release.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hge, _⟩ := ar_if h
  unfold room_release
  simp only [hge, ↓reduceIte]
  by_cases hz : BoundedNat.eq pairs (0 : BoundedNat (2^64)) = true <;> simp [hz, debit_reserved_vk]

theorem room_reserve_vk (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (pairs : BoundedNat (2^64)) (world : World) (h : room_reserve.aborts t w p x room pairs world = .NoAbort) :
    vkOf t (room_reserve t w p x room pairs world).1.val = vkOf t p.val ∧
    capsOf (room_reserve t w p x room pairs world).2 = capsOf world := by
  unfold room_reserve.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  have hroom : (room_for t p.val (BoundedNat.add ((BoundedNat.convert p.val.reserved_pairs) : BoundedU128)
      ((BoundedNat.convert pairs) : BoundedU128)) (0 : BoundedNat (2^128)) true world).1 = true := (ar_if h).1
  unfold room_reserve
  simp only [room_for_world, hroom, ↓reduceIte]
  exact ⟨credit_reserved_vk t _ _ _, trivial⟩

theorem room_pay_relayer_vk (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (fee : BoundedNat (2^64))
    (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address) (ge : Bool)
    (h : room_pay_relayer.aborts t w p x fee ctx world ga ge = .NoAbort) :
    vkOf t (room_pay_relayer t w p x fee ctx world ga ge).1.val = vkOf t p.val ∧
    capsOf (room_pay_relayer t w p x fee ctx world ga ge).2.2.1 = capsOf world := by
  unfold room_pay_relayer.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hfee, hp⟩ := ar_if h
  unfold room_pay_relayer
  simp only [hfee, ↓reduceIte]
  exact pay_vk t _ _ _ _ _ _ _ hp

theorem room_spend_vk (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (root n0 n1 : BoundedNat (2^256))
    (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8)))) (world : World)
    (h : room_spend.aborts t w p x root n0 n1 leaves encs world = .NoAbort) :
    vkOf t (room_spend t w p x root n0 n1 leaves encs world).1.val = vkOf t p.val ∧
    capsOf (room_spend t w p x root n0 n1 leaves encs world).2 = capsOf world := by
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
  have he := leaves_ok_even leaves encs hlo
  have hm := mark_spent_vk t p root n0 n1 world
  unfold room_spend
  simp only [room_for_world, hroom, ↓reduceIte]
  exact ⟨(insert_leaves_vk t _ leaves encs _ hv he).1.trans hm.1,
    (insert_leaves_vk t _ leaves encs _ hv he).2.trans hm.2⟩

theorem room_apply_vk (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (root : BoundedNat (2^256))
    (nulls leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8)))) (world : World)
    (h : room_apply.aborts t w p x root nulls leaves encs world = .NoAbort) :
    vkOf t (room_apply t w p x root nulls leaves encs world).1.val = vkOf t p.val ∧
    capsOf (room_apply t w p x root nulls leaves encs world).2 = capsOf world := by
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
  have he := leaves_ok_even leaves encs hlo
  have hm := mark_spent_vk t p root (_root_.MoveVector.borrow (BoundedNat (2^256)) nulls (0 : BoundedNat (2^64)))
    (_root_.MoveVector.borrow (BoundedNat (2^256)) nulls (1 : BoundedNat (2^64))) world
  unfold room_apply
  simp only [hn2, hl4, room_for_world, hroom, ↓reduceIte]
  exact ⟨(insert_leaves_vk t _ leaves encs _ hv he).1.trans hm.1,
    (insert_leaves_vk t _ leaves encs _ hv he).2.trans hm.2⟩

theorem room_lock_spend_vk (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (root n0 n1 change fee_note : BoundedNat (2^256)) (enc_change enc_fee : List (BoundedNat (2^8)))
    (world : World)
    (h : room_lock_spend.aborts t w p x room root n0 n1 change fee_note enc_change enc_fee world = .NoAbort) :
    vkOf t (room_lock_spend t w p x room root n0 n1 change fee_note enc_change enc_fee world).1.val = vkOf t p.val ∧
    capsOf (room_lock_spend t w p x room root n0 n1 change fee_note enc_change enc_fee world).2 = capsOf world := by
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
  have he := leaves_ok_even _ _ hlo
  have hm := mark_spent_vk t p root n0 n1 world
  unfold room_lock_spend
  simp only [room_for_world, hroom, ↓reduceIte]
  exact ⟨(credit_reserved_vk t _ _ _).trans ((insert_leaves_vk t _ _ _ _ hv he).1.trans hm.1),
    (insert_leaves_vk t _ _ _ _ hv he).2.trans hm.2⟩

theorem room_insert_vk (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8)))) (from_reserved : BoundedNat (2^64))
    (world : World) (h : room_insert.aborts t w p x room leaves encs from_reserved world = .NoAbort) :
    vkOf t (room_insert t w p x room leaves encs from_reserved world).1.val = vkOf t p.val ∧
    capsOf (room_insert t w p x room leaves encs from_reserved world).2 = capsOf world := by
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
  have he := leaves_ok_even leaves encs hlo
  unfold room_insert
  simp only [hres, room_for_world, hroom, ↓reduceIte]
  exact ⟨(debit_reserved_vk t _ _ _).trans (insert_leaves_vk t _ leaves encs _ hv he).1,
    (insert_leaves_vk t _ leaves encs _ hv he).2⟩

theorem room_heartbeat_vk (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8)))) (world : World)
    (h : room_heartbeat.aborts t w p x room leaves encs world = .NoAbort) :
    vkOf t (room_heartbeat t w p x room leaves encs world).1.val = vkOf t p.val ∧
    capsOf (room_heartbeat t w p x room leaves encs world).2 = capsOf world := by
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
  have he := leaves_ok_even leaves encs hlo
  unfold room_heartbeat
  simp only [hl2, hge, room_for_world, hroom, ↓reduceIte]
  exact ⟨(credit_reserved_vk t _ _ _).trans
      ((insert_leaves_vk t _ leaves encs _ hv he).1.trans (debit_reserved_vk t _ _ _)),
    (insert_leaves_vk t _ leaves encs _ hv he).2⟩

theorem transfer_vk (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer : Address) (relayer_fee : BoundedNat (2^64))
    (encs : List (List (BoundedNat (2^8)))) (clock : _root_.Clock.Clock)
    (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address) (ge : Bool)
    (h : transfer.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      clock ctx world ga ge = .NoAbort) :
    vkOf t (transfer t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs clock ctx
      world ga ge).1.val = vkOf t p.val ∧
    capsOf (transfer t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs clock ctx
      world ga ge).2.2.1 = capsOf world := by
  unfold transfer.aborts at h
  obtain ⟨hjs, hp⟩ := ar_bind h
  have hj := joinsplit_vk t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee _ relayer _ encs
    _ clock world hjs
  have hpv := pay_vk t _ _ _ _ _ _ _ hp
  unfold transfer
  exact ⟨hpv.1.trans hj.1, hpv.2.trans hj.2⟩

theorem transfer2_vk (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer : Address) (relayer_fee : BoundedNat (2^64))
    (encs : List (List (BoundedNat (2^8)))) (now_s : BoundedNat (2^64)) (cap_ct : List (BoundedNat (2^256)))
    (clock : _root_.Clock.Clock) (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address)
    (ge : Bool)
    (h : transfer2.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      now_s cap_ct clock ctx world ga ge = .NoAbort) :
    vkOf t (transfer2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s
      cap_ct clock ctx world ga ge).1.val = vkOf t p.val ∧
    capsOf (transfer2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s
      cap_ct clock ctx world ga ge).2.2.1 = capsOf world := by
  unfold transfer2.aborts at h
  obtain ⟨hjs, hp⟩ := ar_bind h
  have hj := joinsplit2_vk t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
    now_s cap_ct clock world hjs
  have hpv := pay_vk t _ _ _ _ _ _ _ hp
  unfold transfer2
  exact ⟨hpv.1.trans hj.1, hpv.2.trans hj.2⟩

theorem withdraw_vk (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (amount : BoundedNat (2^64))
    (recipient relayer : Address) (relayer_fee : BoundedNat (2^64)) (encs : List (List (BoundedNat (2^8))))
    (clock : _root_.Clock.Clock) (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address)
    (ge : Bool)
    (h : withdraw.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient relayer
      relayer_fee encs clock ctx world ga ge = .NoAbort) :
    vkOf t (withdraw t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient relayer
      relayer_fee encs clock ctx world ga ge).1.val = vkOf t p.val ∧
    capsOf (withdraw t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient relayer
      relayer_fee encs clock ctx world ga ge).2.2.1 = capsOf world := by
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
  have hj := joinsplit_vk t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient relayer
    _ encs _ clock world hjs
  have hv1 := pay_vk t _ _ _ _ _ _ _ hp1
  have hv2 := pay_vk t _ _ _ _ _ _ _ hp2
  unfold withdraw
  simp only [assert_denom_world, hge1, hge2, ↓reduceIte]
  exact ⟨hv2.1.trans (hv1.1.trans hj.1), hv2.2.trans (hv1.2.trans hj.2)⟩

theorem deposit_vk (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (coin : _root_.Coin.Coin t) (proof : List (BoundedNat (2^8)))
    (note fee_note eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (enc_note enc_fee : List (BoundedNat (2^8)))
    (clock : _root_.Clock.Clock) (ctx : Mutation _root_.Tx_context.TxContext) (world : World)
    (h : deposit.aborts t p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock ctx
      world = .NoAbort) :
    vkOf t (deposit t p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock ctx
      world).1.val = vkOf t p.val ∧
    capsOf (deposit t p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock ctx
      world).2.2 = capsOf world := by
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
  refine ⟨(insert_leaves_vk t _ _ _ _ ?_ (len_pair_even _ _ _)).1.trans ?_,
    (insert_leaves_vk t _ _ _ _ ?_ (len_pair_even _ _ _)).2.trans ?_⟩
  · simpa using hv
  · simp [vkOf]
  · simpa using hv
  · simp [verify_world, accept_fee_world, _root_.Coin.into_balance]

theorem faucet_grant_vk (p : Mutation (Pool t)) (cap : FaucetCap)
    (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t) (proof : List (BoundedNat (2^8)))
    (note fee_note eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (enc_note enc_fee : List (BoundedNat (2^8)))
    (clock : _root_.Clock.Clock) (world : World)
    (h : faucet_grant.aborts t p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock
      world = .NoAbort) :
    vkOf t (faucet_grant t p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock
      world).1.val = vkOf t p.val ∧
    capsOf (faucet_grant t p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock
      world).2 = capsOf world := by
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
  refine ⟨(insert_leaves_vk t _ _ _ _ ?_ (len_pair_even _ _ _)).1.trans ?_,
    (insert_leaves_vk t _ _ _ _ ?_ (len_pair_even _ _ _)).2.trans ?_⟩
  · simpa using hv
  · simp [vkOf]
  · simpa using hv
  · simp [verify_world, accept_fee_world]

/-- A `pin_vk` call that returns: the one step that writes a key. -/
inductive PinsVk : Pool t → World → Pool t → World → Prop
  | pin_vk (cap : PoolAdminCap) (p : Mutation (Pool t)) (vk : _root_.essey_v4_pool.Pool_vk.VerifyingKey)
      (world : World)
      (h : pin_vk.aborts t cap p vk world = .NoAbort) :
      PinsVk p.val world (pin_vk t cap p vk world).1.val (pin_vk t cap p vk world).2

theorem pins_step {a b : Pool t} {w w' : World} (h : PinsVk t a w b w') : Step t a w b w' := by
  cases h
  exact Step.pin_vk _ _ _ _ (by assumption)

/-- L1.15, L1.28: a step either is a `pin_vk` call or writes no key field and no `CapsPinKey` entry. -/
theorem step_keys {a b : Pool t} {w w' : World} (h : Step t a w b w') :
    (vkOf t b = vkOf t a ∧ capsOf w' = capsOf w) ∨ PinsVk t a w b w' := by
  cases h
  · exact .inl ⟨allow_room_vk t _ _ _, rfl⟩
  · exact .inl ⟨deny_room_vk t _ _ _, rfl⟩
  · exact .inl ⟨migrate_vk t _ _ (by assumption), rfl⟩
  · exact .inl (set_faucet_grant_vk t _ _ _ _ (by assumption))
  · exact .inl (set_edge_fee_cfg_vk t _ _ _ _ (by assumption))
  · exact .inl ⟨set_mode_vk t _ _ _ (by assumption), rfl⟩
  · exact .inl (fund_faucet_vk t _ _ _ _)
  · exact .inl (take_faucet_vk t _ _ _ _ (by assumption))
  · exact .inr (PinsVk.pin_vk _ _ _ _ (by assumption))
  · exact .inl (deposit_vk t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption))
  · exact .inl (faucet_grant_vk t _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption))
  · exact .inl (transfer_vk t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption))
  · exact .inl (transfer2_vk t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption))
  · exact .inl (withdraw_vk t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption))
  · exact .inl (room_lock_spend_vk t _ _ _ _ _ _ _ _ _ _ _ _ (by assumption))
  · exact .inl (room_spend_vk t _ _ _ _ _ _ _ _ _ (by assumption))
  · exact .inl (room_apply_vk t _ _ _ _ _ _ _ _ (by assumption))
  · exact .inl (room_insert_vk t _ _ _ _ _ _ _ _ (by assumption))
  · exact .inl (room_heartbeat_vk t _ _ _ _ _ _ _ (by assumption))
  · exact .inl (room_reserve_vk t _ _ _ _ _ _ (by assumption))
  · exact .inl ⟨room_release_vk t _ _ _ _ _ (by assumption), rfl⟩
  · exact .inl (room_pay_relayer_vk t _ _ _ _ _ _ _ _ (by assumption))
  · exact .inl (roll_tree_vk t _ _ (by assumption))

/-- The `CapsPinKey` entries filed under one object id: that pool's pinned kind-12 key. -/
def capsAt (uid : _root_.Object.UID) (w : World) : List (Nat × Bag.Entry _root_.TyCode) :=
  (capsOf w).filter (fun e => e.1 == _root_.Dynamic_field.uidKey uid)

/-- What a change made outside `pool.move` is assumed to leave alone: pool `b`'s own `CapsPinKey` entries. The rest
of the world may change in any way. The assumption rests on Move, not on a Lean proof: a dynamic field under the
pool's id is written through `&mut UID`, which only `pool.move` can take from a `Pool` (the fields are private and
check-step-complete.sh refuses a public function that returns `&mut` into a pool). -/
def Frame (b : Pool t) (w1 w2 : World) : Prop := capsAt b.id w2 = capsAt b.id w1

theorem capsAt_of_capsOf {w w' : World} (h : capsOf w' = capsOf w) (uid : _root_.Object.UID) :
    capsAt uid w' = capsAt uid w := by
  unfold capsAt
  rw [h]

/-- A sequence of steps on one pool in which every change to the world between two steps satisfies `Frame`. The
key theorems are stated over these; the spend theorems need no such condition and are stated over `Steps`. -/
inductive FramedSteps : Pool t → World → Pool t → World → Prop
  | refl (a : Pool t) (w : World) : FramedSteps a w a w
  | tail {a b c : Pool t} {w w1 w2 : World} : FramedSteps a w b w1 → Step t b w1 c w2 → FramedSteps a w c w2
  | outside {a b : Pool t} {w w1 w2 : World} : FramedSteps a w b w1 → Frame t b w1 w2 → FramedSteps a w b w2

theorem framed_steps {a b : Pool t} {w w' : World} (h : FramedSteps t a w b w') : Steps t a w b w' := by
  induction h with
  | refl => exact Steps.refl _ _
  | tail _ hstep ih => exact Steps.tail ih hstep
  | outside _ _ ih => exact Steps.outside _ ih

/-- Over any sequence of steps whose outside changes satisfy `Frame`: the pool's key fields and its own
`CapsPinKey` entries are as they were, or the sequence contains a `pin_vk` call that returned. -/
theorem keys_change_needs_pin {a b : Pool t} {w w' : World} (h : FramedSteps t a w b w') :
    (vkOf t b = vkOf t a ∧ capsAt a.id w' = capsAt a.id w) ∨
    ∃ c wc d wd, FramedSteps t a w c wc ∧ PinsVk t c wc d wd ∧ FramedSteps t d wd b w' := by
  induction h with
  | refl => exact .inl ⟨rfl, rfl⟩
  | tail hs hstep ih =>
    rcases ih with ⟨hv, hc⟩ | ⟨c, wc, d, wd, h1, hp, h2⟩
    · rcases step_keys t hstep with ⟨hv2, hc2⟩ | hp
      · exact .inl ⟨hv2.trans hv, (capsAt_of_capsOf hc2 _).trans hc⟩
      · exact .inr ⟨_, _, _, _, hs, hp, FramedSteps.refl _ _⟩
    · exact .inr ⟨c, wc, d, wd, h1, hp, FramedSteps.tail h2 hstep⟩
  | outside hs hf ih =>
    rcases ih with ⟨hv, hc⟩ | ⟨c, wc, d, wd, h1, hp, h2⟩
    · have hid := congrArg Prod.fst hv
      dsimp only [vkOf] at hid
      unfold Frame at hf
      rw [hid] at hf
      exact .inl ⟨hv, hf.trans hc⟩
    · exact .inr ⟨c, wc, d, wd, h1, hp, FramedSteps.outside h2 hf⟩

/-- Steps on one pool, none of them a `pin_vk` call, with any outside change to the world in between that satisfies
`Frame`. -/
inductive Unpinned : Pool t → World → Pool t → World → Prop
  | refl (a : Pool t) (w : World) : Unpinned a w a w
  | step {a b c : Pool t} {w w1 w2 : World} : Unpinned a w b w1 → Step t b w1 c w2 → ¬ PinsVk t b w1 c w2 →
      Unpinned a w c w2
  | other {a b : Pool t} {w w1 w2 : World} : Unpinned a w b w1 → Frame t b w1 w2 → Unpinned a w b w2

/-- L1.15, L1.28 over call sequences: with no `pin_vk` call, the pool's key fields and its `CapsPinKey` entries
stay as they were. -/
theorem unpinned_keys {a b : Pool t} {w w' : World} (h : Unpinned t a w b w') :
    vkOf t b = vkOf t a ∧ capsAt a.id w' = capsAt a.id w := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | step hs hstep hnp ih =>
    rcases step_keys t hstep with ⟨hv, hc⟩ | hp
    · exact ⟨hv.trans ih.1, (capsAt_of_capsOf hc _).trans ih.2⟩
    · exact absurd hp hnp
  | other hs hc ih =>
    have hid := congrArg Prod.fst ih.1
    dsimp only [vkOf] at hid
    unfold Frame at hc
    rw [hid] at hc
    exact ⟨ih.1, hc.trans ih.2⟩

/-- Whether a pool has a `CapsPinKey` field is read off its own `CapsPinKey` entries. -/
theorem any_caps (uid : _root_.Object.UID) (w : World) :
    w.df_entries.any (fun e => e.1 == _root_.Dynamic_field.uidKey uid &&
      Bag.Entry.keyMatches e.2 ({ dummy_field := false } : CapsPinKey)) =
    (capsAt uid w).any (fun e => e.1 == _root_.Dynamic_field.uidKey uid &&
      Bag.Entry.keyMatches e.2 ({ dummy_field := false } : CapsPinKey)) := by
  unfold capsAt capsOf
  refine (any_filter_of_imp _ isCaps ?_ _).trans (any_filter_of_imp _ _ ?_ _)
  · intro e he
    simp only [Bool.and_eq_true] at he
    exact he.2
  · intro e he
    simp only [Bool.and_eq_true] at he
    exact he.1

/-- A first-match lookup under a pool's `CapsPinKey` is read off its own `CapsPinKey` entries. -/
theorem find_caps {β : Type} (g : Nat × Bag.Entry _root_.TyCode → Option β) (uid : _root_.Object.UID) (w : World) :
    w.df_entries.findSome? (fun e => if (e.1 == _root_.Dynamic_field.uidKey uid &&
      Bag.Entry.keyMatches e.2 ({ dummy_field := false } : CapsPinKey)) = true then g e else none) =
    (capsAt uid w).findSome? (fun e => if (e.1 == _root_.Dynamic_field.uidKey uid &&
      Bag.Entry.keyMatches e.2 ({ dummy_field := false } : CapsPinKey)) = true then g e else none) := by
  unfold capsAt capsOf
  refine (findSome_filter_of_imp _ isCaps ?_ _).trans (findSome_filter_of_imp _ _ ?_ _)
  · intro e he
    unfold isCaps at he
    simp [he]
  · intro e he
    simp [he]

/-- What `verify` reads for kind 12 depends only on the pool's id and its own `CapsPinKey` entries. -/
theorem caps_read (a b : Pool t) (w w' : World) (hid : b.id = a.id) (hc : capsAt a.id w' = capsAt a.id w) :
    (caps_pinned t b w').1 = (caps_pinned t a w).1 ∧ (caps_vk t b w').1 = (caps_vk t a w).1 ∧
    caps_vk.aborts t b w' = caps_vk.aborts t a w := by
  unfold caps_pinned caps_vk caps_vk.aborts _root_.Dynamic_field.borrow.aborts _root_.Dynamic_field.has_with_type
    _root_.Dynamic_field.value_code _root_.Dynamic_field.has _root_.Dynamic_field.borrow
  simp only [hid, any_caps, find_caps, hc]
  exact ⟨trivial, trivial, trivial⟩

/-- The key `prepared` hands to `verify`, by kind: the `pvk_js` field, the `pvk_dep` field, or the `CapsPinKey`
field's key. -/
theorem prepared_fst (p : Pool t) (kind : BoundedNat (2^8)) (w : World) :
    (prepared t p kind w).1 =
      if BoundedNat.eq kind _root_.essey_v4_pool.Pool_vk.kind_js4 then
        (if _root_.MoveOption.is_some _root_.Groth16.PreparedVerifyingKey p.pvk_js then
          _root_.MoveOption.borrow _root_.Groth16.PreparedVerifyingKey p.pvk_js else default)
      else if BoundedNat.eq kind _root_.essey_v4_pool.Pool_vk.kind_dep then
        (if _root_.MoveOption.is_some _root_.Groth16.PreparedVerifyingKey p.pvk_dep then
          _root_.MoveOption.borrow _root_.Groth16.PreparedVerifyingKey p.pvk_dep else default)
      else (caps_vk t p w).1.pvk := by
  have hpw := caps_pinned_world t p w
  rcases hP : caps_pinned t p w with ⟨x, w1⟩
  rw [hP] at hpw
  simp only at hpw
  subst hpw
  unfold prepared
  rw [hP]
  cases h1 : BoundedNat.eq kind _root_.essey_v4_pool.Pool_vk.kind_js4 <;>
    cases h2 : BoundedNat.eq kind _root_.essey_v4_pool.Pool_vk.kind_dep <;>
    cases h3 : BoundedNat.eq kind _root_.essey_v4_pool.Pool_vk.kind_js4c <;>
    cases x <;> simp <;> split <;> rfl

/-- The key `verify` checks a proof of `kind` against, and whether that lookup aborts, depend only on the pool's key
fields and its own `CapsPinKey` entries. -/
theorem prepared_same (a b : Pool t) (w w' : World) (hv : vkOf t b = vkOf t a)
    (hc : capsAt a.id w' = capsAt a.id w) (kind : BoundedNat (2^8)) :
    (prepared t b kind w').1 = (prepared t a kind w).1 ∧ prepared.aborts t b kind w' = prepared.aborts t a kind w := by
  simp only [vkOf, Prod.mk.injEq] at hv
  obtain ⟨hid, hjs, hdep, _, _, _, _, _⟩ := hv
  obtain ⟨hp, hk, hka⟩ := caps_read t a b w w' hid hc
  have hpw : caps_pinned t b w' = ((caps_pinned t a w).1, w') := Prod.ext hp (caps_pinned_world t b w')
  have hpa : caps_pinned t a w = ((caps_pinned t a w).1, w) := Prod.ext rfl (caps_pinned_world t a w)
  constructor
  · rw [prepared_fst, prepared_fst, hjs, hdep, hk]
  · unfold prepared.aborts caps_pinned.aborts
    rw [hjs, hdep, hpw]
    conv => rhs; rw [hpa]
    simp only [hka, prepared.aborts.cont_2, prepared.aborts.cont_0]

/-- L1.28: `verify` accepts or refuses the same proofs while the pool's key fields and its own `CapsPinKey`
entries stay as they were. -/
theorem verify_same (a b : Pool t) (w w' : World) (hv : vkOf t b = vkOf t a)
    (hc : capsAt a.id w' = capsAt a.id w) (kind : BoundedNat (2^8)) (pubs proof : List (BoundedNat (2^8))) :
    verify.aborts t b kind pubs proof w' = verify.aborts t a kind pubs proof w := by
  obtain ⟨hp, hpa⟩ := prepared_same t a b w w' hv hc kind
  simp only [vkOf, Prod.mk.injEq] at hv
  obtain ⟨_, _, _, _, _, _, _, hstub⟩ := hv
  have hpw : prepared t b kind w' = ((prepared t a kind w).1, w') := Prod.ext hp (prepared_world t b kind w')
  unfold verify.aborts
  rw [hstub, hpa, hpw]

/-- With no `pin_vk` call, a pool accepts or refuses the same proofs of every kind after the sequence as before. -/
theorem unpinned_verify {a b : Pool t} {w w' : World} (h : Unpinned t a w b w') (kind : BoundedNat (2^8))
    (pubs proof : List (BoundedNat (2^8))) :
    verify.aborts t b kind pubs proof w' = verify.aborts t a kind pubs proof w :=
  verify_same t a b w w' (unpinned_keys t h).1 (unpinned_keys t h).2 kind pubs proof

/-! Admin frames (L1.25, G1): the `Pool` value and the world each `&PoolAdminCap` function leaves. -/

/-- `allow_room` writes `allowed_rooms` and nothing else. -/
theorem allow_room_frame (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (cap : PoolAdminCap)
    (p : Mutation (Pool t)) :
    (allow_room t w cap p).val = { p.val with allowed_rooms := (allow_room t w cap p).val.allowed_rooms } := by
  unfold allow_room
  simp only []
  split <;> first | rfl | simp

/-- `deny_room` writes `allowed_rooms` and nothing else. -/
theorem deny_room_frame (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (cap : PoolAdminCap)
    (p : Mutation (Pool t)) :
    (deny_room t w cap p).val = { p.val with allowed_rooms := (deny_room t w cap p).val.allowed_rooms } := by
  unfold deny_room
  simp only []
  split <;> first | rfl | simp

/-- `migrate` runs only below version 2 and sets `version` to 2, nothing else. -/
theorem migrate_frame (cap : PoolAdminCap) (p : Mutation (Pool t)) (h : migrate.aborts t cap p = .NoAbort) :
    BoundedNat.lt p.val.version (2 : BoundedNat (2^16)) = true ∧
    (migrate t cap p).val = { p.val with version := (2 : BoundedNat (2^16)) } := by
  unfold migrate.aborts at h
  obtain ⟨hc, _⟩ := ar_if h
  refine ⟨hc, ?_⟩
  unfold migrate
  simp [hc]

/-- `set_mode` writes `mode` and nothing else. -/
theorem set_mode_frame (cap : PoolAdminCap) (p : Mutation (Pool t)) (mode : BoundedNat (2^8))
    (h : set_mode.aborts t cap p mode = .NoAbort) : (set_mode t cap p mode).val = { p.val with mode := mode } := by
  unfold set_mode.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hc, _⟩ := ar_if h
  unfold set_mode
  simp [hc]

/-- Mode transitions: `set_mode` returns exactly when the pool is at version 2 or below and the new mode is 0, 1
or 2. The mode the pool is in is not read, so each of the nine transitions is allowed, a closed pool reopening
included. -/
theorem set_mode_returns_iff (cap : PoolAdminCap) (p : Mutation (Pool t)) (mode : BoundedNat (2^8)) :
    set_mode.aborts t cap p mode = .NoAbort ↔
      (BoundedNat.le p.val.version (2 : BoundedNat (2^16)) = true ∧
        BoundedNat.le mode (2 : BoundedNat (2^8)) = true) := by
  unfold set_mode.aborts check_version.aborts
  cases BoundedNat.le p.val.version (2 : BoundedNat (2^16)) <;>
    cases BoundedNat.le mode (2 : BoundedNat (2^8)) <;> simp

/-- `fund_faucet` writes `faucet` and nothing else, and leaves the world as it was. -/
theorem fund_faucet_frame (cap : PoolAdminCap) (p : Mutation (Pool t)) (c : _root_.Coin.Coin t) (world : World) :
    (fund_faucet t cap p c world).1.val = { p.val with faucet := (fund_faucet t cap p c world).1.val.faucet } ∧
    (fund_faucet t cap p c world).2 = world := by
  unfold fund_faucet
  simp [_root_.Coin.into_balance]

/-- A `fund_faucet` that returns raises the faucet reserve by the coin's value. -/
theorem fund_faucet_value (cap : PoolAdminCap) (p : Mutation (Pool t)) (c : _root_.Coin.Coin t) (world : World)
    (h : fund_faucet.aborts t cap p c world = .NoAbort) :
    _root_.Integer.from_u64 (faucet_value_for_spec t (fund_faucet t cap p c world).1.val) =
      _root_.Integer.add (_root_.Integer.from_u64 (faucet_value_for_spec t p.val))
        (_root_.Integer.from_u64 (_root_.Coin.value t c)) := by
  unfold fund_faucet.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  unfold _root_.Coin.into_balance.aborts _root_.Balance.join.aborts at h
  simp only [] at h
  have hadd := (bn_add_aborts_eq_false_iff _ _).mp (ar_unless h).1
  have hsum : p.val.faucet.value.val + c.balance.value.val < 2^64 := by
    simpa [_root_.Coin.into_balance] using hadd
  unfold fund_faucet faucet_value_for_spec
  simp [_root_.Integer.from_u64, _root_.Integer.add, _root_.Balance.value, _root_.Balance.join,
    _root_.Coin.into_balance, _root_.Coin.value]
  rw [bn_add_val_of_lt _ _ hsum]
  exact Int.natCast_add _ _

/-- `take_faucet` writes `faucet` and nothing else, and writes no dynamic field. -/
theorem take_faucet_frame (cap : PoolAdminCap) (p : Mutation (Pool t)) (ctx : Mutation _root_.Tx_context.TxContext)
    (world : World) (h : take_faucet.aborts t cap p ctx world = .NoAbort) :
    (take_faucet t cap p ctx world).2.1.val =
      { p.val with faucet := (take_faucet t cap p ctx world).2.1.val.faucet } ∧
    (take_faucet t cap p ctx world).2.2.2.df_entries = world.df_entries := by
  unfold take_faucet.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hc, _⟩ := ar_if h
  unfold take_faucet
  simp [hc, _root_.Coin.from_balance]

/-- `set_faucet_grant` leaves the `Pool` value as it was and writes one dynamic field: `GrantKey` under the pool's
id. -/
theorem set_faucet_grant_frame (cap : PoolAdminCap) (p : Mutation (Pool t)) (value : BoundedNat (2^64))
    (world : World) (h : set_faucet_grant.aborts t cap p value world = .NoAbort) :
    (set_faucet_grant t cap p value world).1.val = p.val ∧
    (set_faucet_grant t cap p value world).2 = _root_.Dynamic_field.set GrantKey (BoundedNat (2^64)) p.val.id
      ({ dummy_field := false } : GrantKey) value world := by
  unfold set_faucet_grant.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hc, _⟩ := ar_if h
  unfold set_faucet_grant
  simp only [hc, ↓reduceIte]
  repeat' split
  all_goals simp_all [-Nat.reducePow, _root_.Dynamic_field.has, _root_.Dynamic_field.borrow]

/-- `set_edge_fee_cfg` leaves the `Pool` value as it was and writes one dynamic field: `EdgeFeeKey` under the
pool's id. -/
theorem set_edge_fee_cfg_frame (cap : PoolAdminCap) (p : Mutation (Pool t))
    (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t) (world : World)
    (h : set_edge_fee_cfg.aborts t cap p cfg world = .NoAbort) :
    (set_edge_fee_cfg t cap p cfg world).1.val = p.val ∧
    (set_edge_fee_cfg t cap p cfg world).2 = _root_.Dynamic_field.set EdgeFeeKey _root_.Object.ID p.val.id
      ({ dummy_field := false } : EdgeFeeKey) (_root_.Object.id (_root_.essey_v3_config.Fee_config.FeeConfig t) cfg)
      world := by
  unfold set_edge_fee_cfg.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hc, _⟩ := ar_if h
  unfold set_edge_fee_cfg
  simp only [hc, ↓reduceIte]
  repeat' split
  all_goals simp_all [_root_.Dynamic_field.has, _root_.Dynamic_field.borrow]

/-! `pin_vk` (L1.15, L1.28): what it refuses and what it writes. -/

/-- `known_kind` is "kind 10, 11 or 12". -/
theorem known_kind_eq (k : BoundedNat (2^8)) :
    known_kind k = (BoundedNat.eq k _root_.essey_v4_pool.Pool_vk.kind_js4 ||
      BoundedNat.eq k _root_.essey_v4_pool.Pool_vk.kind_dep ||
      BoundedNat.eq k _root_.essey_v4_pool.Pool_vk.kind_js4c) := by
  unfold known_kind
  cases BoundedNat.eq k _root_.essey_v4_pool.Pool_vk.kind_js4 <;>
    cases BoundedNat.eq k _root_.essey_v4_pool.Pool_vk.kind_dep <;> simp

/-- A `pin_vk` that returns ran on a pool at version 2 or below with a key of kind 10, 11 or 12. -/
theorem pin_vk_guards (cap : PoolAdminCap) (p : Mutation (Pool t)) (vk : _root_.essey_v4_pool.Pool_vk.VerifyingKey)
    (world : World) (h : pin_vk.aborts t cap p vk world = .NoAbort) :
    BoundedNat.le p.val.version (2 : BoundedNat (2^16)) = true ∧
    known_kind (_root_.essey_v4_pool.Pool_vk.kind vk) = true := by
  unfold pin_vk.aborts at h
  obtain ⟨hv, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hk, _⟩ := ar_if h
  unfold check_version.aborts at hv
  exact ⟨(ar_if hv).1, hk⟩

/-- Kind 10: `pin_vk` writes `pvk_js`, `vk_js_version` and `vk_js_hash` from the key object, nothing else, and
leaves the world as it was. -/
theorem pin_vk_js (cap : PoolAdminCap) (p : Mutation (Pool t)) (vk : _root_.essey_v4_pool.Pool_vk.VerifyingKey)
    (world : World) (h : pin_vk.aborts t cap p vk world = .NoAbort)
    (hk : BoundedNat.eq (_root_.essey_v4_pool.Pool_vk.kind vk) _root_.essey_v4_pool.Pool_vk.kind_js4 = true) :
    (pin_vk t cap p vk world).1.val = { p.val with
      pvk_js := _root_.MoveOption.some _root_.Groth16.PreparedVerifyingKey (_root_.essey_v4_pool.Pool_vk.pvk vk),
      vk_js_version := _root_.essey_v4_pool.Pool_vk.version vk,
      vk_js_hash := _root_.essey_v4_pool.Pool_vk.vk_hash vk } ∧
    (pin_vk t cap p vk world).2 = world := by
  obtain ⟨_, hkk⟩ := pin_vk_guards t cap p vk world h
  unfold pin_vk
  simp [hkk, hk]

/-- Kind 11: `pin_vk` writes `pvk_dep`, `vk_dep_version` and `vk_dep_hash` from the key object, nothing else, and
leaves the world as it was. -/
theorem pin_vk_dep (cap : PoolAdminCap) (p : Mutation (Pool t)) (vk : _root_.essey_v4_pool.Pool_vk.VerifyingKey)
    (world : World) (h : pin_vk.aborts t cap p vk world = .NoAbort)
    (hk1 : BoundedNat.eq (_root_.essey_v4_pool.Pool_vk.kind vk) _root_.essey_v4_pool.Pool_vk.kind_js4 = false)
    (hk : BoundedNat.eq (_root_.essey_v4_pool.Pool_vk.kind vk) _root_.essey_v4_pool.Pool_vk.kind_dep = true) :
    (pin_vk t cap p vk world).1.val = { p.val with
      pvk_dep := _root_.MoveOption.some _root_.Groth16.PreparedVerifyingKey (_root_.essey_v4_pool.Pool_vk.pvk vk),
      vk_dep_version := _root_.essey_v4_pool.Pool_vk.version vk,
      vk_dep_hash := _root_.essey_v4_pool.Pool_vk.vk_hash vk } ∧
    (pin_vk t cap p vk world).2 = world := by
  obtain ⟨_, hkk⟩ := pin_vk_guards t cap p vk world h
  unfold pin_vk
  simp [hkk, hk1, hk]

/-- Kind 12: `pin_vk` leaves the `Pool` value as it was, and afterwards the pool's `CapsPinKey` field exists and
holds the key object's prepared key, version and hash, whether or not a key was pinned before. -/
theorem pin_vk_caps (cap : PoolAdminCap) (p : Mutation (Pool t)) (vk : _root_.essey_v4_pool.Pool_vk.VerifyingKey)
    (world : World) (h : pin_vk.aborts t cap p vk world = .NoAbort)
    (hk1 : BoundedNat.eq (_root_.essey_v4_pool.Pool_vk.kind vk) _root_.essey_v4_pool.Pool_vk.kind_js4 = false)
    (hk2 : BoundedNat.eq (_root_.essey_v4_pool.Pool_vk.kind vk) _root_.essey_v4_pool.Pool_vk.kind_dep = false) :
    (pin_vk t cap p vk world).1.val = p.val ∧
    (caps_pinned t p.val (pin_vk t cap p vk world).2).1 = true ∧
    (caps_vk t p.val (pin_vk t cap p vk world).2).1 =
      { pvk := _root_.essey_v4_pool.Pool_vk.pvk vk, version := _root_.essey_v4_pool.Pool_vk.version vk,
        hash := _root_.essey_v4_pool.Pool_vk.vk_hash vk } := by
  obtain ⟨_, hkk⟩ := pin_vk_guards t cap p vk world h
  have hpw := caps_pinned_world t p.val world
  unfold pin_vk
  simp only [hkk, hk1, hk2, ↓reduceIte, Bool.false_eq_true]
  unfold pin_caps_vk
  rcases hP : caps_pinned t p.val world with ⟨x, w1⟩
  rw [hP] at hpw
  simp only at hpw
  subst hpw
  unfold caps_pinned caps_vk
  cases x <;> simp

/-- Kind 12: `pin_vk` changes the world by one write and nothing else, the pool's `CapsPinKey` field set to the
key object's prepared key, version and hash. No other dynamic field, under any key, is written. -/
theorem pin_vk_caps_world (cap : PoolAdminCap) (p : Mutation (Pool t))
    (vk : _root_.essey_v4_pool.Pool_vk.VerifyingKey) (world : World)
    (h : pin_vk.aborts t cap p vk world = .NoAbort)
    (hk1 : BoundedNat.eq (_root_.essey_v4_pool.Pool_vk.kind vk) _root_.essey_v4_pool.Pool_vk.kind_js4 = false)
    (hk2 : BoundedNat.eq (_root_.essey_v4_pool.Pool_vk.kind vk) _root_.essey_v4_pool.Pool_vk.kind_dep = false) :
    (pin_vk t cap p vk world).2 = _root_.Dynamic_field.set CapsPinKey CapsVk p.val.id
      ({ dummy_field := false } : CapsPinKey)
      { pvk := _root_.essey_v4_pool.Pool_vk.pvk vk, version := _root_.essey_v4_pool.Pool_vk.version vk,
        hash := _root_.essey_v4_pool.Pool_vk.vk_hash vk } world := by
  obtain ⟨_, hkk⟩ := pin_vk_guards t cap p vk world h
  have hpw := caps_pinned_world t p.val world
  unfold pin_vk
  simp only [hkk, hk1, hk2, ↓reduceIte, Bool.false_eq_true]
  unfold pin_caps_vk
  rcases hP : caps_pinned t p.val world with ⟨x, w1⟩
  rw [hP] at hpw
  simp only at hpw
  subst hpw
  cases x <;> simp [_root_.Dynamic_field.borrow]

/-- Re-pinning is not refused for kinds 10 and 11: `pin_vk` returns on any pool at version 2 or below, whatever
key was pinned before. -/
theorem pin_vk_returns (cap : PoolAdminCap) (p : Mutation (Pool t)) (vk : _root_.essey_v4_pool.Pool_vk.VerifyingKey)
    (world : World) (hv : BoundedNat.le p.val.version (2 : BoundedNat (2^16)) = true)
    (hk : BoundedNat.eq (_root_.essey_v4_pool.Pool_vk.kind vk) _root_.essey_v4_pool.Pool_vk.kind_js4 = true ∨
      BoundedNat.eq (_root_.essey_v4_pool.Pool_vk.kind vk) _root_.essey_v4_pool.Pool_vk.kind_dep = true) :
    pin_vk.aborts t cap p vk world = .NoAbort := by
  unfold pin_vk.aborts check_version.aborts known_kind.aborts known_kind pin_vk.aborts.cont_0
  rcases hk with hk | hk
  · simp [hv, hk, known_kind.aborts.cont_0, pin_vk.aborts.cont_0.cont_0]
  · cases h1 : BoundedNat.eq (_root_.essey_v4_pool.Pool_vk.kind vk) _root_.essey_v4_pool.Pool_vk.kind_js4 <;>
      simp [hv, hk, h1, known_kind.aborts.cont_0, pin_vk.aborts.cont_0.cont_0, pin_vk.aborts.cont_0.cont_1]

/-! The public getters `vk_version` and `vk_hash`, which the admin specs in `admin.move` read the pinned keys
through. -/

theorem vk_version_world (p : Pool t) (kind : BoundedNat (2^8)) (w : World) : (vk_version t p kind w).2 = w := by
  unfold vk_version caps_pinned caps_vk
  simp [_root_.Dynamic_field.has, _root_.Dynamic_field.borrow]
  repeat' split
  all_goals rfl

theorem vk_hash_world (p : Pool t) (kind : BoundedNat (2^8)) (w : World) : (vk_hash t p kind w).2 = w := by
  unfold vk_hash caps_pinned caps_vk
  simp [_root_.Dynamic_field.has, _root_.Dynamic_field.borrow]
  repeat' split
  all_goals rfl

/-- The version `pool::vk_version` returns. -/
def verOf (p : Pool t) (kind : BoundedNat (2^8)) (w : World) : BoundedNat (2^64) := (vk_version t p kind w).1

/-- The hash `pool::vk_hash` returns. -/
def hashOf (p : Pool t) (kind : BoundedNat (2^8)) (w : World) : List (BoundedNat (2^8)) := (vk_hash t p kind w).1

theorem vk_version_eq (p : Pool t) (kind : BoundedNat (2^8)) (w : World) :
    vk_version t p kind w = (verOf t p kind w, w) := Prod.ext rfl (vk_version_world t p kind w)

theorem vk_hash_eq (p : Pool t) (kind : BoundedNat (2^8)) (w : World) :
    vk_hash t p kind w = (hashOf t p kind w, w) := Prod.ext rfl (vk_hash_world t p kind w)

theorem verOf_eq (p : Pool t) (kind : BoundedNat (2^8)) (w : World) :
    verOf t p kind w =
      if BoundedNat.eq kind _root_.essey_v4_pool.Pool_vk.kind_js4 then p.vk_js_version
      else if BoundedNat.eq kind _root_.essey_v4_pool.Pool_vk.kind_dep then p.vk_dep_version
      else if BoundedNat.neq kind _root_.essey_v4_pool.Pool_vk.kind_js4c then default
      else if (caps_pinned t p w).1 then (caps_vk t p w).1.version else 0 := by
  have hpw := caps_pinned_world t p w
  rcases hP : caps_pinned t p w with ⟨x, w1⟩
  rw [hP] at hpw
  simp only at hpw
  subst hpw
  unfold verOf vk_version
  rw [hP]
  cases h1 : BoundedNat.eq kind _root_.essey_v4_pool.Pool_vk.kind_js4 <;>
    cases h2 : BoundedNat.eq kind _root_.essey_v4_pool.Pool_vk.kind_dep <;>
    cases h3 : BoundedNat.neq kind _root_.essey_v4_pool.Pool_vk.kind_js4c <;>
    cases x <;> simp

theorem hashOf_eq (p : Pool t) (kind : BoundedNat (2^8)) (w : World) :
    hashOf t p kind w =
      if BoundedNat.eq kind _root_.essey_v4_pool.Pool_vk.kind_js4 then p.vk_js_hash
      else if BoundedNat.eq kind _root_.essey_v4_pool.Pool_vk.kind_dep then p.vk_dep_hash
      else if BoundedNat.neq kind _root_.essey_v4_pool.Pool_vk.kind_js4c then default
      else if (caps_pinned t p w).1 then (caps_vk t p w).1.hash else [] := by
  have hpw := caps_pinned_world t p w
  rcases hP : caps_pinned t p w with ⟨x, w1⟩
  rw [hP] at hpw
  simp only at hpw
  subst hpw
  unfold hashOf vk_hash
  rw [hP]
  cases h1 : BoundedNat.eq kind _root_.essey_v4_pool.Pool_vk.kind_js4 <;>
    cases h2 : BoundedNat.eq kind _root_.essey_v4_pool.Pool_vk.kind_dep <;>
    cases h3 : BoundedNat.neq kind _root_.essey_v4_pool.Pool_vk.kind_js4c <;>
    cases x <;> simp

/-- The getters return the same version and hash while the pool's key fields and its own `CapsPinKey` entries
stay as they were. -/
theorem getters_same (a b : Pool t) (w w' : World) (hv : vkOf t b = vkOf t a)
    (hc : capsAt a.id w' = capsAt a.id w) (kind : BoundedNat (2^8)) :
    verOf t b kind w' = verOf t a kind w ∧ hashOf t b kind w' = hashOf t a kind w := by
  simp only [vkOf, Prod.mk.injEq] at hv
  obtain ⟨hid, _, _, hjv, hdv, hjh, hdh, _⟩ := hv
  obtain ⟨hp, hk, _⟩ := caps_read t a b w w' hid hc
  rw [verOf_eq, verOf_eq, hashOf_eq, hashOf_eq, hjv, hdv, hjh, hdh, hp, hk]
  exact ⟨rfl, rfl⟩

set_option linter.unusedSimpArgs false in
/-- What the getters return after a `pin_vk` that returns: the pinned kind reads the key object's version and
hash, each other kind reads what it read before, and `balance`, `faucet` and `mode` are as they were. -/
theorem pin_vk_getters (cap : PoolAdminCap) (p : Mutation (Pool t)) (vk : _root_.essey_v4_pool.Pool_vk.VerifyingKey)
    (world : World) (h : pin_vk.aborts t cap p vk world = .NoAbort) :
    known_kind (_root_.essey_v4_pool.Pool_vk.kind vk) = true ∧
    verOf t (pin_vk t cap p vk world).1.val (_root_.essey_v4_pool.Pool_vk.kind vk) (pin_vk t cap p vk world).2 =
      _root_.essey_v4_pool.Pool_vk.version vk ∧
    hashOf t (pin_vk t cap p vk world).1.val (_root_.essey_v4_pool.Pool_vk.kind vk) (pin_vk t cap p vk world).2 =
      _root_.essey_v4_pool.Pool_vk.vk_hash vk ∧
    (∀ j : BoundedNat (2^8), known_kind j = true → BoundedNat.eq (_root_.essey_v4_pool.Pool_vk.kind vk) j = false →
      verOf t (pin_vk t cap p vk world).1.val j (pin_vk t cap p vk world).2 = verOf t p.val j world ∧
      hashOf t (pin_vk t cap p vk world).1.val j (pin_vk t cap p vk world).2 = hashOf t p.val j world) ∧
    (pin_vk t cap p vk world).1.val.balance = p.val.balance ∧
    (pin_vk t cap p vk world).1.val.faucet = p.val.faucet ∧
    (pin_vk t cap p vk world).1.val.mode = p.val.mode := by
  obtain ⟨_, hkk⟩ := pin_vk_guards t cap p vk world h
  have hk3 := hkk
  have v10 : (10 : BoundedNat (2^8)).val = 10 := rfl
  have v11 : (11 : BoundedNat (2^8)).val = 11 := rfl
  have v12 : (12 : BoundedNat (2^8)).val = 12 := rfl
  rw [known_kind_eq] at hk3
  cases h1 : BoundedNat.eq (_root_.essey_v4_pool.Pool_vk.kind vk) _root_.essey_v4_pool.Pool_vk.kind_js4
  · cases h2 : BoundedNat.eq (_root_.essey_v4_pool.Pool_vk.kind vk) _root_.essey_v4_pool.Pool_vk.kind_dep
    · obtain ⟨hE, hpin, hcv⟩ := pin_vk_caps t cap p vk world h h1 h2
      have h3 : BoundedNat.eq (_root_.essey_v4_pool.Pool_vk.kind vk) _root_.essey_v4_pool.Pool_vk.kind_js4c = true := by
        simpa [h1, h2] using hk3
      rw [hE]
      refine ⟨hkk, ?_, ?_, ?_, rfl, rfl, rfl⟩
      · simp [verOf_eq, h1, h2, h3, hpin, hcv, BoundedNat.neq]
      · simp [hashOf_eq, h1, h2, h3, hpin, hcv, BoundedNat.neq]
      · intro j hj hne
        rw [known_kind_eq] at hj
        simp only [Bool.or_eq_true] at hj
        rcases hj with (hj | hj) | hj <;> have hj' := (bn_eq_iff_eq _ _).mp hj <;> subst hj' <;>
          first
          | (exfalso; simp_all; done)
          | simp [verOf_eq, hashOf_eq, caps_pinned, caps_vk, _root_.essey_v4_pool.Pool_vk.kind_js4,
              _root_.essey_v4_pool.Pool_vk.kind_dep, _root_.essey_v4_pool.Pool_vk.kind_js4c, BoundedNat.eq,
              BoundedNat.neq, v10, v11, v12]
    · obtain ⟨hE, hW⟩ := pin_vk_dep t cap p vk world h h1 h2
      rw [hE, hW]
      refine ⟨hkk, ?_, ?_, ?_, rfl, rfl, rfl⟩
      · simp [verOf_eq, h1, h2]
      · simp [hashOf_eq, h1, h2]
      · intro j hj hne
        rw [known_kind_eq] at hj
        simp only [Bool.or_eq_true] at hj
        rcases hj with (hj | hj) | hj <;> have hj' := (bn_eq_iff_eq _ _).mp hj <;> subst hj' <;>
          first
          | (exfalso; simp_all; done)
          | simp [verOf_eq, hashOf_eq, caps_pinned, caps_vk, _root_.essey_v4_pool.Pool_vk.kind_js4,
              _root_.essey_v4_pool.Pool_vk.kind_dep, _root_.essey_v4_pool.Pool_vk.kind_js4c, BoundedNat.eq,
              BoundedNat.neq, v10, v11, v12]
  · obtain ⟨hE, hW⟩ := pin_vk_js t cap p vk world h h1
    rw [hE, hW]
    refine ⟨hkk, ?_, ?_, ?_, rfl, rfl, rfl⟩
    · simp [verOf_eq, h1]
    · simp [hashOf_eq, h1]
    · intro j hj hne
      rw [known_kind_eq] at hj
      simp only [Bool.or_eq_true] at hj
      rcases hj with (hj | hj) | hj <;> have hj' := (bn_eq_iff_eq _ _).mp hj <;> subst hj' <;>
        first
        | (exfalso; simp_all; done)
        | simp [verOf_eq, hashOf_eq, caps_pinned, caps_vk, _root_.essey_v4_pool.Pool_vk.kind_js4,
            _root_.essey_v4_pool.Pool_vk.kind_dep, _root_.essey_v4_pool.Pool_vk.kind_js4c, BoundedNat.eq,
            BoundedNat.neq, v10, v11, v12]

end Proofs.PoolAdmin
