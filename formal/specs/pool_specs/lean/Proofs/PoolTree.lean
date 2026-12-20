import essey_v4_pool.Pool
import Proofs.PoolFrame

/-! What `insert_leaves` does to the pool's active note tree (`pool.move:1014-1026`): the tree number stays, the
active tree's `next_index` grows by the leaves inserted, and the tree is `insert_pair` folded over the pairs in
order. The deposit and transfer proofs use it for their "leaves inserted" clauses. -/
namespace Proofs.PoolTree

open essey_v4_pool.Pool Proofs.PoolFrame
open essey_v4_pool.Merkle_tree (Tree insert_pair)
open Prover.Mutation (Edge)

/-- The derived `==` on borrow paths is reflexive: the writeback guards compare a path with itself. -/
theorem anykey_beq_refl (k : AnyKey) : instBEqAnyKey.beq k k = true := by
  cases k <;> simp [instBEqAnyKey.beq]

theorem edge_beq_refl (e : Edge AnyKey) : (e == e) = true := by
  cases e <;> simp [BEq.beq, Prover.Mutation.instBEqEdge.beq, anykey_beq_refl]

theorem path_beq_refl (l : List (Edge AnyKey)) : (l == l) = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show List.beq (a :: l) (a :: l) = true
    simp only [List.beq, Bool.and_eq_true]
    exact ⟨edge_beq_refl a, ih⟩

section df
variable {Ev Ob Be Df K1 K2 : Type} [Universe Df] [hk1 : HasCode Df K1] [hk2 : HasCode Df K2]
  [DecidableEq K1] [DecidableEq K2]

/-- A dynamic-field entry filed under one key type matches no key of another type. -/
theorem keyMatches_other_type (e : _root_.Bag.Entry Df) (k1 : K1) (k2 : K2) (hne : hk1.code ≠ hk2.code)
    (h : _root_.Bag.Entry.keyMatches e k2 = true) : _root_.Bag.Entry.keyMatches e k1 = false := by
  unfold _root_.Bag.Entry.keyMatches at h ⊢
  by_cases hc : e.kc = hk2.code
  · have : ¬ e.kc = hk1.code := fun h1 => hne (h1.symm.trans hc)
    simp [this]
  · simp [hc] at h

/-- A write under one key type leaves the presence check of every key of another type as it was. -/
theorem has_set_other_type {V : Type} [hv : HasCode Df V] (ru wu : _root_.Object.UID) (k1 : K1) (k2 : K2) (v : V)
    (world : _root_.Prover.World.World Ev Ob (_root_.Bag.Entry Df) Be) (hne : hk1.code ≠ hk2.code) :
    (_root_.Dynamic_field.has K1 ru k1 (_root_.Dynamic_field.set K2 V wu k2 v world)).1 =
      (_root_.Dynamic_field.has K1 ru k1 world).1 := by
  unfold _root_.Dynamic_field.has _root_.Dynamic_field.set
  simp only [List.any_cons]
  have hw := BagFacts.keyMatches_pack (U := Df) k2 v
  rw [keyMatches_other_type _ k1 k2 hne hw, Bool.and_false, Bool.false_or]
  apply ListFacts.any_filter_not_of_disjoint
  intro entry hr
  rcases Bool.and_eq_true_iff.mp hr with ⟨_, h2⟩
  simp [keyMatches_other_type entry.2 k1 k2 hne h2]

/-- A write under one key type leaves the read of every key of another type as it was. -/
theorem borrow_set_other_type {V R : Type} [hv : HasCode Df V] [hr : HasCode Df R] [Inhabited R]
    (ru wu : _root_.Object.UID) (k1 : K1) (k2 : K2) (v : V)
    (world : _root_.Prover.World.World Ev Ob (_root_.Bag.Entry Df) Be) (hne : hk1.code ≠ hk2.code) :
    (_root_.Dynamic_field.borrow K1 R ru k1 (_root_.Dynamic_field.set K2 V wu k2 v world)).1 =
      (_root_.Dynamic_field.borrow K1 R ru k1 world).1 := by
  unfold _root_.Dynamic_field.borrow _root_.Dynamic_field.set
  simp only
  have hw := BagFacts.keyMatches_pack (U := Df) k2 v
  rw [List.findSome?_cons]
  simp only [keyMatches_other_type _ k1 k2 hne hw, Bool.and_false, Bool.false_eq_true, if_false]
  apply congrArg (fun result : Option R => result.getD default)
  apply ListFacts.findSome?_filter_not_of_removed_none
  intro entry hrm
  rcases Bool.and_eq_true_iff.mp hrm with ⟨_, h2⟩
  simp [keyMatches_other_type entry.2 k1 k2 hne h2]
end df

/-- The `insert_pair` loop returns the index it was handed, keeps the borrow it was handed, and sets
`next_index` to that index plus two (`merkle_tree.move:58-73`). -/
theorem insert_pair_loop_shape : ∀ (n : Nat) (t0 : Mutation Tree) (i : BoundedNat (2^64))
    (node : BoundedNat (2^256)) (pos idx : BoundedNat (2^64)),
    t0.val.levels.val - i.val ≤ n → i.val < 2^64 - 1 →
    (insert_pair.while_0 t0 i node pos idx).1 = idx ∧
    (insert_pair.while_0 t0 i node pos idx).2.loc = t0.loc ∧
    (insert_pair.while_0 t0 i node pos idx).2.path = t0.path ∧
    (insert_pair.while_0 t0 i node pos idx).2.val.next_index = BoundedNat.add idx 2 := by
  intro n
  induction n with
  | zero =>
    intro t0 i node pos idx hk hi
    have hadd : (BoundedNat.add i 1).val = i.val + 1 := by
      have h1 : (1 : BoundedNat (2^64)).val = 1 := rfl
      simp only [BoundedNat.add, h1]
      simp only [show (2:Nat)^64 > 0 by decide, dite_true]
      exact Nat.mod_eq_of_lt (by omega)
    have hlt : BoundedNat.lt (BoundedNat.add i 1) t0.val.levels = false := by
      unfold BoundedNat.lt
      rw [hadd]
      cases h : Nat.blt (i.val + 1) t0.val.levels.val
      · rfl
      · rw [Nat.blt_eq] at h; omega
    rw [essey_v4_pool.Merkle_tree.insert_pair.while_0.eq_1]
    simp [hlt, essey_v4_pool.Merkle_tree.insert_pair.while_0.after]
  | succ n ih =>
    intro t0 i node pos idx hk hi
    have hadd : (BoundedNat.add i 1).val = i.val + 1 := by
      have h1 : (1 : BoundedNat (2^64)).val = 1 := rfl
      simp only [BoundedNat.add, h1]
      simp only [show (2:Nat)^64 > 0 by decide, dite_true]
      exact Nat.mod_eq_of_lt (by omega)
    rw [essey_v4_pool.Merkle_tree.insert_pair.while_0.eq_1]
    by_cases hlt : BoundedNat.lt (BoundedNat.add i 1) t0.val.levels = true
    · have hL := t0.val.levels.property
      have hlv : i.val + 1 < t0.val.levels.val := by
        simp [BoundedNat.lt, hadd] at hlt; omega
      simp only [hlt, if_true]
      split
      · have h := ih (Prover.Mutation.Mutation.set t0
          { t0.val with filled := List.set t0.val.filled (BoundedNat.add i 1).val node })
          (BoundedNat.add i 1)
        simpa using h _ _ idx (by simp [hadd]; omega) (by simp [hadd]; omega)
      · exact ih t0 (BoundedNat.add i 1) _ _ idx (by simp [hadd]; omega) (by simp [hadd]; omega)
    · simp only [Bool.not_eq_true] at hlt
      simp [hlt, essey_v4_pool.Merkle_tree.insert_pair.while_0.after]

/-- The `insert_pair` loop computes its tree from the value of the tree it is handed, not from where that tree
is borrowed from. -/
theorem insert_pair_loop_val (l1 l2 : Prover.Mutation.Loc) (p1 p2 : List (Edge AnyKey)) : ∀ (n : Nat) (v : Tree)
    (i : BoundedNat (2^64)) (node : BoundedNat (2^256)) (pos idx : BoundedNat (2^64)),
    v.levels.val - i.val ≤ n → i.val < 2^64 - 1 →
    (insert_pair.while_0 { loc := l1, path := p1, val := v } i node pos idx).2.val =
      (insert_pair.while_0 { loc := l2, path := p2, val := v } i node pos idx).2.val := by
  intro n
  induction n with
  | zero =>
    intro v i node pos idx hk hi
    have hadd : (BoundedNat.add i 1).val = i.val + 1 := by
      have h1 : (1 : BoundedNat (2^64)).val = 1 := rfl
      simp only [BoundedNat.add, h1]
      simp only [show (2:Nat)^64 > 0 by decide, dite_true]
      exact Nat.mod_eq_of_lt (by omega)
    have hlt : BoundedNat.lt (BoundedNat.add i 1) v.levels = false := by
      unfold BoundedNat.lt
      rw [hadd]
      cases h : Nat.blt (i.val + 1) v.levels.val
      · rfl
      · rw [Nat.blt_eq] at h; omega
    rw [essey_v4_pool.Merkle_tree.insert_pair.while_0.eq_1, essey_v4_pool.Merkle_tree.insert_pair.while_0.eq_1]
    simp [hlt, essey_v4_pool.Merkle_tree.insert_pair.while_0.after]
  | succ n ih =>
    intro v i node pos idx hk hi
    have hadd : (BoundedNat.add i 1).val = i.val + 1 := by
      have h1 : (1 : BoundedNat (2^64)).val = 1 := rfl
      simp only [BoundedNat.add, h1]
      simp only [show (2:Nat)^64 > 0 by decide, dite_true]
      exact Nat.mod_eq_of_lt (by omega)
    rw [essey_v4_pool.Merkle_tree.insert_pair.while_0.eq_1, essey_v4_pool.Merkle_tree.insert_pair.while_0.eq_1]
    by_cases hlt : BoundedNat.lt (BoundedNat.add i 1) v.levels = true
    · have hL := v.levels.property
      have hlv : i.val + 1 < v.levels.val := by
        simp [BoundedNat.lt, hadd] at hlt; omega
      simp only [hlt, if_true]
      cases hc : BoundedNat.eq (BoundedNat.mod pos 2) (0 : BoundedNat (2^64))
      · simp only [Bool.false_eq_true, if_false]
        exact ih v (BoundedNat.add i 1) _ _ idx (by simp [hadd]; omega) (by simp [hadd]; omega)
      · simp only [if_true]
        exact ih _ (BoundedNat.add i 1) _ _ idx (by simp [hadd]; omega) (by simp [hadd]; omega)
    · simp only [Bool.not_eq_true] at hlt
      simp [hlt, essey_v4_pool.Merkle_tree.insert_pair.while_0.after]

/-- One `merkle_tree::insert_pair` (`merkle_tree.move:52-74`) as a function of the tree alone. -/
def pairStep (tr : Tree) (left right : BoundedNat (2^256)) : Tree :=
  (insert_pair (Prover.Mutation.Mutation.ofLocal 0 tr) left right).2.val

theorem insert_pair_val (m : Mutation Tree) (left right : BoundedNat (2^256)) :
    (insert_pair m left right).2.val = pairStep m.val left right := by
  unfold pairStep insert_pair
  have hv : (Prover.Mutation.Mutation.ofLocal (Key := AnyKey) 0 m.val).val = m.val := rfl
  simp only [hv]
  split
  · exact insert_pair_loop_val _ _ _ _ _ m.val 0 _ _ _ (Nat.le_refl _) (by decide)
  · rfl

/-- `insert_pair` over the pairs `(leaves[i], leaves[i+1])`, `(leaves[i+2], leaves[i+3])`, ... in that order,
`k` of them. -/
def foldPairs (leaves : List (BoundedNat (2^256))) : Nat → BoundedNat (2^64) → Tree → Tree
  | 0, _, tr => tr
  | k + 1, i, tr =>
    foldPairs leaves k (BoundedNat.add i 2)
      (pairStep tr (_root_.MoveVector.borrow (BoundedNat (2^256)) leaves i)
        (_root_.MoveVector.borrow (BoundedNat (2^256)) leaves (BoundedNat.add i 1)))

section parent
variable {S T : Type} (p : Prover.Mutation.Mutation AnyKey S) (c : Prover.Mutation.Mutation AnyKey T)

/-- The four writeback guards of the `insert_leaves` loop body, decided for a tree borrowed from `Pool.tree`
(one path step) and for one borrowed from the `ActiveTreeKey` field (two steps). -/
theorem isParent_field (sid off : Nat) (hl : c.loc = p.loc) (hp : c.path = p.path ++ [.structField sid off]) :
    Prover.Mutation.Mutation.isParent p (.structField sid off) c = true := by
  simp [Prover.Mutation.Mutation.isParent, hl, hp, path_beq_refl, Prover.Mutation.Mutation.edgeMatchesAncestor,
    edge_beq_refl]

theorem isParent_two (e a b : Edge AnyKey) (hp : c.path = p.path ++ [a, b]) :
    Prover.Mutation.Mutation.isParent p e c = false := by
  simp [Prover.Mutation.Mutation.isParent, hp]

theorem isParentHyper_one (e1 e2 a : Edge AnyKey) (hp : c.path = p.path ++ [a]) :
    Prover.Mutation.Mutation.isParentHyper p [e1, e2] c = false := by
  simp [Prover.Mutation.Mutation.isParentHyper, hp]

theorem isParentHyper_field_key (sid off : Nat) (k k' : AnyKey) (hl : c.loc = p.loc)
    (hp : c.path = p.path ++ [.structField sid off, .mapKey k]) :
    Prover.Mutation.Mutation.isParentHyper p [.structField sid off, .mapKey k'] c = true := by
  simp [Prover.Mutation.Mutation.isParentHyper, hl, hp, path_beq_refl, Prover.Mutation.Mutation.edgeMatchesAncestor,
    edge_beq_refl]
end parent

variable (t : Type) [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t]

/-- An `insert_pair` that returns: the old `next_index` comes back, the borrow is the one handed in, and
`next_index` grew by exactly two over the naturals. -/
theorem insert_pair_ok (tree : Mutation Tree) (left right : BoundedNat (2^256))
    (hno : essey_v4_pool.Merkle_tree.insert_pair.aborts tree left right = .NoAbort) :
    (insert_pair tree left right).1 = tree.val.next_index ∧
    (insert_pair tree left right).2.loc = tree.loc ∧ (insert_pair tree left right).2.path = tree.path ∧
    (insert_pair tree left right).2.val.next_index.val = tree.val.next_index.val + 2 := by
  have hconv : BoundedNat.convert_aborts (bound_to := 2^8) tree.val.levels = false := by
    cases h : BoundedNat.convert_aborts (bound_to := 2^8) tree.val.levels
    · rfl
    · exfalso; revert hno; unfold essey_v4_pool.Merkle_tree.insert_pair.aborts; simp [h]
  have hshl : BoundedNat.shl_bounded_aborts (1 : BoundedNat (2^64))
      ((BoundedNat.convert tree.val.levels) : BoundedU8) = false := by
    cases h : BoundedNat.shl_bounded_aborts (1 : BoundedNat (2^64))
        ((BoundedNat.convert tree.val.levels) : BoundedU8)
    · rfl
    · exfalso; revert hno; unfold essey_v4_pool.Merkle_tree.insert_pair.aborts; simp [hconv, h]
  have hlt : BoundedNat.lt tree.val.next_index
      ((1 : BoundedNat (2^64)) <<< ((BoundedNat.convert tree.val.levels) : BoundedU8)) = true := by
    cases h : BoundedNat.lt tree.val.next_index
        ((1 : BoundedNat (2^64)) <<< ((BoundedNat.convert tree.val.levels) : BoundedU8))
    · exfalso; revert hno; unfold essey_v4_pool.Merkle_tree.insert_pair.aborts; simp [hconv, hshl, h]
    · rfl
  have hsmall : tree.val.next_index.val + 2 < 2^64 := by
    have hk : ((BoundedNat.convert tree.val.levels : BoundedU8)).val < 64 := by
      have h : ¬ (((BoundedNat.convert tree.val.levels : BoundedU8)).val ≥ Nat.log2 (2^64)) := by
        intro hge
        have := (bn_shl_bounded_aborts_iff (1 : BoundedNat (2^64))
          ((BoundedNat.convert tree.val.levels) : BoundedU8)).mpr hge
        simp [hshl] at this
      rw [Nat.log2_two_pow] at h
      omega
    have h1v : (1 : BoundedNat (2^64)).val = 1 := rfl
    have hs : ∀ n : Nat, ShiftLeft.shiftLeft (1 : Nat) n = 2 ^ n := fun n =>
      (Nat.shiftLeft_eq 1 n).trans (Nat.one_mul _)
    have hlt' := hlt
    simp [BoundedNat.lt, HShiftLeft.hShiftLeft, h1v, hs] at hlt'
    have hp : 2 ^ ((BoundedNat.convert tree.val.levels : BoundedU8)).val ≤ 2^63 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hm := Nat.mod_le (2 ^ ((BoundedNat.convert tree.val.levels : BoundedU8)).val) (2^64)
    omega
  obtain ⟨h1, h2, h3, h4⟩ := insert_pair_loop_shape _ tree 0 (essey_v4_pool.Merkle_tree.hash_pair left right)
    (BoundedNat.div tree.val.next_index 2) tree.val.next_index (Nat.le_refl _) (by decide)
  unfold insert_pair
  simp only [hlt, if_true]
  refine ⟨h1, h2, h3, ?_⟩
  rw [h4]
  have h2v : (2 : BoundedNat (2^64)).val = 2 := rfl
  simp only [BoundedNat.add, h2v]
  simp only [show (2:Nat)^64 > 0 by decide, dite_true]
  exact Nat.mod_eq_of_lt hsmall

/-- `active_mut` borrows `Pool.tree` while the tree number is 0, else the `ActiveTreeKey` field
(`pool.move:1032-1034`). -/
theorem active_mut_eq (p : Mutation (Pool t)) (w : World) :
    active_mut t p w =
      if BoundedNat.eq (tree_no t p.val w).1 (0 : BoundedNat (2^64)) then
        (Prover.Mutation.Mutation.borrowField p StructIdx.essey_v4_pool__pool__Pool 2 (fun s : Pool t => s.tree), p, w)
      else
        (Prover.Mutation.Mutation.borrowMapKey
          (Prover.Mutation.Mutation.borrowField p StructIdx.essey_v4_pool__pool__Pool 0 (fun s : Pool t => s.id))
          (AnyKey.k_S_essey_v4_pool__pool__ActiveTreeKey { dummy_field := false })
          (fun _ _ => (_root_.Dynamic_field.borrow ActiveTreeKey Tree p.val.id { dummy_field := false } w).1),
          p, w) := by
  unfold active_mut
  have h := tree_no_world t p.val w
  rcases hT : tree_no t p.val w with ⟨n, w1⟩
  rw [hT] at h
  simp only at h
  subst h
  simp only
  split <;> rfl

theorem active_eq (p : Pool t) (w : World) :
    (active t p w).1 =
      if BoundedNat.eq (tree_no t p w).1 (0 : BoundedNat (2^64)) then p.tree
      else (_root_.Dynamic_field.borrow ActiveTreeKey Tree p.id { dummy_field := false } w).1 := by
  unfold active
  have h := tree_no_world t p w
  rcases hT : tree_no t p w with ⟨n, w1⟩
  rw [hT] at h
  simp only at h
  subst h
  simp only
  split <;> rfl

theorem tree_no_fst (p : Pool t) (w : World) :
    (tree_no t p w).1 =
      if (_root_.Dynamic_field.has TreeNoKey p.id { dummy_field := false } w).1 then
        (_root_.Dynamic_field.borrow TreeNoKey (BoundedNat (2^64)) p.id { dummy_field := false } w).1
      else 0 := by
  unfold tree_no
  simp only [_root_.Dynamic_field.has, _root_.Dynamic_field.borrow]
  split <;> rfl

theorem tree_no_bump (p : Pool t) (w : World) :
    (tree_no t p (_root_.Prover.World.World.bump_user_events w)).1 = (tree_no t p w).1 := by
  simp only [tree_no_fst, dynamic_field_has_bump_user_events, dynamic_field_borrow_bump_user_events]

theorem tree_no_set_active (p : Pool t) (uid : _root_.Object.UID) (k : ActiveTreeKey) (v : Tree) (w : World) :
    (tree_no t p (_root_.Dynamic_field.set ActiveTreeKey Tree uid k v w)).1 = (tree_no t p w).1 := by
  simp only [tree_no_fst]
  rw [has_set_other_type (K1 := TreeNoKey) (K2 := ActiveTreeKey) p.id uid { dummy_field := false } k v w
      (by decide),
    borrow_set_other_type (K1 := TreeNoKey) (K2 := ActiveTreeKey) (R := BoundedNat (2^64)) p.id uid
      { dummy_field := false } k v w (by decide)]

theorem active_bump (p : Pool t) (w : World) :
    (active t p (_root_.Prover.World.World.bump_user_events w)).1 = (active t p w).1 := by
  simp only [active_eq, tree_no_bump, dynamic_field_borrow_bump_user_events]

theorem path_field_key {S U V : Type} (p : Prover.Mutation.Mutation AnyKey S) (sid off : Nat) (sel : S → U)
    (k : AnyKey) (lookup : U → AnyKey → V) :
    (Prover.Mutation.Mutation.borrowMapKey (Prover.Mutation.Mutation.borrowField p sid off sel) k lookup).path =
      p.path ++ [.structField sid off, .mapKey k] := by
  simp [Prover.Mutation.Mutation.path_borrowMapKey, Prover.Mutation.Mutation.path_borrowField]

theorem drop_field_key {S U V : Type} (p : Prover.Mutation.Mutation AnyKey S) (sid off : Nat) (sel : S → U)
    (k : AnyKey) (lookup : U → AnyKey → V) :
    List.drop p.path.length
      (Prover.Mutation.Mutation.borrowMapKey (Prover.Mutation.Mutation.borrowField p sid off sel) k lookup).path =
      [.structField sid off, .mapKey k] := by
  simp [path_field_key]

theorem tree_no_tree (p : Pool t) (x : Tree) (w : World) : tree_no t { p with tree := x } w = tree_no t p w := rfl

theorem active_mut_snd (p : Mutation (Pool t)) (w : World) : (active_mut t p w).2 = (p, w) := by
  rw [active_mut_eq]
  split <;> rfl

/-- The active tree after the loop body wrote tree 0 (`Pool.tree`) and emitted its two events. -/
theorem active_after_tree (p : Pool t) (v : Tree) (w : World)
    (hz : BoundedNat.eq (tree_no t p w).1 (0 : BoundedNat (2^64)) = true) :
    (active t { p with tree := v }
      (_root_.Prover.World.World.bump_user_events (_root_.Prover.World.World.bump_user_events w))).1 = v := by
  simp only [active_bump]
  rw [active_eq]
  simp only [tree_no_tree, hz, if_true]

/-- The active tree after the loop body wrote a rolled tree back under `ActiveTreeKey` and emitted its two
events. -/
theorem active_after_set (p : Pool t) (v : Tree) (w : World)
    (hz : BoundedNat.eq (tree_no t p w).1 (0 : BoundedNat (2^64)) = false) :
    (active t p (_root_.Prover.World.World.bump_user_events (_root_.Prover.World.World.bump_user_events
      (_root_.Dynamic_field.set ActiveTreeKey Tree p.id { dummy_field := false } v w)))).1 = v := by
  simp only [active_bump]
  rw [active_eq]
  simp only [tree_no_set_active, hz, Bool.false_eq_true, if_false, dynamic_field_borrow_set_same]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The `insert_leaves` loop from position `i` (`pool.move:1020-1025`), when it returns: the tree number is as it
was, the active tree is `insert_pair` folded over the remaining pairs in order, and its `next_index` grew by the
number of leaves left. -/
theorem insert_loop_tree : ∀ (k : Nat) (p : Mutation (Pool t)) (i : BoundedNat (2^64)) (w : World)
    (pid : _root_.Object.ID) (n base : BoundedNat (2^64)) (leaves : List (BoundedNat (2^256)))
    (encs : List (List (BoundedNat (2^8)))) (w0 : World),
    n.val - i.val ≤ k → n.val + 2 < 2^64 → (n.val - i.val) % 2 = 0 →
    insert_leaves.aborts.while_0 t p i w pid n base leaves encs w0 = .NoAbort →
    (tree_no t (insert_leaves.while_0 t p i w pid n base leaves encs w0).1.val
      (insert_leaves.while_0 t p i w pid n base leaves encs w0).2).1 = (tree_no t p.val w).1 ∧
    (active t (insert_leaves.while_0 t p i w pid n base leaves encs w0).1.val
      (insert_leaves.while_0 t p i w pid n base leaves encs w0).2).1.next_index.val =
      (active t p.val w).1.next_index.val + (n.val - i.val) ∧
    (active t (insert_leaves.while_0 t p i w pid n base leaves encs w0).1.val
      (insert_leaves.while_0 t p i w pid n base leaves encs w0).2).1 =
      foldPairs leaves ((n.val - i.val) / 2) i (active t p.val w).1 := by
  intro k
  induction k with
  | zero =>
    intro p i w pid n base leaves encs w0 hk hn he h
    have hlt : BoundedNat.lt i n = false := by
      unfold BoundedNat.lt
      cases h : Nat.blt i.val n.val
      · rfl
      · rw [Nat.blt_eq] at h; omega
    rw [insert_leaves.while_0.eq_1]
    simp only [hlt, Bool.false_eq_true, if_false, insert_leaves.while_0.after]
    have h0 : (n.val - i.val) / 2 = 0 := by omega
    rw [h0]
    exact ⟨trivial, by omega, rfl⟩
  | succ k ih =>
    intro p i w pid n base leaves encs w0 hk hn he h
    by_cases hlt : BoundedNat.lt i n = true
    · have hiv : i.val < n.val := by simpa [BoundedNat.lt] using hlt
      have hadd := add_two_val i n hiv hn
      have hk2 : (n.val - i.val) / 2 = (n.val - (BoundedNat.add i 2).val) / 2 + 1 := by rw [hadd]; omega
      rw [insert_leaves.aborts.while_0.eq_1] at h
      unfold insert_leaves.aborts.while_0_step at h
      rw [insert_leaves.while_0.eq_1]
      simp only [hlt, if_true] at h ⊢
      have hE := active_mut_eq t p w
      have hS := active_mut_snd t p w
      rcases hA : active_mut t p w with ⟨tm, p2, w3⟩
      rw [hA] at hE hS h
      simp only [Prod.mk.injEq] at hS
      obtain ⟨rfl, rfl⟩ := hS
      simp only at h ⊢
      cases ham : active_mut.aborts t p2 w3 with
      | Aborted c => simp only [ham] at h; cases h
      | NoAbort =>
      simp only [ham] at h
      cases hb1 : _root_.MoveVector.borrow.aborts (BoundedNat (2^256)) leaves i with
      | true => simp only [hb1, if_true] at h; cases h
      | false =>
      simp only [hb1, Bool.false_eq_true, if_false] at h
      cases ha1 : BoundedNat.add_aborts i (1 : BoundedNat (2^64)) with
      | true => simp only [ha1, if_true] at h; cases h
      | false =>
      simp only [ha1, Bool.false_eq_true, if_false] at h
      cases hb2 : _root_.MoveVector.borrow.aborts (BoundedNat (2^256)) leaves (BoundedNat.add i 1) with
      | true => simp only [hb2, if_true] at h; cases h
      | false =>
      simp only [hb2, Bool.false_eq_true, if_false] at h
      cases hip : essey_v4_pool.Merkle_tree.insert_pair.aborts tm
          (_root_.MoveVector.borrow (BoundedNat (2^256)) leaves i)
          (_root_.MoveVector.borrow (BoundedNat (2^256)) leaves (BoundedNat.add i 1)) with
      | Aborted c => simp only [hip] at h; cases h
      | NoAbort =>
      simp only [hip] at h
      cases hb3 : _root_.MoveVector.borrow.aborts (List (BoundedNat (2^8))) encs i with
      | true => simp only [hb3, if_true] at h; cases h
      | false =>
      simp only [hb3, Bool.false_eq_true, if_false] at h
      obtain ⟨_, hloc, hpath, hnext⟩ := insert_pair_ok tm _ _ hip
      have hval := insert_pair_val tm (_root_.MoveVector.borrow (BoundedNat (2^256)) leaves i)
        (_root_.MoveVector.borrow (BoundedNat (2^256)) leaves (BoundedNat.add i 1))
      rcases hC : insert_pair tm (_root_.MoveVector.borrow (BoundedNat (2^256)) leaves i)
          (_root_.MoveVector.borrow (BoundedNat (2^256)) leaves (BoundedNat.add i 1)) with ⟨idx, tm'⟩
      rw [hC] at h hloc hpath hnext hval
      simp only at h hloc hpath hnext hval ⊢
      cases ha2 : BoundedNat.add_aborts (BoundedNat.lor base idx) (1 : BoundedNat (2^64)) with
      | true => simp only [ha2, if_true] at h; cases h
      | false =>
      simp only [ha2, Bool.false_eq_true, if_false] at h
      cases hb4 : _root_.MoveVector.borrow.aborts (List (BoundedNat (2^8))) encs (BoundedNat.add i 1) with
      | true => simp only [hb4, if_true] at h; cases h
      | false =>
      simp only [hb4, Bool.false_eq_true, if_false] at h
      cases ha3 : BoundedNat.add_aborts i (2 : BoundedNat (2^64)) with
      | true => simp only [ha3, if_true] at h; cases h
      | false =>
      simp only [ha3, Bool.false_eq_true, if_false] at h
      cases hz : BoundedNat.eq (tree_no t p2.val w3).1 (0 : BoundedNat (2^64))
      · simp only [hz, Bool.false_eq_true, if_false, Prod.mk.injEq, and_true] at hE
        subst hE
        have hP1 : Prover.Mutation.Mutation.isParent p2 (Edge.structField StructIdx.essey_v4_pool__pool__Pool 2)
            tm' = false := isParent_two p2 tm' _ _ _ (hpath.trans (path_field_key _ _ _ _ _ _))
        have hP2 : Prover.Mutation.Mutation.isParentHyper p2 [Edge.structField StructIdx.essey_v4_pool__pool__Pool 0,
            Edge.mapKey AnyKey.unit] tm' = true :=
          isParentHyper_field_key p2 tm' _ _ _ _ hloc (hpath.trans (path_field_key _ _ _ _ _ _))
        simp only [hP1, hP2, Bool.false_eq_true, if_false, if_true, drop_field_key, _root_.Event.emit] at h ⊢
        obtain ⟨r1, r2, r3⟩ := ih _ _ _ pid n base leaves encs w0 (by rw [hadd]; omega) hn (by rw [hadd]; omega) h
        rw [active_after_set t p2.val tm'.val w3 hz] at r2 r3
        simp only [Prover.Mutation.Mutation.val_borrowMapKey] at hnext hval
        rw [r1, r2, r3, hk2, hnext, hval, hadd, active_eq]
        simp only [tree_no_bump, tree_no_set_active, hz, Bool.false_eq_true, if_false]
        exact ⟨trivial, by omega, rfl⟩
      · simp only [hz, if_true, Prod.mk.injEq, and_true] at hE
        subst hE
        have hP1 : Prover.Mutation.Mutation.isParent p2 (Edge.structField StructIdx.essey_v4_pool__pool__Pool 2)
            tm' = true := isParent_field p2 tm' _ _ hloc hpath
        have hP2 : ∀ v : Pool t, Prover.Mutation.Mutation.isParentHyper (Prover.Mutation.Mutation.set p2 v)
            [Edge.structField StructIdx.essey_v4_pool__pool__Pool 0, Edge.mapKey AnyKey.unit] tm' = false :=
          fun v => isParentHyper_one (Prover.Mutation.Mutation.set p2 v) tm' _ _ _ hpath
        simp only [hP1, hP2, Bool.false_eq_true, if_false, if_true, _root_.Event.emit] at h ⊢
        obtain ⟨r1, r2, r3⟩ := ih _ _ _ pid n base leaves encs w0 (by rw [hadd]; omega) hn (by rw [hadd]; omega) h
        simp only [Prover.Mutation.Mutation.val_set] at r1 r2 r3
        rw [active_after_tree t p2.val tm'.val w3 hz] at r2 r3
        simp only [Prover.Mutation.Mutation.val_borrowField] at hnext hval
        rw [r1, r2, r3, hk2, hnext, hval, hadd, active_eq]
        simp only [tree_no_bump, tree_no_tree, hz, if_true]
        exact ⟨trivial, by omega, rfl⟩
    · simp only [Bool.not_eq_true] at hlt
      have hge : ¬ i.val < n.val := by
        intro hc
        have hb : Nat.blt i.val n.val = true := by rw [Nat.blt_eq]; exact hc
        unfold BoundedNat.lt at hlt
        rw [hb] at hlt
        cases hlt
      rw [insert_leaves.while_0.eq_1]
      simp only [hlt, Bool.false_eq_true, if_false, insert_leaves.while_0.after]
      have h0 : (n.val - i.val) / 2 = 0 := by omega
      rw [h0]
      exact ⟨trivial, by omega, rfl⟩

/-- An `insert_leaves` that returns (`pool.move:1014-1026`) leaves the tree number as it was, advances the active
tree's `next_index` by `leaves.length()`, and leaves the active tree equal to `insert_pair` folded over
`(leaves[0], leaves[1])`, `(leaves[2], leaves[3])`, ... in that order. It never rolls: `roll_tree`
(`pool.move:636`) is a separate entry, and a full tree makes `insert_pair` abort (`merkle_tree.move:54`). -/
theorem insert_leaves_tree (p : Mutation (Pool t)) (leaves : List (BoundedNat (2^256)))
    (encs : List (List (BoundedNat (2^8)))) (world : World)
    (h : insert_leaves.aborts t p leaves encs world = .NoAbort)
    (hn : (_root_.MoveVector.length (BoundedNat (2^256)) leaves).val + 2 < 2^64)
    (he : (_root_.MoveVector.length (BoundedNat (2^256)) leaves).val % 2 = 0) :
    (tree_no t (insert_leaves t p leaves encs world).1.val (insert_leaves t p leaves encs world).2).1 =
      (tree_no t p.val world).1 ∧
    (active t (insert_leaves t p leaves encs world).1.val
      (insert_leaves t p leaves encs world).2).1.next_index.val =
      (active t p.val world).1.next_index.val + (_root_.MoveVector.length (BoundedNat (2^256)) leaves).val ∧
    (active t (insert_leaves t p leaves encs world).1.val (insert_leaves t p leaves encs world).2).1 =
      foldPairs leaves ((_root_.MoveVector.length (BoundedNat (2^256)) leaves).val / 2) 0
        (active t p.val world).1 := by
  have hv := insert_leaves_version t p leaves encs world h
  unfold insert_leaves.aborts at h
  simp only [hv, if_true] at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_unless h
  have hw := tree_no_world t p.val world
  unfold insert_leaves
  simp only [hv, if_true]
  rcases hT : tree_no t p.val world with ⟨tn, w1⟩
  rw [hT] at hw h
  simp only at hw h ⊢
  subst hw
  have h0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  have r := insert_loop_tree t _ p 0 w1 _ _ _ leaves encs w1 (Nat.le_refl _) hn (by rw [h0]; exact he) h
  rw [h0] at r
  simpa [hT] using r

theorem next_index_world (p : Pool t) (w : World) : (next_index t p w).2 = w := by
  unfold next_index
  exact active_world t p w

/-- What `pool::next_index` returns: the active tree's `next_index` (`pool.move:657`). -/
theorem next_index_fst (p : Pool t) (w : World) : (next_index t p w).1 = (active t p w).1.next_index := by
  unfold next_index
  rfl

/-- `tree_no` reads the pool's `id` and the world's dynamic fields, nothing else. -/
theorem tree_no_df (p q : Pool t) (w v : World) (hid : q.id = p.id) (hdf : v.df_entries = w.df_entries) :
    (tree_no t q v).1 = (tree_no t p w).1 := by
  simp only [tree_no_fst, hid]
  rw [dynamic_field_has_fst_eq_of_df_entries_eq TreeNoKey p.id _ v w hdf,
    dynamic_field_borrow_fst_eq_of_df_entries_eq TreeNoKey (BoundedNat (2^64)) p.id _ v w hdf]

/-- The active tree is read from the pool's `id` and `tree` and the world's dynamic fields, nothing else. -/
theorem active_df (p q : Pool t) (w v : World) (hid : q.id = p.id) (htree : q.tree = p.tree)
    (hdf : v.df_entries = w.df_entries) : (active t q v).1 = (active t p w).1 := by
  simp only [active_eq, tree_no_df t p q w v hid hdf, hid, htree]
  rw [dynamic_field_borrow_fst_eq_of_df_entries_eq ActiveTreeKey Tree p.id _ v w hdf]

theorem mark_spent_same (p : Mutation (Pool t)) (root n0 n1 : BoundedNat (2^256)) (world : World) :
    (mark_spent t p root n0 n1 world).1.val.id = p.val.id ∧
    (mark_spent t p root n0 n1 world).1.val.tree = p.val.tree ∧
    (mark_spent t p root n0 n1 world).2.df_entries = world.df_entries := by
  unfold mark_spent
  simp [check_spend_world, _root_.Event.emit]

/-- A `pay` that returns writes neither `id` nor `tree` nor any dynamic field. -/
theorem pay_same (p : Mutation (Pool t)) (amount : BoundedNat (2^64)) (to : Address)
    (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address) (ge : Bool)
    (h : pay.aborts t p amount to ctx world ga ge = .NoAbort) :
    (pay t p amount to ctx world ga ge).1.val.id = p.val.id ∧
    (pay t p amount to ctx world ga ge).1.val.tree = p.val.tree ∧
    (pay t p amount to ctx world ga ge).2.2.1.df_entries = world.df_entries := by
  cases h0 : BoundedNat.eq amount (0 : BoundedNat (2^64))
  · have hge : BoundedNat.ge (_root_.Balance.value t p.val.balance) amount = true := by
      unfold pay.aborts at h
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      exact (ar_if h).1
    unfold pay
    simp [h0, hge, _root_.Balance.split, _root_.Transfer.public_transfer, _root_.Coin.from_balance]
  · unfold pay
    simp [h0]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- L1.3: a `joinsplit` that returns stays in the same tree and advances its `next_index` by four. -/
theorem joinsplit_tree (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer_fee : BoundedNat (2^64))
    (recipient relayer : Address) (public_amount : BoundedNat (2^256)) (encs : List (List (BoundedNat (2^8))))
    (kind : BoundedNat (2^8)) (clock : _root_.Clock.Clock) (world : World)
    (h : joinsplit.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient
      relayer public_amount encs kind clock world = .NoAbort) :
    (tree_no t (joinsplit t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient relayer
      public_amount encs kind clock world).1.val (joinsplit t p cfg proof root n0 n1 outs eph_x eph_y fee_ct
      fee_commit relayer_fee recipient relayer public_amount encs kind clock world).2).1 =
      (tree_no t p.val world).1 ∧
    (active t (joinsplit t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient relayer
      public_amount encs kind clock world).1.val (joinsplit t p cfg proof root n0 n1 outs eph_x eph_y fee_ct
      fee_commit relayer_fee recipient relayer public_amount encs kind clock world).2).1.next_index.val =
      (active t p.val world).1.next_index.val + 4 := by
  obtain ⟨_, _, hfee, hrel, hlen, hroom, _, _, _, hins⟩ := joinsplit_noabort t p cfg proof root n0 n1 outs eph_x
    eph_y fee_ct fee_commit relayer_fee recipient relayer public_amount encs kind clock world h
  have hlen' := len_small outs 4 (by decide) hlen
  have hl4 : (_root_.MoveVector.length (BoundedNat (2^256)) outs).val = 4 := by
    have h4 : (4 : BoundedNat (2^64)).val = 4 := rfl
    simpa [BoundedNat.eq, h4] using hlen
  obtain ⟨r1, r2, _⟩ := insert_leaves_tree t _ outs encs _ hins hlen' (by rw [hl4])
  obtain ⟨s1, s2, s3⟩ := mark_spent_same t p root n0 n1 world
  unfold joinsplit
  simp only [hfee, hrel, hlen, hroom, ↓reduceIte, room_for_world, check_spend_world, accept_fee_world,
    ext_hash_world, verify_world]
  rw [r1, r2, hl4, tree_no_df t _ _ _ _ s1 s3, active_df t _ _ _ _ s1 s2 s3]
  exact ⟨rfl, rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- L1.3: a `joinsplit2` that returns stays in the same tree and advances its `next_index` by four. -/
theorem joinsplit2_tree (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer : Address) (relayer_fee : BoundedNat (2^64))
    (encs : List (List (BoundedNat (2^8)))) (now_s : BoundedNat (2^64)) (cap_ct : List (BoundedNat (2^256)))
    (clock : _root_.Clock.Clock) (world : World)
    (h : joinsplit2.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      now_s cap_ct clock world = .NoAbort) :
    (tree_no t (joinsplit2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      now_s cap_ct clock world).1.val (joinsplit2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit
      relayer relayer_fee encs now_s cap_ct clock world).2).1 = (tree_no t p.val world).1 ∧
    (active t (joinsplit2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      now_s cap_ct clock world).1.val (joinsplit2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit
      relayer relayer_fee encs now_s cap_ct clock world).2).1.next_index.val =
      (active t p.val world).1.next_index.val + 4 := by
  obtain ⟨_, hfee, hrel, hlen, hcap, _, _, _, hroom, _, _, _, _, hins⟩ := joinsplit2_noabort t p cfg proof root n0
    n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s cap_ct clock world h
  have hlen' := len_small outs 4 (by decide) hlen
  have hl4 : (_root_.MoveVector.length (BoundedNat (2^256)) outs).val = 4 := by
    have h4 : (4 : BoundedNat (2^64)).val = 4 := rfl
    simpa [BoundedNat.eq, h4] using hlen
  obtain ⟨r1, r2, _⟩ := insert_leaves_tree t _ outs encs _ hins hlen' (by rw [hl4])
  obtain ⟨s1, s2, s3⟩ := mark_spent_same t p root n0 n1 world
  unfold joinsplit2
  simp only [hfee, hrel, hlen, hcap, hroom, ↓reduceIte, room_for_world, check_spend_world, accept_fee_world,
    ext_hash_world, verify_world, _root_.Event.emit, tree_no_bump, active_bump]
  rw [r1, r2, hl4, tree_no_df t _ _ _ _ s1 s3, active_df t _ _ _ _ s1 s2 s3]
  exact ⟨rfl, rfl⟩

end Proofs.PoolTree
