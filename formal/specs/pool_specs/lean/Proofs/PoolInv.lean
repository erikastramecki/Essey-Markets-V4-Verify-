import essey_v4_pool.Pool
import Proofs.PoolFrame
import Proofs.PoolSpend
import Proofs.PoolTree
import Proofs.PoolAdmin

/-! The active-tree invariant of `pool.move` over call sequences. `tree_no` (`pool.move:659-661`) reads `TreeNoKey`
under the pool's id; while it is not 0, `active` and `active_mut` (`pool.move:1028-1035`) borrow `ActiveTreeKey`,
which `roll_tree` (`pool.move:636-648`) alone adds. Both fields live in the model's `World`. -/
namespace Proofs.PoolInv

open essey_v4_pool.Pool Proofs.PoolFrame Proofs.PoolSpend Proofs.PoolTree Proofs.PoolAdmin
open essey_v4_pool.Merkle_tree (Tree)

variable (t : Type) [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t]

/-- A dynamic-field entry filed under a key of type `TreeNoKey` or `ActiveTreeKey`, whatever its parent. -/
def isTreeKey (e : Nat × Bag.Entry _root_.TyCode) : Bool :=
  decide (e.2.kc = _root_.TyCode.essey_v4_pool__pool__TreeNoKey) ||
    decide (e.2.kc = _root_.TyCode.essey_v4_pool__pool__ActiveTreeKey)

/-- The world's `TreeNoKey` and `ActiveTreeKey` entries, in order. -/
def treeOf (w : World) : List (Nat × Bag.Entry _root_.TyCode) := w.df_entries.filter isTreeKey

/-- The `TreeNoKey` and `ActiveTreeKey` entries filed under one object id. -/
def treeAt (uid : _root_.Object.UID) (w : World) : List (Nat × Bag.Entry _root_.TyCode) :=
  (treeOf w).filter (fun e => e.1 == _root_.Dynamic_field.uidKey uid)

/-- The world's `TreeNoKey` entries, in order. -/
def treeNoOf (w : World) : List (Nat × Bag.Entry _root_.TyCode) :=
  w.df_entries.filter (fun e => decide (e.2.kc = _root_.TyCode.essey_v4_pool__pool__TreeNoKey))

/-- A write under a key whose type a filter never selects leaves the filtered entries as they were. -/
theorem filter_set_other {K V : Type} [hk : HasCode _root_.TyCode K] [hv : HasCode _root_.TyCode V] [DecidableEq K]
    (P : Nat × Bag.Entry _root_.TyCode → Bool) (hP : ∀ e, P e = true → e.2.kc ≠ hk.code)
    (uid : _root_.Object.UID) (k : K) (v : V) (w : World) :
    (_root_.Dynamic_field.set K V uid k v w).df_entries.filter P = w.df_entries.filter P := by
  unfold _root_.Dynamic_field.set
  have hhead : P (_root_.Dynamic_field.uidKey uid,
      ({ kc := hk.code, k := hk.proof.symm ▸ k, vc := hv.code, v := hv.proof.symm ▸ v } :
        Bag.Entry _root_.TyCode)) = false := by
    cases hc : P (_root_.Dynamic_field.uidKey uid,
      ({ kc := hk.code, k := hk.proof.symm ▸ k, vc := hv.code, v := hv.proof.symm ▸ v } :
        Bag.Entry _root_.TyCode))
    · rfl
    · exact absurd rfl (hP _ hc)
  simp only [List.filter_cons, hhead, Bool.false_eq_true, ↓reduceIte]
  apply filter_filter_of_imp
  intro e he
  cases hm : Bag.Entry.keyMatches e.2 k
  · simp
  · exact absurd (keyMatches_kc _ _ hm) (hP e he)

theorem filter_remove_other {K V : Type} [hk : HasCode _root_.TyCode K] [hv : HasCode _root_.TyCode V]
    [DecidableEq K] [Inhabited V]
    (P : Nat × Bag.Entry _root_.TyCode → Bool) (hP : ∀ e, P e = true → e.2.kc ≠ hk.code)
    (uid : _root_.Object.UID) (k : K) (w : World) :
    (_root_.Dynamic_field.remove K V uid k w).2.df_entries.filter P = w.df_entries.filter P := by
  unfold _root_.Dynamic_field.remove
  apply filter_filter_of_imp
  intro e he
  cases hm : Bag.Entry.keyMatches e.2 k
  · simp
  · exact absurd (keyMatches_kc _ _ hm) (hP e he)

theorem tree_kc {e : Nat × Bag.Entry _root_.TyCode} (h : isTreeKey e = true) :
    e.2.kc = _root_.TyCode.essey_v4_pool__pool__TreeNoKey ∨
      e.2.kc = _root_.TyCode.essey_v4_pool__pool__ActiveTreeKey := by
  unfold isTreeKey at h
  simpa using h

/-- A write under a key of a third type leaves every `TreeNoKey` and `ActiveTreeKey` entry as it was. -/
theorem treeOf_set {K V : Type} [hk : HasCode _root_.TyCode K] [hv : HasCode _root_.TyCode V] [DecidableEq K]
    (h1 : hk.code ≠ _root_.TyCode.essey_v4_pool__pool__TreeNoKey)
    (h2 : hk.code ≠ _root_.TyCode.essey_v4_pool__pool__ActiveTreeKey)
    (uid : _root_.Object.UID) (k : K) (v : V) (w : World) :
    treeOf (_root_.Dynamic_field.set K V uid k v w) = treeOf w := by
  unfold treeOf
  apply filter_set_other
  intro e he hc
  rcases tree_kc he with h | h
  · exact h1 (hc ▸ h)
  · exact h2 (hc ▸ h)

theorem treeNoOf_set {K V : Type} [hk : HasCode _root_.TyCode K] [hv : HasCode _root_.TyCode V] [DecidableEq K]
    (h1 : hk.code ≠ _root_.TyCode.essey_v4_pool__pool__TreeNoKey)
    (uid : _root_.Object.UID) (k : K) (v : V) (w : World) :
    treeNoOf (_root_.Dynamic_field.set K V uid k v w) = treeNoOf w := by
  unfold treeNoOf
  apply filter_set_other
  intro e he hc
  have h : e.2.kc = _root_.TyCode.essey_v4_pool__pool__TreeNoKey := by simpa using he
  exact h1 (hc ▸ h)

/-- The read guard of a `TreeNoKey` or `ActiveTreeKey` field selects only entries `treeAt` keeps. -/
theorem guard_tree {K : Type} [hk : HasCode _root_.TyCode K] [DecidableEq K]
    (hK : hk.code = _root_.TyCode.essey_v4_pool__pool__TreeNoKey ∨
      hk.code = _root_.TyCode.essey_v4_pool__pool__ActiveTreeKey)
    (uid : _root_.Object.UID) (k : K) (e : Nat × Bag.Entry _root_.TyCode)
    (he : (e.1 == _root_.Dynamic_field.uidKey uid && Bag.Entry.keyMatches e.2 k) = true) :
    isTreeKey e = true ∧ (e.1 == _root_.Dynamic_field.uidKey uid) = true := by
  simp only [Bool.and_eq_true] at he
  have hkc := keyMatches_kc _ _ he.2
  refine ⟨?_, he.1⟩
  unfold isTreeKey
  rw [hkc]
  rcases hK with h | h <;> simp [h]

theorem any_tree {K : Type} [hk : HasCode _root_.TyCode K] [DecidableEq K]
    (hK : hk.code = _root_.TyCode.essey_v4_pool__pool__TreeNoKey ∨
      hk.code = _root_.TyCode.essey_v4_pool__pool__ActiveTreeKey)
    (uid : _root_.Object.UID) (k : K) (w : World) :
    w.df_entries.any (fun e => e.1 == _root_.Dynamic_field.uidKey uid && Bag.Entry.keyMatches e.2 k) =
    (treeAt uid w).any (fun e => e.1 == _root_.Dynamic_field.uidKey uid && Bag.Entry.keyMatches e.2 k) := by
  unfold treeAt treeOf
  refine (any_filter_of_imp _ isTreeKey ?_ _).trans (any_filter_of_imp _ _ ?_ _)
  · intro e he
    exact (guard_tree hK uid k e he).1
  · intro e he
    exact (guard_tree hK uid k e he).2

theorem find_tree {K β : Type} [hk : HasCode _root_.TyCode K] [DecidableEq K]
    (hK : hk.code = _root_.TyCode.essey_v4_pool__pool__TreeNoKey ∨
      hk.code = _root_.TyCode.essey_v4_pool__pool__ActiveTreeKey)
    (g : Nat × Bag.Entry _root_.TyCode → Option β) (uid : _root_.Object.UID) (k : K) (w : World) :
    w.df_entries.findSome? (fun e => if (e.1 == _root_.Dynamic_field.uidKey uid &&
      Bag.Entry.keyMatches e.2 k) = true then g e else none) =
    (treeAt uid w).findSome? (fun e => if (e.1 == _root_.Dynamic_field.uidKey uid &&
      Bag.Entry.keyMatches e.2 k) = true then g e else none) := by
  unfold treeAt treeOf
  refine (findSome_filter_of_imp _ isTreeKey ?_ _).trans (findSome_filter_of_imp _ _ ?_ _)
  · intro e he
    cases hm : (e.1 == _root_.Dynamic_field.uidKey uid && Bag.Entry.keyMatches e.2 k)
    · simp
    · rw [(guard_tree hK uid k e hm).1] at he
      cases he
  · intro e he
    cases hm : (e.1 == _root_.Dynamic_field.uidKey uid && Bag.Entry.keyMatches e.2 k)
    · simp
    · rw [(guard_tree hK uid k e hm).2] at he
      cases he

theorem tn_code : (inferInstance : HasCode _root_.TyCode TreeNoKey).code =
    _root_.TyCode.essey_v4_pool__pool__TreeNoKey := rfl

theorem at_code : (inferInstance : HasCode _root_.TyCode ActiveTreeKey).code =
    _root_.TyCode.essey_v4_pool__pool__ActiveTreeKey := rfl

/-- Every read of a `TreeNoKey` or `ActiveTreeKey` field under `uid` is read off `treeAt uid`. -/
theorem has_tree {K : Type} [hk : HasCode _root_.TyCode K] [DecidableEq K]
    (hK : hk.code = _root_.TyCode.essey_v4_pool__pool__TreeNoKey ∨
      hk.code = _root_.TyCode.essey_v4_pool__pool__ActiveTreeKey)
    (uid : _root_.Object.UID) (k : K) (w w' : World) (h : treeAt uid w' = treeAt uid w) :
    (_root_.Dynamic_field.has K uid k w').1 = (_root_.Dynamic_field.has K uid k w).1 := by
  unfold _root_.Dynamic_field.has
  simp only
  rw [any_tree hK, any_tree hK uid k w, h]

theorem value_code_tree {K : Type} [hk : HasCode _root_.TyCode K] [DecidableEq K]
    (hK : hk.code = _root_.TyCode.essey_v4_pool__pool__TreeNoKey ∨
      hk.code = _root_.TyCode.essey_v4_pool__pool__ActiveTreeKey)
    (uid : _root_.Object.UID) (k : K) (w w' : World) (h : treeAt uid w' = treeAt uid w) :
    _root_.Dynamic_field.value_code K uid k w' = _root_.Dynamic_field.value_code K uid k w := by
  unfold _root_.Dynamic_field.value_code
  rw [find_tree hK (fun e => some e.2.vc), find_tree hK (fun e => some e.2.vc) uid k w, h]

theorem hwt_tree {K V : Type} [hk : HasCode _root_.TyCode K] [hv : HasCode _root_.TyCode V] [DecidableEq K]
    (hK : hk.code = _root_.TyCode.essey_v4_pool__pool__TreeNoKey ∨
      hk.code = _root_.TyCode.essey_v4_pool__pool__ActiveTreeKey)
    (uid : _root_.Object.UID) (k : K) (w w' : World) (h : treeAt uid w' = treeAt uid w) :
    (_root_.Dynamic_field.has_with_type K V uid k w').1 = (_root_.Dynamic_field.has_with_type K V uid k w).1 := by
  unfold _root_.Dynamic_field.has_with_type
  simp only [value_code_tree hK uid k w w' h]

theorem borrow_tree {K V : Type} [hk : HasCode _root_.TyCode K] [hv : HasCode _root_.TyCode V] [DecidableEq K]
    [Inhabited V]
    (hK : hk.code = _root_.TyCode.essey_v4_pool__pool__TreeNoKey ∨
      hk.code = _root_.TyCode.essey_v4_pool__pool__ActiveTreeKey)
    (uid : _root_.Object.UID) (k : K) (w w' : World) (h : treeAt uid w' = treeAt uid w) :
    (_root_.Dynamic_field.borrow K V uid k w').1 = (_root_.Dynamic_field.borrow K V uid k w).1 := by
  unfold _root_.Dynamic_field.borrow
  simp only
  rw [find_tree hK, find_tree hK _ uid k w, h]

/-- The tree number is read off the pool's id and its own `TreeNoKey` and `ActiveTreeKey` entries. -/
theorem tree_no_at (p q : Pool t) (w w' : World) (hid : q.id = p.id) (h : treeAt p.id w' = treeAt p.id w) :
    (tree_no t q w').1 = (tree_no t p w).1 := by
  simp only [tree_no_fst, hid]
  rw [has_tree (.inl tn_code) p.id _ w w' h, borrow_tree (.inl tn_code) p.id _ w w' h]

theorem active_at (p q : Pool t) (w w' : World) (hid : q.id = p.id) (htree : q.tree = p.tree)
    (h : treeAt p.id w' = treeAt p.id w) : (active t q w').1 = (active t p w).1 := by
  simp only [active_eq, tree_no_at t p q w w' hid h, hid, htree]
  rw [borrow_tree (.inr at_code) p.id _ w w' h]

/-- The invariant: while `TreeNoKey` is filed under the pool's id it holds a `u64`, and while the tree number is
not 0 an `ActiveTreeKey` field holding a `Tree` is filed under the pool's id. -/
def ActiveTree (p : Pool t) (w : World) : Prop :=
  ((_root_.Dynamic_field.has TreeNoKey p.id { dummy_field := false } w).1 = true →
    (_root_.Dynamic_field.has_with_type TreeNoKey (BoundedNat (2^64)) p.id { dummy_field := false } w).1 = true) ∧
  (BoundedNat.eq (tree_no t p w).1 (0 : BoundedNat (2^64)) = false →
    (_root_.Dynamic_field.has_with_type ActiveTreeKey Tree p.id { dummy_field := false } w).1 = true)

theorem active_tree_at (p q : Pool t) (w w' : World) (hid : q.id = p.id) (h : treeAt p.id w' = treeAt p.id w) :
    ActiveTree t q w' ↔ ActiveTree t p w := by
  unfold ActiveTree
  rw [tree_no_at t p q w w' hid h, hid, has_tree (.inl tn_code) p.id _ w w' h,
    hwt_tree (.inl tn_code) p.id _ w w' h, hwt_tree (.inr at_code) p.id _ w w' h]

/-- The invariant is exactly "the active tree reads without abort", the hypothesis the capacity and conservation
proofs take on `active`. -/
theorem active_tree_iff (p : Pool t) (w : World) : ActiveTree t p w ↔ active.aborts t p w = .NoAbort := by
  have hfst := tree_no_fst t p w
  have hw := tree_no_world t p w
  unfold ActiveTree active.aborts tree_no.aborts
  rcases hT : tree_no t p w with ⟨n, w1⟩
  rw [hT] at hfst hw
  simp only at hfst hw
  subst hw
  simp only [_root_.Dynamic_field.borrow.aborts, tree_no.aborts.cont_0, active.aborts.cont_0]
  cases hh : (_root_.Dynamic_field.has TreeNoKey p.id { dummy_field := false } w1).1 <;>
    simp only [hh, if_true, Bool.false_eq_true, if_false] at hfst ⊢
  all_goals
    have hs : (_root_.Dynamic_field.has TreeNoKey p.id { dummy_field := false } w1).2 = w1 := rfl
    try rw [hs]
    cases hz : BoundedNat.eq n (0 : BoundedNat (2^64)) <;>
      cases ha : (_root_.Dynamic_field.has_with_type ActiveTreeKey Tree p.id { dummy_field := false } w1).1 <;>
      cases hb : (_root_.Dynamic_field.has_with_type TreeNoKey (BoundedNat (2^64)) p.id { dummy_field := false }
        w1).1 <;>
      simp

theorem keyMatches_inj {K : Type} [hk : HasCode _root_.TyCode K] [DecidableEq K] (e : Bag.Entry _root_.TyCode)
    (k1 k2 : K) (h1 : Bag.Entry.keyMatches e k1 = true) (h2 : Bag.Entry.keyMatches e k2 = true) : k1 = k2 := by
  unfold Bag.Entry.keyMatches at h1 h2
  by_cases hc : e.kc = hk.code
  · rw [dif_pos hc] at h1 h2
    simp only [beq_iff_eq] at h1 h2
    exact h1.symm.trans h2
  · rw [dif_neg hc] at h1
    cases h1

/-- After a write under `(uid, k)`, a field of the written type is filed there. -/
theorem hwt_set_same {K V : Type} [hk : HasCode _root_.TyCode K] [hv : HasCode _root_.TyCode V] [DecidableEq K]
    (uid : _root_.Object.UID) (k : K) (v : V) (w : World) :
    (_root_.Dynamic_field.has_with_type K V uid k (_root_.Dynamic_field.set K V uid k v w)).1 = true := by
  unfold _root_.Dynamic_field.has_with_type _root_.Dynamic_field.value_code _root_.Dynamic_field.set
  simp [BagFacts.keyMatches_pack]

/-- A write of a `V` under `(uid, k)` leaves every field of type `V` filed under a key of type `K` as one. -/
theorem hwt_set_keep {K V : Type} [hk : HasCode _root_.TyCode K] [hv : HasCode _root_.TyCode V] [DecidableEq K]
    (uid uid' : _root_.Object.UID) (k k' : K) (v : V) (w : World)
    (h : (_root_.Dynamic_field.has_with_type K V uid' k' w).1 = true) :
    (_root_.Dynamic_field.has_with_type K V uid' k' (_root_.Dynamic_field.set K V uid k v w)).1 = true := by
  unfold _root_.Dynamic_field.has_with_type _root_.Dynamic_field.value_code _root_.Dynamic_field.set at *
  simp only [decide_eq_true_eq] at h ⊢
  rw [List.findSome?_cons]
  dsimp only
  cases hm : (_root_.Dynamic_field.uidKey uid == _root_.Dynamic_field.uidKey uid' &&
      Bag.Entry.keyMatches ({ kc := hk.code, k := hk.proof.symm ▸ k, vc := hv.code, v := hv.proof.symm ▸ v } :
        Bag.Entry _root_.TyCode) k')
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ListFacts.findSome?_filter_not_of_removed_none]
    · exact h
    · intro r hr
      simp only [Bool.and_eq_true, beq_iff_eq] at hr
      cases hg : (r.1 == _root_.Dynamic_field.uidKey uid' && Bag.Entry.keyMatches r.2 k')
      · simp
      · exfalso
        simp only [Bool.and_eq_true, beq_iff_eq] at hg
        have hkk := keyMatches_inj r.2 k k' hr.2 hg.2
        subst hkk
        have hp := BagFacts.keyMatches_pack (U := _root_.TyCode) k v
        have he : _root_.Dynamic_field.uidKey uid = _root_.Dynamic_field.uidKey uid' := hr.1.symm.trans hg.1
        simp [he, hp] at hm
  · simp

/-- Any filter that keeps every entry a key of type `K` can match leaves a guarded read of `K` as it was. -/
theorem any_guard {K : Type} [hk : HasCode _root_.TyCode K] [DecidableEq K]
    (C : Nat × Bag.Entry _root_.TyCode → Bool) (hC : ∀ e, e.2.kc = hk.code → C e = true)
    (uid : _root_.Object.UID) (k : K) (l : List (Nat × Bag.Entry _root_.TyCode)) :
    l.any (fun e => e.1 == _root_.Dynamic_field.uidKey uid && Bag.Entry.keyMatches e.2 k) =
    (l.filter C).any (fun e => e.1 == _root_.Dynamic_field.uidKey uid && Bag.Entry.keyMatches e.2 k) := by
  apply any_filter_of_imp
  intro e he
  simp only [Bool.and_eq_true] at he
  exact hC e (keyMatches_kc _ _ he.2)

theorem find_guard {K β : Type} [hk : HasCode _root_.TyCode K] [DecidableEq K]
    (C : Nat × Bag.Entry _root_.TyCode → Bool) (hC : ∀ e, e.2.kc = hk.code → C e = true)
    (g : Nat × Bag.Entry _root_.TyCode → Option β) (uid : _root_.Object.UID) (k : K)
    (l : List (Nat × Bag.Entry _root_.TyCode)) :
    l.findSome? (fun e => if (e.1 == _root_.Dynamic_field.uidKey uid &&
      Bag.Entry.keyMatches e.2 k) = true then g e else none) =
    (l.filter C).findSome? (fun e => if (e.1 == _root_.Dynamic_field.uidKey uid &&
      Bag.Entry.keyMatches e.2 k) = true then g e else none) := by
  apply findSome_filter_of_imp
  intro e he
  cases hm : (e.1 == _root_.Dynamic_field.uidKey uid && Bag.Entry.keyMatches e.2 k)
  · simp
  · simp only [Bool.and_eq_true] at hm
    rw [hC e (keyMatches_kc _ _ hm.2)] at he
    cases he

theorem tn_guard : ∀ e : Nat × Bag.Entry _root_.TyCode,
    e.2.kc = (inferInstance : HasCode _root_.TyCode TreeNoKey).code →
    decide (e.2.kc = _root_.TyCode.essey_v4_pool__pool__TreeNoKey) = true := by
  intro e he
  simp [he, tn_code]

/-- `TreeNoKey` reads are read off the world's `TreeNoKey` entries. -/
theorem tree_no_of_treeNo (p q : Pool t) (w w' : World) (hid : q.id = p.id) (h : treeNoOf w' = treeNoOf w) :
    (tree_no t q w').1 = (tree_no t p w).1 ∧
    (_root_.Dynamic_field.has TreeNoKey q.id { dummy_field := false } w').1 =
      (_root_.Dynamic_field.has TreeNoKey p.id { dummy_field := false } w).1 ∧
    (_root_.Dynamic_field.has_with_type TreeNoKey (BoundedNat (2^64)) q.id { dummy_field := false } w').1 =
      (_root_.Dynamic_field.has_with_type TreeNoKey (BoundedNat (2^64)) p.id { dummy_field := false } w).1 := by
  unfold treeNoOf at h
  have hhas : ∀ v : World, (_root_.Dynamic_field.has TreeNoKey p.id { dummy_field := false } v).1 =
      ((v.df_entries.filter (fun e => decide (e.2.kc = _root_.TyCode.essey_v4_pool__pool__TreeNoKey))).any
        (fun e => e.1 == _root_.Dynamic_field.uidKey p.id &&
          Bag.Entry.keyMatches e.2 ({ dummy_field := false } : TreeNoKey))) := by
    intro v
    unfold _root_.Dynamic_field.has
    exact any_guard _ tn_guard p.id _ v.df_entries
  have hvc : ∀ v : World, _root_.Dynamic_field.value_code TreeNoKey p.id { dummy_field := false } v =
      (v.df_entries.filter (fun e => decide (e.2.kc = _root_.TyCode.essey_v4_pool__pool__TreeNoKey))).findSome?
        (fun e => if (e.1 == _root_.Dynamic_field.uidKey p.id &&
          Bag.Entry.keyMatches e.2 ({ dummy_field := false } : TreeNoKey)) = true then some e.2.vc else none) := by
    intro v
    unfold _root_.Dynamic_field.value_code
    exact find_guard _ tn_guard (fun e => some e.2.vc) p.id _ v.df_entries
  have hbr : ∀ v : World, (_root_.Dynamic_field.borrow TreeNoKey (BoundedNat (2^64)) p.id
      { dummy_field := false } v).1 = (((v.df_entries.filter
        (fun e => decide (e.2.kc = _root_.TyCode.essey_v4_pool__pool__TreeNoKey))).findSome? (fun e =>
          if (e.1 == _root_.Dynamic_field.uidKey p.id &&
            Bag.Entry.keyMatches e.2 ({ dummy_field := false } : TreeNoKey)) = true then
            (if hv : e.2.vc = (inferInstance : HasCode _root_.TyCode (BoundedNat (2^64))).code then
              some ((inferInstance : HasCode _root_.TyCode (BoundedNat (2^64))).proof ▸ hv ▸ e.2.v)
            else some default) else none)).getD default) := by
    intro v
    unfold _root_.Dynamic_field.borrow
    simp only
    rw [find_guard _ tn_guard]
  rw [hid]
  refine ⟨?_, ?_, ?_⟩
  · simp only [tree_no_fst]
    rw [hid, hhas, hhas, hbr, hbr, h]
  · rw [hhas, hhas, h]
  · unfold _root_.Dynamic_field.has_with_type
    simp only
    rw [hvc, hvc, h]

/-- A world change that keeps every `TreeNoKey` entry and leaves every `ActiveTreeKey` field holding a `Tree`
holding one. The note-inserting calls change the world this way. -/
def Grows (w w' : World) : Prop :=
  treeNoOf w' = treeNoOf w ∧ ∀ uid : _root_.Object.UID,
    (_root_.Dynamic_field.has_with_type ActiveTreeKey Tree uid { dummy_field := false } w).1 = true →
    (_root_.Dynamic_field.has_with_type ActiveTreeKey Tree uid { dummy_field := false } w').1 = true

theorem grows_refl (w : World) : Grows w w := ⟨rfl, fun _ h => h⟩

theorem grows_trans {w1 w2 w3 : World} (h1 : Grows w1 w2) (h2 : Grows w2 w3) : Grows w1 w3 :=
  ⟨h2.1.trans h1.1, fun uid h => h2.2 uid (h1.2 uid h)⟩

theorem grows_of_df {w w' : World} (h : w'.df_entries = w.df_entries) : Grows w w' := by
  refine ⟨?_, fun uid hu => ?_⟩
  · unfold treeNoOf
    rw [h]
  · unfold _root_.Dynamic_field.has_with_type _root_.Dynamic_field.value_code at *
    rw [h]
    exact hu

theorem treeAt_of_treeOf {w w' : World} (h : treeOf w' = treeOf w) (uid : _root_.Object.UID) :
    treeAt uid w' = treeAt uid w := by
  unfold treeAt
  rw [h]

theorem grows_of_treeOf {w w' : World} (h : treeOf w' = treeOf w) : Grows w w' := by
  refine ⟨?_, fun uid hu => ?_⟩
  · have hf : ∀ v : World, treeNoOf v = (treeOf v).filter
        (fun e => decide (e.2.kc = _root_.TyCode.essey_v4_pool__pool__TreeNoKey)) := by
      intro v
      unfold treeNoOf treeOf
      rw [filter_filter_of_imp]
      intro e he
      unfold isTreeKey
      simp only [decide_eq_true_eq] at he
      simp [he]
    rw [hf, hf, h]
  · rw [hwt_tree (.inr at_code) uid _ w w' (treeAt_of_treeOf h uid)]
    exact hu

theorem grows_set_active (uid : _root_.Object.UID) (k : ActiveTreeKey) (v : Tree) (w : World) :
    Grows w (_root_.Dynamic_field.set ActiveTreeKey Tree uid k v w) :=
  ⟨treeNoOf_set (by decide) uid k v w, fun uid' h => hwt_set_keep uid uid' k _ v w h⟩

theorem grows_emit (E : Type) [BEq E] [Inhabited E] (e : E) (w : World) : Grows w (_root_.Event.emit E e w) :=
  grows_of_df rfl

/-- A pool keeps its id and the world grows: the invariant carries over. -/
theorem active_tree_grows (a b : Pool t) (w w' : World) (hid : b.id = a.id) (hg : Grows w w')
    (h : ActiveTree t a w) : ActiveTree t b w' := by
  obtain ⟨h1, h2, h3⟩ := tree_no_of_treeNo t a b w w' hid hg.1
  unfold ActiveTree at *
  rw [h1, h2, h3, hid]
  exact ⟨h.1, fun hz => hg.2 a.id (h.2 hz)⟩

/-- What the calls that insert no note and roll no tree keep: the pool's `id` and `tree`, and every `TreeNoKey` and
`ActiveTreeKey` entry of the world. -/
def Same (a : Pool t) (w : World) (b : Pool t) (w' : World) : Prop :=
  b.id = a.id ∧ b.tree = a.tree ∧ treeOf w' = treeOf w

omit [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t] in
theorem same_world {a b : Pool t} {w : World} (hid : b.id = a.id) (htree : b.tree = a.tree) : Same t a w b w :=
  ⟨hid, htree, rfl⟩

omit [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t] in
theorem same_grows {a b : Pool t} {w w' : World} (h : Same t a w b w') : b.id = a.id ∧ Grows w w' :=
  ⟨h.1, grows_of_treeOf h.2.2⟩

theorem allow_room_same (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (cap : PoolAdminCap)
    (p : Mutation (Pool t)) (world : World) : Same t p.val world (allow_room t w cap p).val world := by
  rw [allow_room_frame]
  exact same_world t rfl rfl

theorem deny_room_same (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (cap : PoolAdminCap)
    (p : Mutation (Pool t)) (world : World) : Same t p.val world (deny_room t w cap p).val world := by
  rw [deny_room_frame]
  exact same_world t rfl rfl

theorem migrate_same (cap : PoolAdminCap) (p : Mutation (Pool t)) (world : World)
    (h : migrate.aborts t cap p = .NoAbort) : Same t p.val world (migrate t cap p).val world := by
  rw [(migrate_frame t cap p h).2]
  exact same_world t rfl rfl

theorem set_mode_same (cap : PoolAdminCap) (p : Mutation (Pool t)) (mode : BoundedNat (2^8)) (world : World)
    (h : set_mode.aborts t cap p mode = .NoAbort) : Same t p.val world (set_mode t cap p mode).val world := by
  rw [set_mode_frame t cap p mode h]
  exact same_world t rfl rfl

theorem fund_faucet_same (cap : PoolAdminCap) (p : Mutation (Pool t)) (c : _root_.Coin.Coin t) (world : World) :
    Same t p.val world (fund_faucet t cap p c world).1.val (fund_faucet t cap p c world).2 := by
  obtain ⟨h1, h2⟩ := fund_faucet_frame t cap p c world
  rw [h1, h2]
  exact same_world t rfl rfl

theorem take_faucet_same (cap : PoolAdminCap) (p : Mutation (Pool t)) (ctx : Mutation _root_.Tx_context.TxContext)
    (world : World) (h : take_faucet.aborts t cap p ctx world = .NoAbort) :
    Same t p.val world (take_faucet t cap p ctx world).2.1.val (take_faucet t cap p ctx world).2.2.2 := by
  obtain ⟨h1, h2⟩ := take_faucet_frame t cap p ctx world h
  refine ⟨by rw [h1], by rw [h1], ?_⟩
  unfold treeOf
  rw [h2]

theorem set_faucet_grant_same (cap : PoolAdminCap) (p : Mutation (Pool t)) (value : BoundedNat (2^64))
    (world : World) (h : set_faucet_grant.aborts t cap p value world = .NoAbort) :
    Same t p.val world (set_faucet_grant t cap p value world).1.val (set_faucet_grant t cap p value world).2 := by
  obtain ⟨h1, h2⟩ := set_faucet_grant_frame t cap p value world h
  rw [h1, h2]
  exact ⟨rfl, rfl, treeOf_set (by decide) (by decide) _ _ _ _⟩

theorem set_edge_fee_cfg_same (cap : PoolAdminCap) (p : Mutation (Pool t))
    (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t) (world : World)
    (h : set_edge_fee_cfg.aborts t cap p cfg world = .NoAbort) :
    Same t p.val world (set_edge_fee_cfg t cap p cfg world).1.val (set_edge_fee_cfg t cap p cfg world).2 := by
  obtain ⟨h1, h2⟩ := set_edge_fee_cfg_frame t cap p cfg world h
  rw [h1, h2]
  exact ⟨rfl, rfl, treeOf_set (by decide) (by decide) _ _ _ _⟩

theorem pin_vk_same (cap : PoolAdminCap) (p : Mutation (Pool t)) (vk : _root_.essey_v4_pool.Pool_vk.VerifyingKey)
    (world : World) (h : pin_vk.aborts t cap p vk world = .NoAbort) :
    Same t p.val world (pin_vk t cap p vk world).1.val (pin_vk t cap p vk world).2 := by
  cases h1 : BoundedNat.eq (_root_.essey_v4_pool.Pool_vk.kind vk) _root_.essey_v4_pool.Pool_vk.kind_js4
  · cases h2 : BoundedNat.eq (_root_.essey_v4_pool.Pool_vk.kind vk) _root_.essey_v4_pool.Pool_vk.kind_dep
    · rw [(pin_vk_caps t cap p vk world h h1 h2).1, pin_vk_caps_world t cap p vk world h h1 h2]
      exact ⟨rfl, rfl, treeOf_set (by decide) (by decide) _ _ _ _⟩
    · obtain ⟨e1, e2⟩ := pin_vk_dep t cap p vk world h h1 h2
      rw [e1, e2]
      exact same_world t rfl rfl
  · obtain ⟨e1, e2⟩ := pin_vk_js t cap p vk world h h1
    rw [e1, e2]
    exact same_world t rfl rfl

theorem credit_reserved_fields (p : Mutation (Pool t)) (room : _root_.Object.ID) (pairs : BoundedNat (2^64)) :
    (credit_reserved t p room pairs).val.id = p.val.id ∧ (credit_reserved t p room pairs).val.tree = p.val.tree := by
  unfold credit_reserved
  simp only []
  split <;> simp

theorem debit_reserved_fields (p : Mutation (Pool t)) (room : _root_.Object.ID) (pairs : BoundedNat (2^64)) :
    (debit_reserved t p room pairs).val.id = p.val.id ∧ (debit_reserved t p room pairs).val.tree = p.val.tree := by
  unfold debit_reserved
  by_cases hz : BoundedNat.eq pairs (0 : BoundedNat (2^64)) = true <;> simp [hz]

theorem pay_reserved (p : Mutation (Pool t)) (amount : BoundedNat (2^64)) (to : Address)
    (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address) (ge : Bool)
    (h : pay.aborts t p amount to ctx world ga ge = .NoAbort) :
    (pay t p amount to ctx world ga ge).1.val.reserved_pairs = p.val.reserved_pairs := by
  cases h0 : BoundedNat.eq amount (0 : BoundedNat (2^64))
  · have hge : BoundedNat.ge (_root_.Balance.value t p.val.balance) amount = true := by
      unfold pay.aborts at h
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      exact (ar_if h).1
    unfold pay
    simp [h0, hge, _root_.Balance.split, _root_.Transfer.public_transfer, _root_.Coin.from_balance]
  · unfold pay
    simp [h0]

theorem room_pay_relayer_same (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (fee : BoundedNat (2^64))
    (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address) (ge : Bool)
    (h : room_pay_relayer.aborts t w p x fee ctx world ga ge = .NoAbort) :
    Same t p.val world (room_pay_relayer t w p x fee ctx world ga ge).1.val
      (room_pay_relayer t w p x fee ctx world ga ge).2.2.1 ∧
    (room_pay_relayer t w p x fee ctx world ga ge).1.val.reserved_pairs = p.val.reserved_pairs := by
  unfold room_pay_relayer.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hfee, hp⟩ := ar_if h
  unfold room_pay_relayer
  simp only [hfee, ↓reduceIte]
  obtain ⟨s1, s2, s3⟩ := pay_same t _ _ _ _ _ _ _ hp
  refine ⟨⟨s1, s2, ?_⟩, pay_reserved t _ _ _ _ _ _ _ hp⟩
  unfold treeOf
  rw [s3]

theorem room_reserve_same (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (pairs : BoundedNat (2^64)) (world : World) (h : room_reserve.aborts t w p x room pairs world = .NoAbort) :
    Same t p.val world (room_reserve t w p x room pairs world).1.val (room_reserve t w p x room pairs world).2 := by
  unfold room_reserve.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  have hroom : (room_for t p.val (BoundedNat.add ((BoundedNat.convert p.val.reserved_pairs) : BoundedU128)
      ((BoundedNat.convert pairs) : BoundedU128)) (0 : BoundedNat (2^128)) true world).1 = true := (ar_if h).1
  unfold room_reserve
  simp only [room_for_world, hroom, ↓reduceIte]
  exact ⟨(credit_reserved_fields t _ _ _).1, (credit_reserved_fields t _ _ _).2, rfl⟩

theorem room_release_same (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID) (pairs : BoundedNat (2^64)) (world : World)
    (h : room_release.aborts t w p x room pairs = .NoAbort) :
    Same t p.val world (room_release t w p x room pairs).val world := by
  unfold room_release.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hge, _⟩ := ar_if h
  unfold room_release
  simp only [hge, ↓reduceIte]
  by_cases hz : BoundedNat.eq pairs (0 : BoundedNat (2^64)) = true
  · simp only [hz, ↓reduceIte]
    exact same_world t rfl rfl
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact same_world t (debit_reserved_fields t _ _ _).1 (debit_reserved_fields t _ _ _).2

/-! The note-inserting calls: what `mark_spent`, `insert_leaves`, `credit_reserved` and `debit_reserved` leave. -/

theorem mark_spent_reserved (p : Mutation (Pool t)) (root n0 n1 : BoundedNat (2^256)) (world : World) :
    (mark_spent t p root n0 n1 world).1.val.reserved_pairs = p.val.reserved_pairs := by
  unfold mark_spent
  simp

/-- The insert loop writes neither `reserved_pairs` nor any `TreeNoKey` entry, and every `ActiveTreeKey` write it
makes stores a `Tree`. -/
theorem insert_loop_keep (R : BoundedNat (2^64)) (W : World) : ∀ (k : Nat) (p : Mutation (Pool t))
    (i : BoundedNat (2^64)) (w : World) (pid : _root_.Object.ID) (n base : BoundedNat (2^64))
    (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8)))) (w0 : World),
    n.val - i.val ≤ k → n.val % 2 = 0 → i.val % 2 = 0 → p.val.reserved_pairs = R → Grows W w →
    (insert_leaves.while_0 t p i w pid n base leaves encs w0).1.val.reserved_pairs = R ∧
    Grows W (insert_leaves.while_0 t p i w pid n base leaves encs w0).2 := by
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
      simp only [hlt, if_true]
      refine ih _ _ _ _ _ _ _ _ _ ?_ hn ?_ ?_ ?_
      · rw [hadd]; omega
      · rw [hadd]; omega
      · repeat' split
        all_goals simp
      · repeat' split
        all_goals first
          | exact grows_trans hw (grows_trans (grows_set_active _ _ _ _)
              (grows_trans (grows_emit _ _ _) (grows_emit _ _ _)))
          | exact grows_trans hw (grows_trans (grows_emit _ _ _) (grows_emit _ _ _))
    · simp only [Bool.not_eq_true] at hlt
      simp [hlt, insert_leaves.while_0.after, hu, hw]

theorem insert_leaves_keep (p : Mutation (Pool t)) (leaves : List (BoundedNat (2^256)))
    (encs : List (List (BoundedNat (2^8)))) (world : World)
    (hv : BoundedNat.eq p.val.version (2 : BoundedNat (2^16)) = true)
    (hn : (_root_.MoveVector.length (BoundedNat (2^256)) leaves).val % 2 = 0) :
    (insert_leaves t p leaves encs world).1.val.id = p.val.id ∧
    (insert_leaves t p leaves encs world).1.val.reserved_pairs = p.val.reserved_pairs ∧
    Grows world (insert_leaves t p leaves encs world).2 := by
  have hid := congrArg Prod.fst (insert_leaves_vk t p leaves encs world hv hn).1
  refine ⟨hid, ?_⟩
  unfold insert_leaves
  simp only [hv, if_true]
  rw [tree_no_world]
  exact insert_loop_keep t _ _ _ p _ _ _ _ _ _ _ _ (Nat.le_refl _) hn rfl rfl (grows_refl _)

/-- L1.24, the capacity check: `room_for` compares natural numbers. With `reserved_after` below 2^65 and
`insert_pairs` below 2^64, no u128 step wraps, so the check is
`next_index + 2·reserved_after + 2·insert_pairs + keep ≤ 2^20`, with `keep = 64` for new business (`pool.move:992-996`).
Restated from an internal development branch `Proofs/PoolReserve.lean`. -/
theorem room_for_iff (p : Pool t) (ra ip : BoundedNat (2^128)) (nb : Bool) (world : World)
    (hra : ra.val < 2^65) (hip : ip.val < 2^64) :
    (room_for t p ra ip nb world).1 = true ↔
      (_root_.essey_v4_pool.Merkle_tree.next_index (active t p world).1).val + 2 * ra.val + 2 * ip.val +
        (if nb then 64 else 0) ≤ 1048576 := by
  unfold room_for
  rcases hA : active t p world with ⟨tr, w1⟩
  have hni := (_root_.essey_v4_pool.Merkle_tree.next_index tr).property
  have h2 : (2 : BoundedNat (2^128)).val = 2 := rfl
  have hc : ((BoundedNat.convert (_root_.essey_v4_pool.Merkle_tree.next_index tr)) : BoundedU128).val =
      (_root_.essey_v4_pool.Merkle_tree.next_index tr).val :=
    BoundedNat.convert_val_of_lt _ (by omega)
  have hm1 : (BoundedNat.mul (2 : BoundedNat (2^128)) ra).val = 2 * ra.val := by
    rw [bn_mul_val_of_lt _ _ (by rw [h2]; omega), h2]
  have hm2 : (BoundedNat.mul (2 : BoundedNat (2^128)) ip).val = 2 * ip.val := by
    rw [bn_mul_val_of_lt _ _ (by rw [h2]; omega), h2]
  have hk : ((BoundedNat.convert (if nb then (64 : BoundedNat (2^64)) else (0 : BoundedNat (2^64)))) :
      BoundedU128).val = if nb then 64 else 0 := by
    cases nb <;> rfl
  have hk' : (if nb then 64 else 0 : Nat) ≤ 64 := by
    cases nb <;> simp
  have hcap : ((BoundedNat.convert large_uint_u64_1048576) : BoundedU128).val = 1048576 := by
    rw [BoundedNat.convert_val_of_lt _ (by rw [large_uint_u64_1048576_val]; omega), large_uint_u64_1048576_val]
  have ha1 := bn_add_val_of_lt ((BoundedNat.convert (_root_.essey_v4_pool.Merkle_tree.next_index tr)) : BoundedU128)
    (BoundedNat.mul (2 : BoundedNat (2^128)) ra) (by rw [hc, hm1]; omega)
  have ha2 := bn_add_val_of_lt (BoundedNat.add ((BoundedNat.convert
    (_root_.essey_v4_pool.Merkle_tree.next_index tr)) : BoundedU128) (BoundedNat.mul (2 : BoundedNat (2^128)) ra))
    (BoundedNat.mul (2 : BoundedNat (2^128)) ip) (by rw [ha1, hc, hm1, hm2]; omega)
  have ha3 := bn_add_val_of_lt (BoundedNat.add (BoundedNat.add ((BoundedNat.convert
    (_root_.essey_v4_pool.Merkle_tree.next_index tr)) : BoundedU128) (BoundedNat.mul (2 : BoundedNat (2^128)) ra))
    (BoundedNat.mul (2 : BoundedNat (2^128)) ip))
    ((BoundedNat.convert (if nb then (64 : BoundedNat (2^64)) else (0 : BoundedNat (2^64)))) : BoundedU128)
    (by rw [ha2, ha1, hc, hm1, hm2, hk]; omega)
  show BoundedNat.le _ _ = true ↔ _
  rw [bn_le_iff, ha3, ha2, ha1, hc, hm1, hm2, hk, hcap]

theorem convert_u64 (x : BoundedNat (2^64)) : ((BoundedNat.convert x) : BoundedU128).val = x.val :=
  BoundedNat.convert_val_of_lt _ (by have := x.property; omega)

/-- The next index of a pool's active tree, as a natural number. -/
def nextOf (p : Pool t) (w : World) : Nat := (active t p w).1.next_index.val

/-- What `pool::next_index` returns, as a natural number. -/
theorem next_index_nextOf (p : Pool t) (w : World) : (next_index t p w).1.val = nextOf t p w := by
  rw [next_index_fst]
  rfl

/-- L1.24 for `room_spend` (`pool.move:518-533`): a call that returns passed the exit-class capacity check
`next_index + 2·reserved_pairs + 2·(leaves.length() / 2) ≤ 2^20` before it inserted, inserted `leaves.length()`
leaves into the same tree, kept `reserved_pairs` and the pool's id, and grew the world. -/
theorem room_spend_ins (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (root n0 n1 : BoundedNat (2^256))
    (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8)))) (world : World)
    (h : room_spend.aborts t w p x root n0 n1 leaves encs world = .NoAbort) :
    nextOf t p.val world + 2 * p.val.reserved_pairs.val +
      2 * ((_root_.MoveVector.length (BoundedNat (2^256)) leaves).val / 2) ≤ 1048576 ∧
    (room_spend t w p x root n0 n1 leaves encs world).1.val.id = p.val.id ∧
    Grows world (room_spend t w p x root n0 n1 leaves encs world).2 ∧
    (room_spend t w p x root n0 n1 leaves encs world).1.val.reserved_pairs = p.val.reserved_pairs ∧
    nextOf t (room_spend t w p x root n0 n1 leaves encs world).1.val
      (room_spend t w p x root n0 n1 leaves encs world).2 =
      nextOf t p.val world + (_root_.MoveVector.length (BoundedNat (2^256)) leaves).val ∧
    (_root_.MoveVector.length (BoundedNat (2^256)) leaves).val % 2 = 0 := by
  unfold room_spend.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hlo, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  obtain ⟨_, hil⟩ := ar_bind h
  have he := leaves_ok_even leaves encs hlo
  have hv := insert_leaves_version t _ _ _ _ hil
  have hlen := (_root_.MoveVector.length (BoundedNat (2^256)) leaves).property
  have hdiv : ((BoundedNat.convert (BoundedNat.div (_root_.MoveVector.length (BoundedNat (2^256)) leaves)
      (2 : BoundedNat (2^64)))) : BoundedU128).val =
      (_root_.MoveVector.length (BoundedNat (2^256)) leaves).val / 2 := by
    rw [convert_u64]
    rfl
  have hr := p.val.reserved_pairs.property
  have hcap := (room_for_iff t p.val _ _ false world (by rw [convert_u64]; omega) (by rw [hdiv]; omega)).mp hroom
  rw [convert_u64, hdiv] at hcap
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcap
  have hn : (_root_.MoveVector.length (BoundedNat (2^256)) leaves).val + 2 < 2^64 := by omega
  obtain ⟨m1, m2, m3⟩ := mark_spent_same t p root n0 n1 world
  have mr := mark_spent_reserved t p root n0 n1 world
  obtain ⟨i1, i2, i3⟩ := insert_leaves_keep t _ leaves encs _ hv he
  obtain ⟨_, t2, _⟩ := insert_leaves_tree t _ leaves encs _ hil hn he
  unfold room_spend
  simp only [room_for_world, hroom, ↓reduceIte]
  refine ⟨hcap, i1.trans m1, grows_trans (grows_of_df m3) i3, i2.trans mr, ?_, he⟩
  unfold nextOf
  rw [t2, active_df t _ _ _ _ m1 m2 m3]

theorem len_val (l : List (BoundedNat (2^256))) (k : BoundedNat (2^64))
    (h : BoundedNat.eq (_root_.MoveVector.length (BoundedNat (2^256)) l) k = true) :
    (_root_.MoveVector.length (BoundedNat (2^256)) l).val = k.val := by
  simpa [BoundedNat.eq] using h

theorem len_pair_val (i : Nat) (a b : BoundedNat (2^256)) :
    (_root_.MoveVector.length (BoundedNat (2^256))
      (_root_.MoveVector.push_back (BoundedNat (2^256))
        (_root_.MoveVector.push_back (BoundedNat (2^256))
          (@Prover.Mutation.Mutation.ofLocal AnyKey _ i (_root_.MoveVector.empty (BoundedNat (2^256)))).val a)
        b)).val = 2 := by
  simp [_root_.MoveVector.length, _root_.MoveVector.push_back, _root_.MoveVector.empty]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- `joinsplit` (`pool.move:822-865`, `transfer` kind 1, `withdraw` kind 2): a call that returns passed
`next_index + 2·reserved_pairs + 4 ≤ 2^20`, inserted four leaves, kept `reserved_pairs` and the id, and grew the
world. -/
theorem joinsplit_ins (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer_fee : BoundedNat (2^64))
    (recipient relayer : Address) (public_amount : BoundedNat (2^256)) (encs : List (List (BoundedNat (2^8))))
    (kind : BoundedNat (2^8)) (clock : _root_.Clock.Clock) (world : World)
    (h : joinsplit.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient
      relayer public_amount encs kind clock world = .NoAbort) :
    nextOf t p.val world + 2 * p.val.reserved_pairs.val + 4 ≤ 1048576 ∧
    (joinsplit t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient relayer
      public_amount encs kind clock world).1.val.id = p.val.id ∧
    Grows world (joinsplit t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient relayer
      public_amount encs kind clock world).2 ∧
    (joinsplit t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient relayer
      public_amount encs kind clock world).1.val.reserved_pairs = p.val.reserved_pairs ∧
    nextOf t (joinsplit t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient relayer
      public_amount encs kind clock world).1.val (joinsplit t p cfg proof root n0 n1 outs eph_x eph_y fee_ct
      fee_commit relayer_fee recipient relayer public_amount encs kind clock world).2 = nextOf t p.val world + 4 := by
  obtain ⟨_, _, hfee, hrel, hlen, hroom, _, _, hv, _⟩ := joinsplit_noabort t p cfg proof root n0 n1 outs eph_x
    eph_y fee_ct fee_commit relayer_fee recipient relayer public_amount encs kind clock world h
  have hnext := (joinsplit_tree t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer_fee recipient
    relayer public_amount encs kind clock world h).2
  have hlen' := len_even outs 4 (by decide) hlen
  have hr := p.val.reserved_pairs.property
  have hcap := (room_for_iff t p.val _ _ _ world (by rw [convert_u64]; omega) (by decide)).mp hroom
  rw [convert_u64] at hcap
  have h2 : (2 : BoundedNat (2^128)).val = 2 := rfl
  rw [h2] at hcap
  simp only [_root_.essey_v4_pool.Merkle_tree.next_index] at hcap
  refine ⟨by unfold nextOf; split at hcap <;> omega, ?_, ?_, ?_, hnext⟩
  all_goals
    unfold joinsplit
    simp only [hfee, hrel, hlen, hroom, ↓reduceIte, room_for_world, check_spend_world, accept_fee_world,
      ext_hash_world, verify_world]
  · exact (insert_leaves_keep t _ outs encs _ (by rw [mark_spent_version]; exact hv) hlen').1.trans
      (mark_spent_same t p root n0 n1 world).1
  · exact grows_trans (grows_of_df (mark_spent_same t p root n0 n1 world).2.2)
      (insert_leaves_keep t _ outs encs _ (by rw [mark_spent_version]; exact hv) hlen').2.2
  · exact (insert_leaves_keep t _ outs encs _ (by rw [mark_spent_version]; exact hv) hlen').2.1.trans
      (mark_spent_reserved t p root n0 n1 world)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- `joinsplit2` (`pool.move:867-910`, `transfer2`) is new business: `next_index + 2·reserved_pairs + 4 + 64 ≤
2^20`. -/
theorem joinsplit2_ins (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer : Address) (relayer_fee : BoundedNat (2^64))
    (encs : List (List (BoundedNat (2^8)))) (now_s : BoundedNat (2^64)) (cap_ct : List (BoundedNat (2^256)))
    (clock : _root_.Clock.Clock) (world : World)
    (h : joinsplit2.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      now_s cap_ct clock world = .NoAbort) :
    nextOf t p.val world + 2 * p.val.reserved_pairs.val + 4 + 64 ≤ 1048576 ∧
    (joinsplit2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s cap_ct
      clock world).1.val.id = p.val.id ∧
    Grows world (joinsplit2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      now_s cap_ct clock world).2 ∧
    (joinsplit2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s cap_ct
      clock world).1.val.reserved_pairs = p.val.reserved_pairs ∧
    nextOf t (joinsplit2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s
      cap_ct clock world).1.val (joinsplit2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer
      relayer_fee encs now_s cap_ct clock world).2 = nextOf t p.val world + 4 := by
  obtain ⟨_, hfee, hrel, hlen, hcp, _, _, _, hroom, _, _, _, hv, _⟩ := joinsplit2_noabort t p cfg proof root n0 n1
    outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s cap_ct clock world h
  have hnext := (joinsplit2_tree t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee
    encs now_s cap_ct clock world h).2
  have hlen' := len_even outs 4 (by decide) hlen
  have hr := p.val.reserved_pairs.property
  have hcap := (room_for_iff t p.val _ _ _ world (by rw [convert_u64]; omega) (by decide)).mp hroom
  rw [convert_u64] at hcap
  have h2 : (2 : BoundedNat (2^128)).val = 2 := rfl
  rw [h2] at hcap
  simp only [_root_.essey_v4_pool.Merkle_tree.next_index] at hcap
  refine ⟨by unfold nextOf; simp only [↓reduceIte] at hcap; omega, ?_, ?_, ?_, hnext⟩
  all_goals
    unfold joinsplit2
    simp only [hfee, hrel, hlen, hcp, hroom, ↓reduceIte, room_for_world, check_spend_world, accept_fee_world,
      ext_hash_world, verify_world]
  · exact (insert_leaves_keep t _ outs encs _ (by rw [mark_spent_version]; exact hv) hlen').1.trans
      (mark_spent_same t p root n0 n1 world).1
  · exact grows_trans (grows_of_df (mark_spent_same t p root n0 n1 world).2.2)
      (grows_trans (insert_leaves_keep t _ outs encs _ (by rw [mark_spent_version]; exact hv) hlen').2.2
        (grows_emit _ _ _))
  · exact (insert_leaves_keep t _ outs encs _ (by rw [mark_spent_version]; exact hv) hlen').2.1.trans
      (mark_spent_reserved t p root n0 n1 world)

/-- A `pay` that returns keeps the pool's id, `reserved_pairs`, active tree and every dynamic field. -/
theorem pay_keep (p : Mutation (Pool t)) (amount : BoundedNat (2^64)) (to : Address)
    (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address) (ge : Bool)
    (h : pay.aborts t p amount to ctx world ga ge = .NoAbort) :
    (pay t p amount to ctx world ga ge).1.val.id = p.val.id ∧
    Grows world (pay t p amount to ctx world ga ge).2.2.1 ∧
    (pay t p amount to ctx world ga ge).1.val.reserved_pairs = p.val.reserved_pairs ∧
    nextOf t (pay t p amount to ctx world ga ge).1.val (pay t p amount to ctx world ga ge).2.2.1 =
      nextOf t p.val world := by
  obtain ⟨s1, s2, s3⟩ := pay_same t p amount to ctx world ga ge h
  refine ⟨s1, grows_of_df s3, pay_reserved t p amount to ctx world ga ge h, ?_⟩
  unfold nextOf
  rw [active_df t _ _ _ _ s1 s2 s3]

theorem transfer_ins (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer : Address) (relayer_fee : BoundedNat (2^64))
    (encs : List (List (BoundedNat (2^8)))) (clock : _root_.Clock.Clock)
    (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address) (ge : Bool)
    (h : transfer.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      clock ctx world ga ge = .NoAbort) :
    nextOf t p.val world + 2 * p.val.reserved_pairs.val + 4 ≤ 1048576 ∧
    (transfer t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs clock ctx
      world ga ge).1.val.id = p.val.id ∧
    Grows world (transfer t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      clock ctx world ga ge).2.2.1 ∧
    (transfer t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs clock ctx
      world ga ge).1.val.reserved_pairs = p.val.reserved_pairs ∧
    nextOf t (transfer t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs clock
      ctx world ga ge).1.val (transfer t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer
      relayer_fee encs clock ctx world ga ge).2.2.1 = nextOf t p.val world + 4 := by
  unfold transfer.aborts at h
  obtain ⟨hjs, hp⟩ := ar_bind h
  obtain ⟨c, j1, j2, j3, j4⟩ := joinsplit_ins t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit
    relayer_fee _ relayer _ encs _ clock world hjs
  obtain ⟨q1, q2, q3, q4⟩ := pay_keep t _ _ _ _ _ _ _ hp
  unfold transfer
  exact ⟨c, q1.trans j1, grows_trans j2 q2, q3.trans j3, q4.trans j4⟩

theorem transfer2_ins (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (relayer : Address) (relayer_fee : BoundedNat (2^64))
    (encs : List (List (BoundedNat (2^8)))) (now_s : BoundedNat (2^64)) (cap_ct : List (BoundedNat (2^256)))
    (clock : _root_.Clock.Clock) (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address)
    (ge : Bool)
    (h : transfer2.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      now_s cap_ct clock ctx world ga ge = .NoAbort) :
    nextOf t p.val world + 2 * p.val.reserved_pairs.val + 4 + 64 ≤ 1048576 ∧
    (transfer2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s cap_ct
      clock ctx world ga ge).1.val.id = p.val.id ∧
    Grows world (transfer2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs
      now_s cap_ct clock ctx world ga ge).2.2.1 ∧
    (transfer2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s cap_ct
      clock ctx world ga ge).1.val.reserved_pairs = p.val.reserved_pairs ∧
    nextOf t (transfer2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit relayer relayer_fee encs now_s
      cap_ct clock ctx world ga ge).1.val (transfer2 t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit
      relayer relayer_fee encs now_s cap_ct clock ctx world ga ge).2.2.1 = nextOf t p.val world + 4 := by
  unfold transfer2.aborts at h
  obtain ⟨hjs, hp⟩ := ar_bind h
  obtain ⟨c, j1, j2, j3, j4⟩ := joinsplit2_ins t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit
    relayer relayer_fee encs now_s cap_ct clock world hjs
  obtain ⟨q1, q2, q3, q4⟩ := pay_keep t _ _ _ _ _ _ _ hp
  unfold transfer2
  exact ⟨c, q1.trans j1, grows_trans j2 q2, q3.trans j3, q4.trans j4⟩

theorem withdraw_ins (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (proof : List (BoundedNat (2^8))) (root n0 n1 : BoundedNat (2^256)) (outs : List (BoundedNat (2^256)))
    (eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (amount : BoundedNat (2^64))
    (recipient relayer : Address) (relayer_fee : BoundedNat (2^64)) (encs : List (List (BoundedNat (2^8))))
    (clock : _root_.Clock.Clock) (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (ga : Address)
    (ge : Bool)
    (h : withdraw.aborts t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient relayer
      relayer_fee encs clock ctx world ga ge = .NoAbort) :
    nextOf t p.val world + 2 * p.val.reserved_pairs.val + 4 ≤ 1048576 ∧
    (withdraw t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient relayer relayer_fee
      encs clock ctx world ga ge).1.val.id = p.val.id ∧
    Grows world (withdraw t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient relayer
      relayer_fee encs clock ctx world ga ge).2.2.1 ∧
    (withdraw t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient relayer relayer_fee
      encs clock ctx world ga ge).1.val.reserved_pairs = p.val.reserved_pairs ∧
    nextOf t (withdraw t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient relayer
      relayer_fee encs clock ctx world ga ge).1.val (withdraw t p cfg proof root n0 n1 outs eph_x eph_y fee_ct
      fee_commit amount recipient relayer relayer_fee encs clock ctx world ga ge).2.2.1 =
      nextOf t p.val world + 4 := by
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
  obtain ⟨c, j1, j2, j3, j4⟩ := joinsplit_ins t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit
    relayer_fee recipient relayer _ encs _ clock world hjs
  obtain ⟨q1, q2, q3, q4⟩ := pay_keep t _ _ _ _ _ _ _ hp1
  obtain ⟨r1, r2, r3, r4⟩ := pay_keep t _ _ _ _ _ _ _ hp2
  unfold withdraw
  simp only [assert_denom_world, hge1, hge2, ↓reduceIte]
  exact ⟨c, r1.trans (q1.trans j1), grows_trans j2 (grows_trans q2 r2), r3.trans (q3.trans j3),
    r4.trans (q4.trans j4)⟩

/-- `credit_reserved` on a call that returns raises `reserved_pairs` by `pairs` (restated from
an internal development branch `Proofs/PoolReserve.lean`). -/
theorem credit_reserved_total (p : Mutation (Pool t)) (room : _root_.Object.ID) (pairs : BoundedNat (2^64))
    (h : credit_reserved.aborts t p room pairs = .NoAbort) :
    (credit_reserved t p room pairs).val.reserved_pairs.val = p.val.reserved_pairs.val + pairs.val := by
  unfold credit_reserved.aborts at h
  simp only [_root_.Table.contains_aborts_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  cases hc : _root_.Table.contains _root_.Object.ID (BoundedNat (2^64)) p.val.room_reserved room
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, h⟩ := ar_unless h
    unfold credit_reserved.aborts.cont_0 at h
    have hadd : p.val.reserved_pairs.val + pairs.val < 2^64 := by
      simpa using (bn_add_aborts_eq_false_iff _ _).mp (ar_unless h).1
    unfold credit_reserved
    simp [hc]
    exact bn_add_val_of_lt _ _ hadd
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨_, h⟩ := ar_unless h
    obtain ⟨_, h⟩ := ar_unless h
    unfold credit_reserved.aborts.cont_0 at h
    have hadd : p.val.reserved_pairs.val + pairs.val < 2^64 := by
      simpa using (bn_add_aborts_eq_false_iff _ _).mp (ar_unless h).1
    unfold credit_reserved
    simp [hc]
    exact bn_add_val_of_lt _ _ hadd

theorem debit_reserved_total (p : Mutation (Pool t)) (room : _root_.Object.ID) (pairs : BoundedNat (2^64))
    (h : debit_reserved.aborts t p room pairs = .NoAbort) :
    (debit_reserved t p room pairs).val.reserved_pairs.val + pairs.val = p.val.reserved_pairs.val := by
  cases hz : BoundedNat.eq pairs (0 : BoundedNat (2^64))
  · unfold debit_reserved.aborts at h
    simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
    unfold debit_reserved.aborts.cont_0 at h
    obtain ⟨_, h⟩ := ar_unless h
    obtain ⟨_, h⟩ := ar_unless h
    obtain ⟨hsub2, h⟩ := ar_unless h
    simp at hsub2
    have hle2 := (bn_sub_aborts_eq_false_iff_le _ _).mp hsub2
    have h2 : (BoundedNat.sub p.val.reserved_pairs pairs).val = p.val.reserved_pairs.val - pairs.val := rfl
    unfold debit_reserved
    simp [hz]
    rw [h2]
    omega
  · have hv : pairs.val = (0 : BoundedNat (2^64)).val := by
      simpa [BoundedNat.eq] using hz
    have h0 : (0 : BoundedNat (2^64)).val = 0 := rfl
    unfold debit_reserved
    simp only [hz, ↓reduceIte]
    omega

/-- L1.24 for `room_apply` (`pool.move:539-557`): an exit-class insert of four leaves. -/
theorem room_apply_ins (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (root : BoundedNat (2^256))
    (nulls leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8)))) (world : World)
    (h : room_apply.aborts t w p x root nulls leaves encs world = .NoAbort) :
    nextOf t p.val world + 2 * p.val.reserved_pairs.val + 2 * 2 ≤ 1048576 ∧
    (room_apply t w p x root nulls leaves encs world).1.val.id = p.val.id ∧
    Grows world (room_apply t w p x root nulls leaves encs world).2 ∧
    (room_apply t w p x root nulls leaves encs world).1.val.reserved_pairs = p.val.reserved_pairs ∧
    nextOf t (room_apply t w p x root nulls leaves encs world).1.val
      (room_apply t w p x root nulls leaves encs world).2 = nextOf t p.val world + 4 := by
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
  obtain ⟨_, hil⟩ := ar_bind h
  have he := leaves_ok_even leaves encs hlo
  have hv := insert_leaves_version t _ _ _ _ hil
  have h4 := len_val leaves 4 hl4
  have hr := p.val.reserved_pairs.property
  have hcap := (room_for_iff t p.val _ _ false world (by rw [convert_u64]; omega) (by decide)).mp hroom
  have h2 : (2 : BoundedNat (2^128)).val = 2 := rfl
  rw [convert_u64, h2] at hcap
  simp only [_root_.essey_v4_pool.Merkle_tree.next_index, Bool.false_eq_true, ↓reduceIte] at hcap
  have hn : (_root_.MoveVector.length (BoundedNat (2^256)) leaves).val + 2 < 2^64 := by rw [h4]; decide
  obtain ⟨m1, m2, m3⟩ := mark_spent_same t p root (_root_.MoveVector.borrow (BoundedNat (2^256)) nulls
    (0 : BoundedNat (2^64))) (_root_.MoveVector.borrow (BoundedNat (2^256)) nulls (1 : BoundedNat (2^64))) world
  obtain ⟨i1, i2, i3⟩ := insert_leaves_keep t _ leaves encs _ hv he
  obtain ⟨_, t2, _⟩ := insert_leaves_tree t _ leaves encs _ hil hn he
  unfold room_apply
  simp only [hn2, hl4, room_for_world, hroom, ↓reduceIte]
  refine ⟨by unfold nextOf; omega, i1.trans m1, grows_trans (grows_of_df m3) i3,
    i2.trans (mark_spent_reserved t _ _ _ _ _), ?_⟩
  unfold nextOf
  rw [t2, active_df t _ _ _ _ m1 m2 m3, h4]
  rfl

/-- L1.24 for `room_lock_spend` (`pool.move:492-514`): new business with one pair reserved after the call:
`next_index + 2·(reserved_pairs + 1) + 2 + 64 ≤ 2^20` before it inserted; afterwards `reserved_pairs` is one more. -/
theorem room_lock_spend_ins (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (root n0 n1 change fee_note : BoundedNat (2^256)) (enc_change enc_fee : List (BoundedNat (2^8)))
    (world : World)
    (h : room_lock_spend.aborts t w p x room root n0 n1 change fee_note enc_change enc_fee world = .NoAbort) :
    nextOf t p.val world + 2 * (p.val.reserved_pairs.val + 1) + 2 * 1 + 64 ≤ 1048576 ∧
    (room_lock_spend t w p x room root n0 n1 change fee_note enc_change enc_fee world).1.val.id = p.val.id ∧
    Grows world (room_lock_spend t w p x room root n0 n1 change fee_note enc_change enc_fee world).2 ∧
    (room_lock_spend t w p x room root n0 n1 change fee_note enc_change enc_fee world).1.val.reserved_pairs.val =
      p.val.reserved_pairs.val + 1 ∧
    nextOf t (room_lock_spend t w p x room root n0 n1 change fee_note enc_change enc_fee world).1.val
      (room_lock_spend t w p x room root n0 n1 change fee_note enc_change enc_fee world).2 =
      nextOf t p.val world + 2 := by
  unfold room_lock_spend.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hlo, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hil, hcr⟩ := ar_bind h
  have he := leaves_ok_even _ _ hlo
  have hv := insert_leaves_version t _ _ _ _ hil
  have hr := p.val.reserved_pairs.property
  have h1 : (1 : BoundedNat (2^128)).val = 1 := rfl
  have hra : (BoundedNat.add ((BoundedNat.convert p.val.reserved_pairs) : BoundedU128)
      (1 : BoundedNat (2^128))).val = p.val.reserved_pairs.val + 1 := by
    rw [bn_add_val_of_lt _ _ (by rw [convert_u64, h1]; omega), convert_u64, h1]
  have hcap := (room_for_iff t p.val _ _ true world (by rw [hra]; omega) (by decide)).mp hroom
  rw [hra, h1] at hcap
  simp only [_root_.essey_v4_pool.Merkle_tree.next_index, ↓reduceIte] at hcap
  obtain ⟨m1, m2, m3⟩ := mark_spent_same t p root n0 n1 world
  obtain ⟨i1, i2, i3⟩ := insert_leaves_keep t _ _ _ _ hv he
  obtain ⟨_, t2, _⟩ := insert_leaves_tree t _ _ _ _ hil (len_pair _ _ _) he
  have hc := credit_reserved_total t _ room _ hcr
  obtain ⟨c1, c2⟩ := credit_reserved_fields t (insert_leaves t (mark_spent t p root n0 n1 world).1
    _ _ (mark_spent t p root n0 n1 world).2).1 room (1 : BoundedNat (2^64))
  unfold room_lock_spend
  simp only [room_for_world, hroom, ↓reduceIte]
  refine ⟨by unfold nextOf; omega, c1.trans (i1.trans m1), grows_trans (grows_of_df m3) i3, ?_, ?_⟩
  · rw [hc, i2, mark_spent_reserved]
    rfl
  · unfold nextOf
    rw [active_df t _ _ _ _ c1 c2 rfl, t2, active_df t _ _ _ _ m1 m2 m3, len_pair_val]

/-- L1.24 for `room_insert` (`pool.move:561-579`): an exit-class insert that consumes `from_reserved` of the room's
reservation: `next_index + 2·(reserved_pairs − from_reserved) + 2·(leaves.length() / 2) ≤ 2^20` before it inserted;
afterwards `reserved_pairs` is `from_reserved` less. -/
theorem room_insert_ins (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8)))) (from_reserved : BoundedNat (2^64))
    (world : World) (h : room_insert.aborts t w p x room leaves encs from_reserved world = .NoAbort) :
    from_reserved.val ≤ p.val.reserved_pairs.val ∧
    nextOf t p.val world + 2 * (p.val.reserved_pairs.val - from_reserved.val) +
      2 * ((_root_.MoveVector.length (BoundedNat (2^256)) leaves).val / 2) ≤ 1048576 ∧
    (room_insert t w p x room leaves encs from_reserved world).1.val.id = p.val.id ∧
    Grows world (room_insert t w p x room leaves encs from_reserved world).2 ∧
    (room_insert t w p x room leaves encs from_reserved world).1.val.reserved_pairs.val + from_reserved.val =
      p.val.reserved_pairs.val ∧
    nextOf t (room_insert t w p x room leaves encs from_reserved world).1.val
      (room_insert t w p x room leaves encs from_reserved world).2 =
      nextOf t p.val world + (_root_.MoveVector.length (BoundedNat (2^256)) leaves).val ∧
    (_root_.MoveVector.length (BoundedNat (2^256)) leaves).val % 2 = 0 := by
  unfold room_insert.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hlo, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hres, h⟩ := ar_if h
  obtain ⟨hsub, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, h⟩ := ar_if h
  obtain ⟨hil, hdb⟩ := ar_bind h
  have he := leaves_ok_even leaves encs hlo
  have hv := insert_leaves_version t _ _ _ _ hil
  have hle := (bn_sub_aborts_eq_false_iff_le _ _).mp hsub
  rw [convert_u64, convert_u64] at hle
  have hr := p.val.reserved_pairs.property
  have hlen := (_root_.MoveVector.length (BoundedNat (2^256)) leaves).property
  have hsv : (BoundedNat.sub ((BoundedNat.convert p.val.reserved_pairs) : BoundedU128)
      ((BoundedNat.convert from_reserved) : BoundedU128)).val = p.val.reserved_pairs.val - from_reserved.val := by
    show (((BoundedNat.convert p.val.reserved_pairs) : BoundedU128).val -
      ((BoundedNat.convert from_reserved) : BoundedU128).val) = _
    rw [convert_u64, convert_u64]
  have hdiv : ((BoundedNat.convert (BoundedNat.div (_root_.MoveVector.length (BoundedNat (2^256)) leaves)
      (2 : BoundedNat (2^64)))) : BoundedU128).val =
      (_root_.MoveVector.length (BoundedNat (2^256)) leaves).val / 2 := by
    rw [convert_u64]
    rfl
  have hcap := (room_for_iff t p.val _ _ false world (by rw [hsv]; omega) (by rw [hdiv]; omega)).mp hroom
  rw [hsv, hdiv] at hcap
  simp only [_root_.essey_v4_pool.Merkle_tree.next_index, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcap
  have hn : (_root_.MoveVector.length (BoundedNat (2^256)) leaves).val + 2 < 2^64 := by omega
  obtain ⟨i1, i2, i3⟩ := insert_leaves_keep t _ leaves encs _ hv he
  obtain ⟨_, t2, _⟩ := insert_leaves_tree t _ leaves encs _ hil hn he
  have hd := debit_reserved_total t _ room _ hdb
  obtain ⟨d1, d2⟩ := debit_reserved_fields t (insert_leaves t p leaves encs world).1 room from_reserved
  unfold room_insert
  simp only [hres, room_for_world, hroom, ↓reduceIte]
  refine ⟨hle, by unfold nextOf; omega, d1.trans i1, i3, ?_, ?_, he⟩
  · rw [hd, i2]
  · unfold nextOf
    rw [active_df t _ _ _ _ d1 d2 rfl, t2]

/-- L1.24 for `room_heartbeat` (`pool.move:583-599`): an exit-class insert of one pair that leaves
`reserved_pairs` as it was: `next_index + 2·reserved_pairs + 2 ≤ 2^20` before it inserted. -/
theorem room_heartbeat_ins (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8)))) (world : World)
    (h : room_heartbeat.aborts t w p x room leaves encs world = .NoAbort) :
    nextOf t p.val world + 2 * p.val.reserved_pairs.val + 2 * 1 ≤ 1048576 ∧
    (room_heartbeat t w p x room leaves encs world).1.val.id = p.val.id ∧
    Grows world (room_heartbeat t w p x room leaves encs world).2 ∧
    (room_heartbeat t w p x room leaves encs world).1.val.reserved_pairs.val = p.val.reserved_pairs.val ∧
    nextOf t (room_heartbeat t w p x room leaves encs world).1.val
      (room_heartbeat t w p x room leaves encs world).2 = nextOf t p.val world + 2 := by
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
  obtain ⟨hdb, h⟩ := ar_bind h
  obtain ⟨hil, hcr⟩ := ar_bind h
  have he := leaves_ok_even leaves encs hlo
  have hv := insert_leaves_version t _ _ _ _ hil
  have h2 := len_val leaves 2 hl2
  have hr := p.val.reserved_pairs.property
  have h1 : (1 : BoundedNat (2^128)).val = 1 := rfl
  have hcap := (room_for_iff t p.val _ _ false world (by rw [convert_u64]; omega) (by decide)).mp hroom
  rw [convert_u64, h1] at hcap
  simp only [_root_.essey_v4_pool.Merkle_tree.next_index, Bool.false_eq_true, ↓reduceIte] at hcap
  have hn : (_root_.MoveVector.length (BoundedNat (2^256)) leaves).val + 2 < 2^64 := by rw [h2]; decide
  have hd := debit_reserved_total t p room _ hdb
  obtain ⟨d1, d2⟩ := debit_reserved_fields t p room (1 : BoundedNat (2^64))
  obtain ⟨i1, i2, i3⟩ := insert_leaves_keep t _ leaves encs _ hv he
  obtain ⟨_, t2, _⟩ := insert_leaves_tree t _ leaves encs _ hil hn he
  have hc := credit_reserved_total t _ room _ hcr
  obtain ⟨c1, c2⟩ := credit_reserved_fields t (insert_leaves t (debit_reserved t p room 1) leaves encs world).1
    room (1 : BoundedNat (2^64))
  unfold room_heartbeat
  simp only [hl2, hge, room_for_world, hroom, ↓reduceIte]
  refine ⟨by unfold nextOf; omega, c1.trans (i1.trans d1), i3, ?_, ?_⟩
  · rw [hc, i2]
    have h1' : (1 : BoundedNat (2^64)).val = 1 := rfl
    omega
  · unfold nextOf
    rw [active_df t _ _ _ _ c1 c2 rfl, t2, active_df t _ _ _ _ d1 d2 rfl, h2]
    rfl

/-- L1.24 for `room_reserve` (`pool.move:608-614`): new business that inserts nothing: `next_index +
2·(reserved_pairs + pairs) + 64 ≤ 2^20` before the call; afterwards `reserved_pairs` is `pairs` more. -/
theorem room_reserve_cap (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (pairs : BoundedNat (2^64)) (world : World) (h : room_reserve.aborts t w p x room pairs world = .NoAbort) :
    nextOf t p.val world + 2 * (p.val.reserved_pairs.val + pairs.val) + 2 * 0 + 64 ≤ 1048576 ∧
    (room_reserve t w p x room pairs world).1.val.reserved_pairs.val = p.val.reserved_pairs.val + pairs.val := by
  unfold room_reserve.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_unless h
  obtain ⟨_, h⟩ := ar_bind h
  have hroom : (room_for t p.val (BoundedNat.add ((BoundedNat.convert p.val.reserved_pairs) : BoundedU128)
      ((BoundedNat.convert pairs) : BoundedU128)) (0 : BoundedNat (2^128)) true world).1 = true := (ar_if h).1
  have hcr : credit_reserved.aborts t p room pairs = .NoAbort := (ar_if h).2
  have hr := p.val.reserved_pairs.property
  have hp := pairs.property
  have hra : (BoundedNat.add ((BoundedNat.convert p.val.reserved_pairs) : BoundedU128)
      ((BoundedNat.convert pairs) : BoundedU128)).val = p.val.reserved_pairs.val + pairs.val := by
    rw [bn_add_val_of_lt _ _ (by rw [convert_u64, convert_u64]; omega), convert_u64, convert_u64]
  have hcap := (room_for_iff t p.val _ _ true world (by rw [hra]; omega) (by decide)).mp hroom
  have h0 : (0 : BoundedNat (2^128)).val = 0 := rfl
  rw [hra, h0] at hcap
  simp only [_root_.essey_v4_pool.Merkle_tree.next_index, ↓reduceIte] at hcap
  refine ⟨by unfold nextOf; omega, ?_⟩
  unfold room_reserve
  simp only [room_for_world, hroom, ↓reduceIte]
  exact credit_reserved_total t p room pairs hcr

/-- `room_release` (`pool.move:616-624`) lowers `reserved_pairs` by `pairs`. -/
theorem room_release_total (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w]
    (p : Mutation (Pool t)) (x : w) (room : _root_.Object.ID)
    (pairs : BoundedNat (2^64)) (h : room_release.aborts t w p x room pairs = .NoAbort) :
    (room_release t w p x room pairs).val.reserved_pairs.val + pairs.val = p.val.reserved_pairs.val := by
  unfold room_release.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨hge, h⟩ := ar_if h
  unfold room_release
  simp only [hge, ↓reduceIte]
  cases hz : BoundedNat.eq pairs (0 : BoundedNat (2^64))
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact debit_reserved_total t p room pairs h
  · have hv : pairs.val = (0 : BoundedNat (2^64)).val := by
      simpa [BoundedNat.eq] using hz
    have h0 : (0 : BoundedNat (2^64)).val = 0 := rfl
    simp only [↓reduceIte]
    omega

/-- The world `roll_tree` leaves: a `u64` under `TreeNoKey`, then a fresh `Tree` added under `ActiveTreeKey` and an
event. The invariant holds there whatever came before. -/
theorem active_tree_rolled (q : Pool t) (v : World) (tr : Tree) (E : Type) [BEq E] [Inhabited E] (e : E)
    (hTN : (_root_.Dynamic_field.has_with_type TreeNoKey (BoundedNat (2^64)) q.id { dummy_field := false } v).1 =
      true) :
    ActiveTree t q (_root_.Event.emit E e
      (_root_.Dynamic_field.set ActiveTreeKey Tree q.id { dummy_field := false } tr v)) := by
  have hg := grows_trans (grows_set_active q.id { dummy_field := false } tr v) (grows_emit E e _)
  obtain ⟨_, _, h3⟩ := tree_no_of_treeNo t q q v _ rfl hg.1
  refine ⟨fun _ => by rw [h3]; exact hTN, fun _ => ?_⟩
  have hd : (_root_.Event.emit E e (_root_.Dynamic_field.set ActiveTreeKey Tree q.id { dummy_field := false } tr
      v)).df_entries = (_root_.Dynamic_field.set ActiveTreeKey Tree q.id { dummy_field := false } tr v).df_entries :=
    rfl
  unfold _root_.Dynamic_field.has_with_type _root_.Dynamic_field.value_code
  rw [hd]
  exact hwt_set_same q.id _ tr v

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- `roll_tree` (`pool.move:636-648`), the one writer of `ActiveTreeKey`'s presence: a call that returns leaves the
invariant holding, with no assumption on the state before. -/
theorem roll_tree_active (p : Mutation (Pool t)) (world : World) (h : roll_tree.aborts t p world = .NoAbort) :
    ActiveTree t (roll_tree t p world).1.val (roll_tree t p world).2 := by
  unfold roll_tree.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, _⟩ := ar_if h
  unfold roll_tree
  simp only [room_for_world, hroom, ↓reduceIte]
  repeat' split
  all_goals simp only [Prover.Mutation.Mutation.val_set, Prover.Mutation.Mutation.val_borrowField,
    merkle_new_world, tree_no_world, _root_.Dynamic_field.add_eq_set]
  all_goals exact active_tree_rolled t _ _ _ _ _ (hwt_set_same _ _ _ _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- `deposit` (`pool.move:335-368`) is new business of one pair: `next_index + 2·reserved_pairs + 2 + 64 ≤ 2^20`. -/
theorem deposit_ins (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (coin : _root_.Coin.Coin t) (proof : List (BoundedNat (2^8)))
    (note fee_note eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (enc_note enc_fee : List (BoundedNat (2^8)))
    (clock : _root_.Clock.Clock) (ctx : Mutation _root_.Tx_context.TxContext) (world : World)
    (h : deposit.aborts t p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock ctx
      world = .NoAbort) :
    nextOf t p.val world + 2 * p.val.reserved_pairs.val + 2 * 1 + 64 ≤ 1048576 ∧
    (deposit t p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock ctx
      world).1.val.id = p.val.id ∧
    Grows world (deposit t p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock ctx
      world).2.2 ∧
    (deposit t p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock ctx
      world).1.val.reserved_pairs = p.val.reserved_pairs ∧
    nextOf t (deposit t p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock ctx
      world).1.val (deposit t p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock ctx
      world).2.2 = nextOf t p.val world + 2 := by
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
  have hr := p.val.reserved_pairs.property
  have h1 : (1 : BoundedNat (2^128)).val = 1 := rfl
  have hcap := (room_for_iff t p.val _ _ true world (by rw [convert_u64]; omega) (by decide)).mp hroom
  rw [convert_u64, h1] at hcap
  simp only [_root_.essey_v4_pool.Merkle_tree.next_index, ↓reduceIte] at hcap
  refine ⟨by unfold nextOf; omega, ?_, ?_, ?_, ?_⟩
  all_goals
    unfold deposit
    simp only [assert_denom_world, room_for_world, hroom, ↓reduceIte]
  · refine (insert_leaves_keep t _ _ _ _ ?_ (len_pair_even _ _ _)).1.trans ?_
    · simpa using hv
    · simp
  · refine grows_trans (grows_of_df ?_) (insert_leaves_keep t _ _ _ _ ?_ (len_pair_even _ _ _)).2.2
    · simp [verify_world, accept_fee_world, _root_.Coin.into_balance]
    · simpa using hv
  · refine (insert_leaves_keep t _ _ _ _ ?_ (len_pair_even _ _ _)).2.1.trans ?_
    · simpa using hv
    · simp
  · unfold nextOf
    rw [(insert_leaves_tree t _ _ _ _ ?_ (len_pair _ _ _) (len_pair_even _ _ _)).2.1, len_pair_val]
    · rw [active_df t p.val _ world _ (by simp) (by simp) (by simp [verify_world, accept_fee_world, _root_.Coin.into_balance])]
    · simpa [verify_world, accept_fee_world, _root_.Coin.into_balance] using h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- `faucet_grant` (`pool.move:370-402`) is new business of one pair: `next_index + 2·reserved_pairs + 2 + 64 ≤
2^20`. -/
theorem faucet_grant_ins (p : Mutation (Pool t)) (cap : FaucetCap)
    (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t) (proof : List (BoundedNat (2^8)))
    (note fee_note eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (enc_note enc_fee : List (BoundedNat (2^8)))
    (clock : _root_.Clock.Clock) (world : World)
    (h : faucet_grant.aborts t p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock
      world = .NoAbort) :
    nextOf t p.val world + 2 * p.val.reserved_pairs.val + 2 * 1 + 64 ≤ 1048576 ∧
    (faucet_grant t p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock
      world).1.val.id = p.val.id ∧
    Grows world (faucet_grant t p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock
      world).2 ∧
    (faucet_grant t p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock
      world).1.val.reserved_pairs = p.val.reserved_pairs ∧
    nextOf t (faucet_grant t p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock
      world).1.val (faucet_grant t p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock
      world).2 = nextOf t p.val world + 2 := by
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
  have hr := p.val.reserved_pairs.property
  have h1 : (1 : BoundedNat (2^128)).val = 1 := rfl
  have hcap := (room_for_iff t p.val _ _ true world (by rw [convert_u64]; omega) (by decide)).mp hroom
  rw [convert_u64, h1] at hcap
  simp only [_root_.essey_v4_pool.Merkle_tree.next_index, ↓reduceIte] at hcap
  refine ⟨by unfold nextOf; omega, ?_, ?_, ?_, ?_⟩
  all_goals
    unfold faucet_grant
    simp only [faucet_grant_value_world, room_for_world, hge, hroom, ↓reduceIte]
  · refine (insert_leaves_keep t _ _ _ _ ?_ (len_pair_even _ _ _)).1.trans ?_
    · simpa using hv
    · simp
  · refine grows_trans (grows_of_df ?_) (insert_leaves_keep t _ _ _ _ ?_ (len_pair_even _ _ _)).2.2
    · simp [verify_world, accept_fee_world]
    · simpa using hv
  · refine (insert_leaves_keep t _ _ _ _ ?_ (len_pair_even _ _ _)).2.1.trans ?_
    · simpa using hv
    · simp
  · unfold nextOf
    rw [(insert_leaves_tree t _ _ _ _ ?_ (len_pair _ _ _) (len_pair_even _ _ _)).2.1, len_pair_val]
    · rw [active_df t p.val _ world _ (by simp) (by simp) (by simp [verify_world, accept_fee_world])]
    · simpa [verify_world, accept_fee_world] using h

theorem active_tree_same {a b : Pool t} {w w' : World} (h : Same t a w b w') (ha : ActiveTree t a w) :
    ActiveTree t b w' :=
  (active_tree_at t a b w w' h.1 (treeAt_of_treeOf h.2.2 a.id)).mpr ha

/-- The invariant, one call: every function of `pool.move` that takes `&mut Pool` and returns keeps it; `roll_tree`
establishes it whatever held before. -/
theorem step_active_tree {a b : Pool t} {w w' : World} (h : Step t a w b w') (ha : ActiveTree t a w) :
    ActiveTree t b w' := by
  cases h
  · exact active_tree_same t (allow_room_same t _ _ _ _) ha
  · exact active_tree_same t (deny_room_same t _ _ _ _) ha
  · exact active_tree_same t (migrate_same t _ _ _ (by assumption)) ha
  · exact active_tree_same t (set_faucet_grant_same t _ _ _ _ (by assumption)) ha
  · exact active_tree_same t (set_edge_fee_cfg_same t _ _ _ _ (by assumption)) ha
  · exact active_tree_same t (set_mode_same t _ _ _ _ (by assumption)) ha
  · exact active_tree_same t (fund_faucet_same t _ _ _ _) ha
  · exact active_tree_same t (take_faucet_same t _ _ _ _ (by assumption)) ha
  · exact active_tree_same t (pin_vk_same t _ _ _ _ (by assumption)) ha
  · obtain ⟨_, i1, i2, _, _⟩ := deposit_ins t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)
    exact active_tree_grows t _ _ _ _ i1 i2 ha
  · obtain ⟨_, i1, i2, _, _⟩ := faucet_grant_ins t _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)
    exact active_tree_grows t _ _ _ _ i1 i2 ha
  · obtain ⟨_, i1, i2, _, _⟩ := transfer_ins t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)
    exact active_tree_grows t _ _ _ _ i1 i2 ha
  · obtain ⟨_, i1, i2, _, _⟩ := transfer2_ins t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)
    exact active_tree_grows t _ _ _ _ i1 i2 ha
  · obtain ⟨_, i1, i2, _, _⟩ := withdraw_ins t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)
    exact active_tree_grows t _ _ _ _ i1 i2 ha
  · obtain ⟨_, i1, i2, _, _⟩ := room_lock_spend_ins t _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)
    exact active_tree_grows t _ _ _ _ i1 i2 ha
  · obtain ⟨_, i1, i2, _, _⟩ := room_spend_ins t _ _ _ _ _ _ _ _ _ (by assumption)
    exact active_tree_grows t _ _ _ _ i1 i2 ha
  · obtain ⟨_, i1, i2, _, _⟩ := room_apply_ins t _ _ _ _ _ _ _ _ (by assumption)
    exact active_tree_grows t _ _ _ _ i1 i2 ha
  · obtain ⟨_, _, i1, i2, _, _⟩ := room_insert_ins t _ _ _ _ _ _ _ _ (by assumption)
    exact active_tree_grows t _ _ _ _ i1 i2 ha
  · obtain ⟨_, i1, i2, _, _⟩ := room_heartbeat_ins t _ _ _ _ _ _ _ (by assumption)
    exact active_tree_grows t _ _ _ _ i1 i2 ha
  · exact active_tree_same t (room_reserve_same t _ _ _ _ _ _ (by assumption)) ha
  · exact active_tree_same t (room_release_same t _ _ _ _ _ _ (by assumption)) ha
  · exact active_tree_same t (room_pay_relayer_same t _ _ _ _ _ _ _ _ (by assumption)).1 ha
  · exact roll_tree_active t _ _ (by assumption)

/-- What a change made outside `pool.move` is assumed to leave alone: the `TreeNoKey` and `ActiveTreeKey` entries
filed under pool `b`'s id. The rest of the world may change in any way. The assumption rests on Move, not on a Lean
proof: `TreeNoKey` and `ActiveTreeKey` are declared in `pool.move` (`pool.move:135`, `pool.move:137`), so only
`pool.move` can build a key value to read or write those fields, and a field under the pool's id is reached through
`&mut UID`, which only `pool.move` can take from a `Pool` (its fields are private). In the model a field is filed
under the low bits of the parent id (`Dynamic_field.uidKey`); a second object whose id shares them is excluded by this
assumption too. -/
def TreeFrame (b : Pool t) (w1 w2 : World) : Prop := treeAt b.id w2 = treeAt b.id w1

/-- Any finite sequence of steps on one pool, with any change to the world between them that satisfies
`TreeFrame`. -/
inductive TreeSteps : Pool t → World → Pool t → World → Prop
  | refl (a : Pool t) (w : World) : TreeSteps a w a w
  | tail {a b c : Pool t} {w w1 w2 : World} : TreeSteps a w b w1 → Step t b w1 c w2 → TreeSteps a w c w2
  | outside {a b : Pool t} {w w1 w2 : World} : TreeSteps a w b w1 → TreeFrame t b w1 w2 → TreeSteps a w b w2

theorem tree_steps {a b : Pool t} {w w' : World} (h : TreeSteps t a w b w') : Steps t a w b w' := by
  induction h with
  | refl => exact Steps.refl _ _
  | tail _ hstep ih => exact Steps.tail ih hstep
  | outside _ _ ih => exact Steps.outside _ ih

/-- The active-tree invariant over call sequences: from a state where it holds, it holds after any sequence of
calls whose outside changes satisfy `TreeFrame`. -/
theorem steps_active_tree {a b : Pool t} {w w' : World} (h : TreeSteps t a w b w') (ha : ActiveTree t a w) :
    ActiveTree t b w' := by
  induction h with
  | refl => exact ha
  | tail _ hstep ih => exact step_active_tree t hstep (ih ha)
  | outside _ hf ih =>
    unfold TreeFrame at hf
    exact (active_tree_at t _ _ _ _ rfl hf).mpr (ih ha)

/-- A pool as `create` (`pool.move:205-228`) leaves it has no `TreeNoKey` field: the invariant holds there. That
`create` adds only `DenomsKey` is read off the Move source; `create` is not in the generated model. -/
theorem active_tree_fresh (p : Pool t) (w : World)
    (hno : (_root_.Dynamic_field.has TreeNoKey p.id { dummy_field := false } w).1 = false) : ActiveTree t p w := by
  have hz : (tree_no t p w).1 = 0 := by
    rw [tree_no_fst, hno]
    rfl
  unfold ActiveTree
  refine ⟨fun h => (by rw [hno] at h; cases h), fun h => ?_⟩
  rw [hz] at h
  cases h

/-- What the loan-math and conservation proofs assume as "the active tree reads without abort", discharged: after
any sequence of calls from a fresh pool, with outside changes satisfying `TreeFrame`, `active` does not abort. -/
theorem steps_active_reads {a b : Pool t} {w w' : World} (h : TreeSteps t a w b w')
    (hno : (_root_.Dynamic_field.has TreeNoKey a.id { dummy_field := false } w).1 = false) :
    active.aborts t b w' = .NoAbort :=
  (active_tree_iff t b w').mp (steps_active_tree t h (active_tree_fresh t a w hno))

/-! The capacity bound (L1.24) after every insertion. -/

/-- The bound: the active tree's next index plus two leaves per reserved pair fits the tree's 2^20 leaves. -/
def Cap (p : Pool t) (w : World) : Prop := nextOf t p w + 2 * p.reserved_pairs.val ≤ 1048576

/-- One call that returns, of the ten functions of `pool.move` that insert notes (`insert_leaves`,
`pool.move:1014-1026`, is reached from these and from no other public function). The constructors are those of
`Step` that insert. -/
inductive Inserts : Pool t → World → Pool t → World → Prop
  | deposit (p : Mutation (Pool t)) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t) (coin : _root_.Coin.Coin t)
      (proof : List (BoundedNat (2^8)))
      (note fee_note eph_x eph_y fee_ct fee_commit : BoundedNat (2^256)) (enc_note enc_fee : List (BoundedNat (2^8)))
      (clock : _root_.Clock.Clock) (ctx : Mutation _root_.Tx_context.TxContext) (world : World)
      (h : deposit.aborts t p cfg coin proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock ctx
          world = .NoAbort) :
      Inserts p.val world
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
      Inserts p.val world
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
      Inserts p.val world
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
      Inserts p.val world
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
      Inserts p.val world
        (withdraw t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient relayer relayer_fee
          encs clock ctx world ga ge).1.val
        (withdraw t p cfg proof root n0 n1 outs eph_x eph_y fee_ct fee_commit amount recipient relayer relayer_fee
          encs clock ctx world ga ge).2.2.1
  | room_lock_spend (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (p : Mutation (Pool t)) (x : w)
      (room : _root_.Object.ID) (root n0 n1 change fee_note : BoundedNat (2^256))
      (enc_change enc_fee : List (BoundedNat (2^8))) (world : World)
      (h : room_lock_spend.aborts t w p x room root n0 n1 change fee_note enc_change enc_fee world = .NoAbort) :
      Inserts p.val world (room_lock_spend t w p x room root n0 n1 change fee_note enc_change enc_fee world).1.val
        (room_lock_spend t w p x room root n0 n1 change fee_note enc_change enc_fee world).2
  | room_spend (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (p : Mutation (Pool t)) (x : w)
      (root n0 n1 : BoundedNat (2^256)) (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8))))
        (world : World)
      (h : room_spend.aborts t w p x root n0 n1 leaves encs world = .NoAbort) :
      Inserts p.val world (room_spend t w p x root n0 n1 leaves encs world).1.val
        (room_spend t w p x root n0 n1 leaves encs world).2
  | room_apply (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (p : Mutation (Pool t)) (x : w)
      (root : BoundedNat (2^256)) (nulls : List (BoundedNat (2^256))) (leaves : List (BoundedNat (2^256)))
        (encs : List (List (BoundedNat (2^8)))) (world : World)
      (h : room_apply.aborts t w p x root nulls leaves encs world = .NoAbort) :
      Inserts p.val world (room_apply t w p x root nulls leaves encs world).1.val
        (room_apply t w p x root nulls leaves encs world).2
  | room_insert (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (p : Mutation (Pool t)) (x : w)
      (room : _root_.Object.ID) (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8))))
        (from_reserved : BoundedNat (2^64)) (world : World)
      (h : room_insert.aborts t w p x room leaves encs from_reserved world = .NoAbort) :
      Inserts p.val world (room_insert t w p x room leaves encs from_reserved world).1.val
        (room_insert t w p x room leaves encs from_reserved world).2
  | room_heartbeat (w : Type) [DecidableEq w] [Inhabited w] [HasCode _root_.TyCode w] (p : Mutation (Pool t)) (x : w)
      (room : _root_.Object.ID) (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8))))
        (world : World)
      (h : room_heartbeat.aborts t w p x room leaves encs world = .NoAbort) :
      Inserts p.val world (room_heartbeat t w p x room leaves encs world).1.val
        (room_heartbeat t w p x room leaves encs world).2

theorem inserts_step {a b : Pool t} {w w' : World} (h : Inserts t a w b w') : Step t a w b w' := by
  cases h
  · exact Step.deposit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)
  · exact Step.faucet_grant _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)
  · exact Step.transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)
  · exact Step.transfer2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)
  · exact Step.withdraw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)
  · exact Step.room_lock_spend _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)
  · exact Step.room_spend _ _ _ _ _ _ _ _ _ (by assumption)
  · exact Step.room_apply _ _ _ _ _ _ _ _ (by assumption)
  · exact Step.room_insert _ _ _ _ _ _ _ _ (by assumption)
  · exact Step.room_heartbeat _ _ _ _ _ _ _ (by assumption)

/-- L1.24 after every insertion: a note-inserting call that returns leaves
`next_index + 2·reserved_pairs ≤ 2^20`, from any state. Each call's own capacity check (`room_for`,
`pool.move:992-996`) bounds what it inserts plus what stays reserved after it. -/
theorem inserts_cap {a b : Pool t} {w w' : World} (h : Inserts t a w b w') : Cap t b w' := by
  unfold Cap
  cases h
  · obtain ⟨c, _, _, r, n⟩ := deposit_ins t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)
    rw [n, r]
    omega
  · obtain ⟨c, _, _, r, n⟩ := faucet_grant_ins t _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)
    rw [n, r]
    omega
  · obtain ⟨c, _, _, r, n⟩ := transfer_ins t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)
    rw [n, r]
    omega
  · obtain ⟨c, _, _, r, n⟩ := transfer2_ins t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)
    rw [n, r]
    omega
  · obtain ⟨c, _, _, r, n⟩ := withdraw_ins t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)
    rw [n, r]
    omega
  · obtain ⟨c, _, _, r, n⟩ := room_lock_spend_ins t _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)
    rw [n, r]
    omega
  · obtain ⟨c, _, _, r, n, he⟩ := room_spend_ins t _ _ _ _ _ _ _ _ _ (by assumption)
    rw [n, r]
    omega
  · obtain ⟨c, _, _, r, n⟩ := room_apply_ins t _ _ _ _ _ _ _ _ (by assumption)
    rw [n, r]
    omega
  · obtain ⟨hle, c, _, _, r, n, he⟩ := room_insert_ins t _ _ _ _ _ _ _ _ (by assumption)
    rw [n]
    omega
  · obtain ⟨c, _, _, r, n⟩ := room_heartbeat_ins t _ _ _ _ _ _ _ (by assumption)
    rw [n, r]
    omega

theorem add_one_val (i : BoundedNat (2^64)) (h : i.val + 1 < 2^64) : (BoundedNat.add i (1 : BoundedNat (2^64))).val =
    i.val + 1 := by
  have h1 : (1 : BoundedNat (2^64)).val = 1 := rfl
  simp only [BoundedNat.add, h1]
  simp only [show (2:Nat)^64 > 0 by decide, dite_true]
  exact Nat.mod_eq_of_lt h

theorem lt_val {i n : BoundedNat (2^64)} (h : BoundedNat.lt i n = true) : i.val < n.val := by
  simpa [BoundedNat.lt] using h

theorem not_lt_val {i n : BoundedNat (2^64)} (h : BoundedNat.lt i n = false) : ¬ i.val < n.val := by
  intro hc
  have hb : Nat.blt i.val n.val = true := by rw [Nat.blt_eq]; exact hc
  unfold BoundedNat.lt at h
  rw [hb] at h
  cases h

/-- `merkle_tree::new`'s third loop returns a tree whose `next_index` is 0 (`merkle_tree.move`, the `Tree` literal). -/
theorem merkle_loop2_next (lv : BoundedNat (2^64)) (r : BoundedNat (2^256)) (f z : List (BoundedNat (2^256)))
    (w : World) : ∀ (k : Nat) (i : BoundedNat (2^64)) (roots : List (BoundedNat (2^256))), 30 - i.val ≤ k →
    (_root_.essey_v4_pool.Merkle_tree.new.while_2 i roots lv r f z w).1.next_index = 0 := by
  intro k
  induction k with
  | zero =>
    intro i roots hk
    rw [_root_.essey_v4_pool.Merkle_tree.new.while_2.eq_1]
    have hlt : BoundedNat.lt i (30 : BoundedNat (2^64)) = false := by
      cases h : BoundedNat.lt i (30 : BoundedNat (2^64))
      · rfl
      · have := lt_val h
        have h30 : (30 : BoundedNat (2^64)).val = 30 := rfl
        omega
    simp [hlt, _root_.essey_v4_pool.Merkle_tree.new.while_2.after]
  | succ k ih =>
    intro i roots hk
    rw [_root_.essey_v4_pool.Merkle_tree.new.while_2.eq_1]
    cases hlt : BoundedNat.lt i (30 : BoundedNat (2^64))
    · simp [_root_.essey_v4_pool.Merkle_tree.new.while_2.after]
    · simp only [if_true]
      have := lt_val hlt
      have h30 : (30 : BoundedNat (2^64)).val = 30 := rfl
      apply ih
      rw [add_one_val i (by omega)]
      omega

theorem merkle_loop1_next (lv : BoundedNat (2^64)) (r : BoundedNat (2^256)) (z : List (BoundedNat (2^256)))
    (w : World) : ∀ (k : Nat) (f : List (BoundedNat (2^256))) (i : BoundedNat (2^64)),
    (_root_.MoveVector.length (BoundedNat (2^256)) z).val - i.val ≤ k →
    (_root_.essey_v4_pool.Merkle_tree.new.while_1 f i lv r z w).1.next_index = 0 := by
  intro k
  induction k with
  | zero =>
    intro f i hk
    rw [_root_.essey_v4_pool.Merkle_tree.new.while_1.eq_1]
    cases hlt : BoundedNat.lt i (_root_.MoveVector.length (BoundedNat (2^256)) z)
    · simp only [Bool.false_eq_true, if_false, _root_.essey_v4_pool.Merkle_tree.new.while_1.after]
      exact merkle_loop2_next lv r f z w _ _ _ (Nat.le_refl _)
    · have := lt_val hlt
      omega
  | succ k ih =>
    intro f i hk
    rw [_root_.essey_v4_pool.Merkle_tree.new.while_1.eq_1]
    cases hlt : BoundedNat.lt i (_root_.MoveVector.length (BoundedNat (2^256)) z)
    · simp only [Bool.false_eq_true, if_false, _root_.essey_v4_pool.Merkle_tree.new.while_1.after]
      exact merkle_loop2_next lv r f z w _ _ _ (Nat.le_refl _)
    · simp only [if_true]
      have := lt_val hlt
      have hb := (_root_.MoveVector.length (BoundedNat (2^256)) z).property
      apply ih
      rw [add_one_val i (by omega)]
      omega

theorem merkle_loop0_next (lv : BoundedNat (2^64)) (w : World) : ∀ (k : Nat) (i : BoundedNat (2^64))
    (z : List (BoundedNat (2^256))), lv.val - i.val ≤ k → i.val + 1 < 2^64 →
    (_root_.essey_v4_pool.Merkle_tree.new.while_0 i z lv w).1.next_index = 0 := by
  intro k
  induction k with
  | zero =>
    intro i z hk hi
    rw [_root_.essey_v4_pool.Merkle_tree.new.while_0.eq_1]
    cases hlt : BoundedNat.lt (BoundedNat.add i (1 : BoundedNat (2^64))) lv
    · simp only [Bool.false_eq_true, if_false, _root_.essey_v4_pool.Merkle_tree.new.while_0.after]
      exact merkle_loop1_next _ _ _ w _ _ _ (Nat.le_refl _)
    · have := lt_val hlt
      rw [add_one_val i hi] at this
      omega
  | succ k ih =>
    intro i z hk hi
    rw [_root_.essey_v4_pool.Merkle_tree.new.while_0.eq_1]
    cases hlt : BoundedNat.lt (BoundedNat.add i (1 : BoundedNat (2^64))) lv
    · simp only [Bool.false_eq_true, if_false, _root_.essey_v4_pool.Merkle_tree.new.while_0.after]
      exact merkle_loop1_next _ _ _ w _ _ _ (Nat.le_refl _)
    · simp only [if_true]
      have := lt_val hlt
      have hb := lv.property
      rw [add_one_val i hi] at this
      apply ih
      · rw [add_one_val i hi]
        omega
      · rw [add_one_val i hi]
        omega

/-- `merkle_tree::new(20)`, the tree `roll_tree` adds, has `next_index` 0. -/
theorem merkle_new_next (w : World) : (_root_.essey_v4_pool.Merkle_tree.new 20 w).1.next_index = 0 := by
  unfold _root_.essey_v4_pool.Merkle_tree.new
  have hz : (_root_.essey_v4_pool.Merkle_tree.zero_leaf w).2 = w := rfl
  rcases hZ : _root_.essey_v4_pool.Merkle_tree.zero_leaf w with ⟨a, w1⟩
  rw [hZ] at hz
  simp only at hz
  subst hz
  have hg : BoundedNat.gt (20 : BoundedNat (2^64)) (0 : BoundedNat (2^64)) = true := rfl
  have hl : BoundedNat.le (20 : BoundedNat (2^64)) (32 : BoundedNat (2^64)) = true := rfl
  simp only [hg, hl, if_true]
  exact merkle_loop0_next _ _ _ _ _ (Nat.le_refl _) (by decide)

/-- `keep_roots` files old roots under `OldRootKey` and leaves `reserved_pairs` as it was. -/
theorem keep_roots_loop_reserved (R : BoundedNat (2^64)) : ∀ (k : Nat)
    (p : Mutation (Pool t)) (i : BoundedNat (2^64)) (w : World) (roots : List (BoundedNat (2^256))) (w0 : World),
    (_root_.MoveVector.length (BoundedNat (2^256)) roots).val - i.val ≤ k → p.val.reserved_pairs = R →
    (keep_roots.while_0 t p i w roots w0).1.val.reserved_pairs = R := by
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
      subst hu
      simp only [hlt, if_true]
      refine ih _ _ _ _ _ ?_ ?_
      · rw [hadd]; omega
      · repeat' split
        all_goals simp
    · simp only [Bool.not_eq_true] at hlt
      simp [hlt, keep_roots.while_0.after, hu]

theorem keep_roots_reserved (p : Mutation (Pool t)) (tree : Tree) (world : World) :
    (keep_roots t p tree world).1.val.reserved_pairs = p.val.reserved_pairs := by
  unfold keep_roots
  exact keep_roots_loop_reserved t _ _ p _ _ _ _ (Nat.le_refl _) rfl

theorem merkle_new_next_val (w : World) : (_root_.essey_v4_pool.Merkle_tree.new 20 w).1.next_index.val = 0 := by
  rw [merkle_new_next]
  rfl

theorem borrow_rolled (uid : _root_.Object.UID) (v : World) (tr : Tree) (E : Type) [BEq E] [Inhabited E] (e : E) :
    (_root_.Dynamic_field.borrow ActiveTreeKey Tree uid { dummy_field := false } (_root_.Event.emit E e
      (_root_.Dynamic_field.set ActiveTreeKey Tree uid { dummy_field := false } tr v))).1 = tr := by
  unfold _root_.Event.emit
  rw [dynamic_field_borrow_bump_user_events]
  unfold _root_.Dynamic_field.borrow _root_.Dynamic_field.set
  simp [Bag.Entry.keyMatches]

/-- After `roll_tree`'s last writes, with a tree number that is not 0, the active tree is the tree just added. -/
theorem next_rolled (q : Pool t) (v : World) (tr : Tree) (E : Type) [BEq E] [Inhabited E] (e : E)
    (hz : BoundedNat.eq (tree_no t q v).1 (0 : BoundedNat (2^64)) = false) :
    nextOf t q (_root_.Event.emit E e (_root_.Dynamic_field.set ActiveTreeKey Tree q.id { dummy_field := false } tr
      v)) = tr.next_index.val := by
  have hg := grows_trans (grows_set_active q.id { dummy_field := false } tr v) (grows_emit E e _)
  obtain ⟨h1, _, _⟩ := tree_no_of_treeNo t q q v _ rfl hg.1
  unfold nextOf
  rw [active_eq, h1, hz]
  simp only [Bool.false_eq_true, if_false]
  rw [borrow_rolled]

theorem tree_no_set_tn (q : Pool t) (v : World) (n : BoundedNat (2^64)) :
    (tree_no t q (_root_.Dynamic_field.set TreeNoKey (BoundedNat (2^64)) q.id { dummy_field := false } n v)).1 = n := by
  rw [tree_no_fst]
  unfold _root_.Dynamic_field.has _root_.Dynamic_field.borrow _root_.Dynamic_field.set
  simp [Bag.Entry.keyMatches]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- `roll_tree` (`pool.move:636-648`): a call that returns leaves the new active tree empty and `reserved_pairs` as
it was. -/
theorem roll_tree_cap (p : Mutation (Pool t)) (world : World) (h : roll_tree.aborts t p world = .NoAbort) :
    nextOf t (roll_tree t p world).1.val (roll_tree t p world).2 = 0 ∧
    (roll_tree t p world).1.val.reserved_pairs = p.val.reserved_pairs := by
  unfold roll_tree.aborts at h
  obtain ⟨_, h⟩ := ar_bind h
  obtain ⟨_, h⟩ := ar_bind h
  simp only [room_for_world] at h
  obtain ⟨hroom, hc⟩ := ar_if h
  have hov : BoundedNat.eq (tree_no t p.val world).1 (0 : BoundedNat (2^64)) = false →
      (tree_no t p.val world).1.val + 1 < 2^64 := by
    intro hz
    unfold roll_tree.aborts.cont_0 at hc
    simp only [] at hc
    obtain ⟨_, hc⟩ := ar_bind hc
    rw [tree_no_world] at hc
    simp only [hz, Bool.false_eq_true, ↓reduceIte] at hc
    obtain ⟨_, hc⟩ := ar_unless hc
    obtain ⟨_, hc⟩ := ar_bind hc
    have := (bn_add_aborts_eq_false_iff _ _).mp (ar_unless hc).1
    have h1 : (1 : BoundedNat (2^64)).val = 1 := rfl
    rw [h1] at this
    exact this
  unfold roll_tree
  simp only [room_for_world, hroom, ↓reduceIte]
  repeat' split
  all_goals simp only [Prover.Mutation.Mutation.val_set, Prover.Mutation.Mutation.val_borrowField,
    merkle_new_world, tree_no_world, _root_.Dynamic_field.add_eq_set]
  · refine ⟨(next_rolled t _ _ _ _ _ ?_).trans (merkle_new_next_val _), trivial⟩
    rw [tree_no_set_tn]
    rfl
  · rename_i hk
    have hz : BoundedNat.eq (tree_no t p.val world).1 (0 : BoundedNat (2^64)) = false := by
      cases hb : BoundedNat.eq (tree_no t p.val world).1 (0 : BoundedNat (2^64))
      · rfl
      · exact absurd hb hk
    have hv := hov hz
    refine ⟨(next_rolled t _ _ _ _ _ ?_).trans (merkle_new_next_val _), ?_⟩
    · rw [tree_no_set_tn]
      have h1 := add_one_val _ hv
      cases hb : BoundedNat.eq (BoundedNat.add (tree_no t p.val world).1 (1 : BoundedNat (2^64)))
          (0 : BoundedNat (2^64))
      · rfl
      · have h0 : (BoundedNat.add (tree_no t p.val world).1 (1 : BoundedNat (2^64))).val =
            (0 : BoundedNat (2^64)).val := by simpa [BoundedNat.eq] using hb
        have h00 : (0 : BoundedNat (2^64)).val = 0 := rfl
        omega
    · exact (keep_roots_reserved t _ _ _).trans rfl

theorem nextOf_same {a b : Pool t} {w w' : World} (h : Same t a w b w') : nextOf t b w' = nextOf t a w := by
  unfold nextOf
  rw [active_at t a b w w' h.1 h.2.1 (treeAt_of_treeOf h.2.2 a.id)]

theorem cap_same {a b : Pool t} {w w' : World} (h : Same t a w b w') (hr : b.reserved_pairs = a.reserved_pairs)
    (hc : Cap t a w) : Cap t b w' := by
  unfold Cap at *
  rw [nextOf_same t h, hr]
  exact hc

theorem pin_vk_reserved (cap : PoolAdminCap) (p : Mutation (Pool t)) (vk : _root_.essey_v4_pool.Pool_vk.VerifyingKey)
    (world : World) (h : pin_vk.aborts t cap p vk world = .NoAbort) :
    (pin_vk t cap p vk world).1.val.reserved_pairs = p.val.reserved_pairs := by
  cases h1 : BoundedNat.eq (_root_.essey_v4_pool.Pool_vk.kind vk) _root_.essey_v4_pool.Pool_vk.kind_js4
  · cases h2 : BoundedNat.eq (_root_.essey_v4_pool.Pool_vk.kind vk) _root_.essey_v4_pool.Pool_vk.kind_dep
    · rw [(pin_vk_caps t cap p vk world h h1 h2).1]
    · rw [(pin_vk_dep t cap p vk world h h1 h2).1]
  · rw [(pin_vk_js t cap p vk world h h1).1]

/-- The capacity bound, one call: every function of `pool.move` that takes `&mut Pool` and returns keeps it. The
note-inserting calls and `room_reserve` re-establish it from their own check; `roll_tree` starts an empty tree. -/
theorem step_cap {a b : Pool t} {w w' : World} (h : Step t a w b w') (hc : Cap t a w) : Cap t b w' := by
  cases h
  · exact cap_same t (allow_room_same t _ _ _ _) (by rw [allow_room_frame]) hc
  · exact cap_same t (deny_room_same t _ _ _ _) (by rw [deny_room_frame]) hc
  · exact cap_same t (migrate_same t _ _ _ (by assumption)) (by rw [(migrate_frame t _ _ (by assumption)).2]) hc
  · exact cap_same t (set_faucet_grant_same t _ _ _ _ (by assumption))
      (by rw [(set_faucet_grant_frame t _ _ _ _ (by assumption)).1]) hc
  · exact cap_same t (set_edge_fee_cfg_same t _ _ _ _ (by assumption))
      (by rw [(set_edge_fee_cfg_frame t _ _ _ _ (by assumption)).1]) hc
  · exact cap_same t (set_mode_same t _ _ _ _ (by assumption)) (by rw [set_mode_frame t _ _ _ (by assumption)]) hc
  · exact cap_same t (fund_faucet_same t _ _ _ _) (by rw [(fund_faucet_frame t _ _ _ _).1]) hc
  · exact cap_same t (take_faucet_same t _ _ _ _ (by assumption))
      (by rw [(take_faucet_frame t _ _ _ _ (by assumption)).1]) hc
  · exact cap_same t (pin_vk_same t _ _ _ _ (by assumption)) (pin_vk_reserved t _ _ _ _ (by assumption)) hc
  · exact inserts_cap t (Inserts.deposit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption))
  · exact inserts_cap t (Inserts.faucet_grant _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption))
  · exact inserts_cap t (Inserts.transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption))
  · exact inserts_cap t (Inserts.transfer2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption))
  · exact inserts_cap t (Inserts.withdraw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by assumption))
  · exact inserts_cap t (Inserts.room_lock_spend _ _ _ _ _ _ _ _ _ _ _ _ (by assumption))
  · exact inserts_cap t (Inserts.room_spend _ _ _ _ _ _ _ _ _ (by assumption))
  · exact inserts_cap t (Inserts.room_apply _ _ _ _ _ _ _ _ (by assumption))
  · exact inserts_cap t (Inserts.room_insert _ _ _ _ _ _ _ _ (by assumption))
  · exact inserts_cap t (Inserts.room_heartbeat _ _ _ _ _ _ _ (by assumption))
  · rename_i W _ _ _ p x room pairs hr
    obtain ⟨c, r⟩ := room_reserve_cap t W p x room pairs w hr
    unfold Cap
    rw [nextOf_same t (room_reserve_same t W p x room pairs w hr), r]
    omega
  · rename_i W _ _ _ p x room pairs hr
    have r := room_release_total t W p x room pairs hr
    unfold Cap at *
    rw [nextOf_same t (room_release_same t W p x room pairs w hr)]
    omega
  · exact cap_same t (room_pay_relayer_same t _ _ _ _ _ _ _ _ (by assumption)).1
      (room_pay_relayer_same t _ _ _ _ _ _ _ _ (by assumption)).2 hc
  · rename_i p hr
    obtain ⟨n, r⟩ := roll_tree_cap t p w hr
    unfold Cap at *
    rw [n, r]
    omega

/-- L1.24 over call sequences: from a state where the bound holds, it holds after any sequence of calls whose outside
changes satisfy `TreeFrame`, so in particular right after every insertion. -/
theorem steps_cap {a b : Pool t} {w w' : World} (h : TreeSteps t a w b w') (hc : Cap t a w) : Cap t b w' := by
  induction h with
  | refl => exact hc
  | tail _ hstep ih => exact step_cap t hstep (ih hc)
  | outside _ hf ih =>
    unfold TreeFrame at hf
    have := ih hc
    unfold Cap nextOf at *
    rw [active_at t _ _ _ _ rfl rfl hf]
    exact this

/-- A pool as `create` (`pool.move:205-228`) leaves it: no `TreeNoKey` field, nothing reserved, tree 0 empty
(`merkle_tree::new`). These are read off the Move source; `create` is not in the generated model. -/
def Fresh (p : Pool t) (w : World) : Prop :=
  (_root_.Dynamic_field.has TreeNoKey p.id { dummy_field := false } w).1 = false ∧ p.reserved_pairs.val = 0 ∧
    p.tree.next_index.val = 0

theorem cap_fresh (p : Pool t) (w : World) (h : Fresh t p w) : Cap t p w := by
  obtain ⟨hno, hr, hn⟩ := h
  have hz : BoundedNat.eq (tree_no t p w).1 (0 : BoundedNat (2^64)) = true := by
    rw [tree_no_fst, hno]
    rfl
  unfold Cap nextOf
  rw [active_eq, hz]
  simp only [if_true]
  omega

/-- Both invariants from a fresh pool over any sequence of calls whose outside changes satisfy `TreeFrame`: the
active tree reads without abort, and `next_index + 2·reserved_pairs ≤ 2^20`. -/
theorem steps_from_fresh {a b : Pool t} {w w' : World} (h : TreeSteps t a w b w') (hf : Fresh t a w) :
    ActiveTree t b w' ∧ active.aborts t b w' = .NoAbort ∧ Cap t b w' :=
  ⟨steps_active_tree t h (active_tree_fresh t a w hf.1), steps_active_reads t h hf.1, steps_cap t h (cap_fresh t a w hf)⟩

end Proofs.PoolInv
