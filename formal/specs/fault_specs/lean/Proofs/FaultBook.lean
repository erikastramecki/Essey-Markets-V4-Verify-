import essey_v4.Outer
import Proofs.FaultInner

/-! Fault marking of `outer.move` (F1, F2), over the generated model. A book's records and its fault tree are dynamic
fields, so a book state is the `StateBook` value together with the world that holds its fields. -/
namespace Proofs.FaultBook

open essey_v4.Outer essey_v4.State_book Proofs.FaultInner

theorem findSome?_cons_filter_not {α β : Type} (f : α → Option β) (r : α → Bool) (x : α) (xs : List α)
    (hx : f x = none) (h : ∀ y, r y = true → f y = none) :
    (x :: xs.filter (fun y => !r y)).findSome? f = xs.findSome? f := by
  rw [List.findSome?_cons, hx]
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    cases hr : r y
    · simp [hr, List.findSome?_cons, ih]
    · simp [hr, h y hr, ih]

/-- An entry that matches a key of type `K` is stored under `K`'s code. -/
theorem kc_of_keyMatches {K : Type} [hk : HasCode _root_.TyCode K] [DecidableEq K]
    (e : _root_.Bag.Entry _root_.TyCode) (k : K) (h : _root_.Bag.Entry.keyMatches e k = true) : e.kc = hk.code := by
  unfold _root_.Bag.Entry.keyMatches at h
  by_cases hc : e.kc = hk.code
  · exact hc
  · simp [hc] at h

theorem keyMatches_false_of_code_ne {K : Type} [hk : HasCode _root_.TyCode K] [DecidableEq K]
    (e : _root_.Bag.Entry _root_.TyCode) (k : K) (h : e.kc ≠ hk.code) : _root_.Bag.Entry.keyMatches e k = false := by
  unfold _root_.Bag.Entry.keyMatches
  simp [h]

/-- A write under another key type leaves the type tag read under a key of type `K` as it was. -/
theorem value_code_set_other {K K' V' : Type} [hk : HasCode _root_.TyCode K] [hk' : HasCode _root_.TyCode K']
    [hv' : HasCode _root_.TyCode V'] [DecidableEq K] [DecidableEq K'] (hne : hk'.code ≠ hk.code)
    (u u' : _root_.Object.UID) (k : K) (k' : K') (v' : V') (w : World) :
    _root_.Dynamic_field.value_code K u k (_root_.Dynamic_field.set K' V' u' k' v' w) =
      _root_.Dynamic_field.value_code K u k w := by
  unfold _root_.Dynamic_field.value_code _root_.Dynamic_field.set
  refine findSome?_cons_filter_not _ _ _ _ ?_ ?_
  · rw [keyMatches_false_of_code_ne _ k hne]
    simp
  · intro y hy
    have hc := kc_of_keyMatches y.2 k' (Bool.and_eq_true_iff.mp hy).2
    rw [keyMatches_false_of_code_ne _ k (by rw [hc]; exact hne)]
    simp

/-- A write under another key type leaves the value read under a key of type `K` as it was. -/
theorem borrow_set_other {K V K' V' : Type} [hk : HasCode _root_.TyCode K] [hv : HasCode _root_.TyCode V]
    [hk' : HasCode _root_.TyCode K'] [hv' : HasCode _root_.TyCode V'] [DecidableEq K] [DecidableEq K']
    [Inhabited V] (hne : hk'.code ≠ hk.code)
    (u u' : _root_.Object.UID) (k : K) (k' : K') (v' : V') (w : World) :
    (_root_.Dynamic_field.borrow K V u k (_root_.Dynamic_field.set K' V' u' k' v' w)).1 =
      (_root_.Dynamic_field.borrow K V u k w).1 := by
  unfold _root_.Dynamic_field.borrow _root_.Dynamic_field.set
  refine congrArg (fun o : Option V => o.getD default) (findSome?_cons_filter_not _ _ _ _ ?_ ?_)
  · rw [keyMatches_false_of_code_ne _ k hne]
    simp
  · intro y hy
    have hc := kc_of_keyMatches y.2 k' (Bool.and_eq_true_iff.mp hy).2
    rw [keyMatches_false_of_code_ne _ k (by rw [hc]; exact hne)]
    simp

theorem has_set_other {K K' V' : Type} [hk : HasCode _root_.TyCode K] [hk' : HasCode _root_.TyCode K']
    [hv' : HasCode _root_.TyCode V'] [DecidableEq K] [DecidableEq K'] (hne : hk'.code ≠ hk.code)
    (u u' : _root_.Object.UID) (k : K) (k' : K') (v' : V') (w : World) :
    (_root_.Dynamic_field.has K u k (_root_.Dynamic_field.set K' V' u' k' v' w)).1 =
      (_root_.Dynamic_field.has K u k w).1 := by
  rw [_root_.DynamicFieldEffects.has_eq_value_code_isSome, _root_.DynamicFieldEffects.has_eq_value_code_isSome,
    value_code_set_other hne]

/-- A record is stored under `leaf`: what the `df::borrow` of `state_book.move:101`, `:106` and `:112` needs. -/
def HasRecord (b : StateBook) (leaf : BoundedNat (2^256)) (w : World) : Prop :=
  _root_.Dynamic_field.borrow.aborts LeafKey Record b.id ({ leaf := leaf } : LeafKey) w = false

theorem is_faulted_aborts (b : StateBook) (leaf : BoundedNat (2^256)) (w : World) :
    is_faulted.aborts b leaf w = .NoAbort ↔ HasRecord b leaf w := by
  unfold is_faulted.aborts HasRecord
  cases h : _root_.Dynamic_field.borrow.aborts LeafKey Record b.id ({ leaf := leaf } : LeafKey) w <;> simp [h]

theorem is_faulted_world (b : StateBook) (leaf : BoundedNat (2^256)) (w : World) : (is_faulted b leaf w).2 = w := rfl

/-- `fault_inner` (`outer.move:73-78`) on a leaf that has a record, as one case split: the flag first (`:74`), then
the content test (`:75`), then whatever `mark_faulted` does (`:76`). -/
theorem fault_inner_aborts_eq (book : Mutation StateBook) (leaf h1 : BoundedNat (2^256))
    (plain : _root_.MoveOption.MoveOption (List (BoundedNat (2^8)))) (w : World)
    (hrec : HasRecord book.val leaf w) :
    fault_inner.aborts book leaf h1 plain w =
      if (is_faulted book.val leaf w).1 then .Aborted { code := large_uint_u64_47063 }
      else if matches_ plain h1 then .Aborted { code := large_uint_u64_47062 }
      else mark_faulted.aborts book leaf w := by
  unfold fault_inner.aborts
  simp only [(is_faulted_aborts _ _ _).mpr hrec, matches_aborts]
  cases hf : (is_faulted book.val leaf w).1 <;> cases hm : matches_ plain h1 <;>
    simp [is_faulted_world]

/-- The abort codes of `outer.move:28-29` as numbers. -/
theorem code_outer_honest : large_uint_u64_47062.val = 47062 := large_uint_u64_47062_val

theorem code_faulted : large_uint_u64_47063.val = 47063 := large_uint_u64_47063_val

/-- The honest case: the leaf has a record that is not marked, and the plaintext is a canonical `c1` whose digest is
`h1`. `fault_inner` aborts with `E_OUTER_HONEST` (`outer.move:28`, `:75`). -/
theorem fault_inner_aborts_honest (book : Mutation StateBook) (leaf h1 : BoundedNat (2^256))
    (plain : _root_.MoveOption.MoveOption (List (BoundedNat (2^8)))) (w : World)
    (hrec : HasRecord book.val leaf w)
    (hnf : (is_faulted book.val leaf w).1 = false) (hm : matches_ plain h1 = true) :
    fault_inner.aborts book leaf h1 plain w = .Aborted { code := large_uint_u64_47062 } := by
  rw [fault_inner_aborts_eq book leaf h1 plain w hrec]
  simp [hnf, hm]

/-- Marked once: a leaf whose record is already marked aborts with `E_FAULTED` (`outer.move:29`, `:74`), whatever
the plaintext. -/
theorem fault_inner_aborts_faulted (book : Mutation StateBook) (leaf h1 : BoundedNat (2^256))
    (plain : _root_.MoveOption.MoveOption (List (BoundedNat (2^8)))) (w : World)
    (hrec : HasRecord book.val leaf w) (hf : (is_faulted book.val leaf w).1 = true) :
    fault_inner.aborts book leaf h1 plain w = .Aborted { code := large_uint_u64_47063 } := by
  unfold fault_inner.aborts
  simp [(is_faulted_aborts _ _ _).mpr hrec, hf]

/-- What a returning `fault_inner` has checked. -/
theorem fault_inner_returns (book : Mutation StateBook) (leaf h1 : BoundedNat (2^256))
    (plain : _root_.MoveOption.MoveOption (List (BoundedNat (2^8)))) (w : World)
    (h : fault_inner.aborts book leaf h1 plain w = .NoAbort) :
    HasRecord book.val leaf w ∧ (is_faulted book.val leaf w).1 = false ∧ matches_ plain h1 = false ∧
      book.val.retired = false ∧ mark_faulted.aborts book leaf w = .NoAbort := by
  have hrec : HasRecord book.val leaf w := by
    rw [← is_faulted_aborts]
    revert h
    unfold fault_inner.aborts
    cases hx : is_faulted.aborts book.val leaf w <;> simp [hx]
  have hia := (is_faulted_aborts _ _ _).mpr hrec
  unfold fault_inner.aborts at h
  simp only [hia, is_faulted_world] at h
  cases hf : (is_faulted book.val leaf w).1
  · simp only [hf] at h
    simp only [matches_aborts] at h
    cases hm : matches_ plain h1
    · simp only [hm] at h
      refine ⟨hrec, rfl, rfl, ?_, by simpa using h⟩
      cases hr : book.val.retired
      · rfl
      · exfalso
        revert h
        unfold mark_faulted.aborts
        cases check_version.aborts book.val <;> simp [hr]
    · simp [hm] at h
  · simp [hf] at h

abbrev fk : FaultTreeKey := { dummy_field := false }

/-- The world after `state_book.move:112-113`: the leaf's record with `faulted` set, every other field as it was. -/
def marked (b : StateBook) (leaf : BoundedNat (2^256)) (w : World) : World :=
  _root_.Dynamic_field.set LeafKey Record b.id ({ leaf := leaf } : LeafKey)
    { (_root_.Dynamic_field.borrow LeafKey Record b.id ({ leaf := leaf } : LeafKey) w).1 with faulted := true } w

abbrev FTree := _root_.essey_v4.State_tree.Tree

theorem new_loop_world (len : BoundedNat (2^64)) (w : World) :
    ∀ (n : Nat) (i : BoundedNat (2^64)) (zs : List (BoundedNat (2^256))), len.val - i.val ≤ n →
      (_root_.essey_v4.State_tree.new.while_0 i zs len w).2 = w := by
  have hl := len.property
  intro n
  induction n with
  | zero =>
    intro i zs hn
    rw [_root_.essey_v4.State_tree.new.while_0.eq_1]
    have hlt : BoundedNat.lt i len = false := nat_blt_eq_false (by omega)
    simp [hlt, _root_.essey_v4.State_tree.new.while_0.after]
  | succ n ih =>
    intro i zs hn
    rw [_root_.essey_v4.State_tree.new.while_0.eq_1]
    cases hlt : BoundedNat.lt i len
    · simp [_root_.essey_v4.State_tree.new.while_0.after]
    · have hi : i.val < len.val := u64_lt_true hlt
      simp only [if_true]
      exact ih _ _ (by rw [u64_add_one_val i (by omega)]; omega)

/-- `state_tree::new` (`state_tree.move:21-28`) reads the world and leaves it as it was. -/
theorem new_world (w : World) : (_root_.essey_v4.State_tree.new w).2 = w := by
  unfold _root_.essey_v4.State_tree.new _root_.essey_v4.State_tree.zero_leaf
  exact new_loop_world _ w _ _ _ (Nat.le_refl _)

/-- `mark_faulted` on a book that is not retired: the `StateBook` value is unchanged, and the world is `marked` with
the fault tree written last. The tree written is `append` of the leaf to the tree read from the world just before:
the book's own fault tree, or a new tree added first when the book had none (`state_book.move:114-116`). -/
theorem mark_faulted_shape (book : Mutation StateBook) (leaf : BoundedNat (2^256)) (w : World)
    (hr : book.val.retired = false) :
    (mark_faulted book leaf w).1.val = book.val ∧
    ∃ (m : Mutation FTree) (wm : World),
      (mark_faulted book leaf w).2 = _root_.Dynamic_field.set FaultTreeKey FTree book.val.id fk
        (_root_.essey_v4.State_tree.append m leaf).2.val wm ∧
      m.val = (_root_.Dynamic_field.borrow FaultTreeKey FTree book.val.id fk wm).1 ∧
      ((_root_.Dynamic_field.has FaultTreeKey book.val.id fk (marked book.val leaf w)).1 = true ∧
          wm = marked book.val leaf w ∨
        (_root_.Dynamic_field.has FaultTreeKey book.val.id fk (marked book.val leaf w)).1 = false ∧
          wm = _root_.Dynamic_field.set FaultTreeKey FTree book.val.id fk
            (_root_.essey_v4.State_tree.new (marked book.val leaf w)).1 (marked book.val leaf w)) := by
  have hn : (!book.val.retired) = true := by simp [hr]
  have hnw := new_world (marked book.val leaf w)
  unfold mark_faulted
  rw [if_pos hn]
  by_cases hh : (_root_.Dynamic_field.has FaultTreeKey book.val.id fk (marked book.val leaf w)).1 = true
  · have hh' := hh
    simp only [marked] at hh
    refine ⟨?_, ?_⟩
    · simp [hh]
    · simp [hh]
      exact ⟨_, _, rfl, rfl, Or.inl ⟨hh', rfl⟩⟩
  · simp only [Bool.not_eq_true] at hh
    have hh' := hh
    simp only [marked] at hh hnw
    refine ⟨?_, ?_⟩
    · simp [hh]
    · simp [hh, hnw]
      exact ⟨_, _, rfl, (_root_.dynamic_field_borrow_set_same _ _ _ _).symm, Or.inr ⟨hh', rfl⟩⟩

theorem leaf_code_ne : (inferInstance : HasCode _root_.TyCode FaultTreeKey).code ≠
    (inferInstance : HasCode _root_.TyCode LeafKey).code := by
  decide

/-- Frame of the fault-tree writes: a field under any key type other than `FaultTreeKey` reads after
`mark_faulted` as it does in `marked`. -/
theorem mark_faulted_borrow_other {K V : Type} [hk : HasCode _root_.TyCode K] [hv : HasCode _root_.TyCode V]
    [DecidableEq K] [Inhabited V]
    (hne : (inferInstance : HasCode _root_.TyCode FaultTreeKey).code ≠ hk.code)
    (book : Mutation StateBook) (leaf : BoundedNat (2^256)) (w : World) (hr : book.val.retired = false)
    (u : _root_.Object.UID) (k : K) :
    (_root_.Dynamic_field.borrow K V u k (mark_faulted book leaf w).2).1 =
      (_root_.Dynamic_field.borrow K V u k (marked book.val leaf w)).1 := by
  obtain ⟨_, m, wm, hw, _, hwm⟩ := mark_faulted_shape book leaf w hr
  rw [hw, borrow_set_other hne]
  rcases hwm with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · rfl
  · rw [borrow_set_other hne]

theorem mark_faulted_value_code_other {K : Type} [hk : HasCode _root_.TyCode K] [DecidableEq K]
    (hne : (inferInstance : HasCode _root_.TyCode FaultTreeKey).code ≠ hk.code)
    (book : Mutation StateBook) (leaf : BoundedNat (2^256)) (w : World) (hr : book.val.retired = false)
    (u : _root_.Object.UID) (k : K) :
    _root_.Dynamic_field.value_code K u k (mark_faulted book leaf w).2 =
      _root_.Dynamic_field.value_code K u k (marked book.val leaf w) := by
  obtain ⟨_, m, wm, hw, _, hwm⟩ := mark_faulted_shape book leaf w hr
  rw [hw, value_code_set_other hne]
  rcases hwm with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · rfl
  · rw [value_code_set_other hne]

/-- F1, after. The leaf's record after `mark_faulted` is the record before with `faulted` set: delivery, `h1`, outer
layer and `ext` are the stored ones. -/
theorem mark_faulted_record (book : Mutation StateBook) (leaf : BoundedNat (2^256)) (w : World)
    (hr : book.val.retired = false) :
    (_root_.Dynamic_field.borrow LeafKey Record book.val.id ({ leaf := leaf } : LeafKey)
        (mark_faulted book leaf w).2).1 =
      { (_root_.Dynamic_field.borrow LeafKey Record book.val.id ({ leaf := leaf } : LeafKey) w).1 with
        faulted := true } := by
  rw [mark_faulted_borrow_other leaf_code_ne book leaf w hr]
  exact _root_.dynamic_field_borrow_set_same _ _ _ _

/-- F2, frame. Every other leaf's record, on every object, reads as before. -/
theorem mark_faulted_other_record (book : Mutation StateBook) (leaf other : BoundedNat (2^256)) (w : World)
    (hr : book.val.retired = false) (hne : other ≠ leaf) (u : _root_.Object.UID) :
    (_root_.Dynamic_field.borrow LeafKey Record u ({ leaf := other } : LeafKey) (mark_faulted book leaf w).2).1 =
      (_root_.Dynamic_field.borrow LeafKey Record u ({ leaf := other } : LeafKey) w).1 := by
  rw [mark_faulted_borrow_other leaf_code_ne book leaf w hr]
  exact _root_.DynamicFieldEffects.borrow_set_key_ne _ _ _ _ _ _ (fun h => hne (congrArg LeafKey.leaf h))

/-- F2, frame. A field under a key type other than `LeafKey` and `FaultTreeKey` (a `NullKey`, a `DoneRootKey`, any
other module's field) reads after `mark_faulted` as before, on every object. -/
theorem mark_faulted_borrow_frame {K V : Type} [hk : HasCode _root_.TyCode K] [hv : HasCode _root_.TyCode V]
    [DecidableEq K] [Inhabited V]
    (hnf : (inferInstance : HasCode _root_.TyCode FaultTreeKey).code ≠ hk.code)
    (hnl : (inferInstance : HasCode _root_.TyCode LeafKey).code ≠ hk.code)
    (book : Mutation StateBook) (leaf : BoundedNat (2^256)) (w : World) (hr : book.val.retired = false)
    (u : _root_.Object.UID) (k : K) :
    (_root_.Dynamic_field.borrow K V u k (mark_faulted book leaf w).2).1 = (_root_.Dynamic_field.borrow K V u k w).1 := by
  rw [mark_faulted_borrow_other hnf book leaf w hr]
  exact borrow_set_other hnl _ _ _ _ _ _

/-- F2, frame. Which fields exist under a key type other than `LeafKey` and `FaultTreeKey` is unchanged: no
`NullKey` (spent nullifier) and no `DoneRootKey` is added or removed. -/
theorem mark_faulted_has_frame {K : Type} [hk : HasCode _root_.TyCode K] [DecidableEq K]
    (hnf : (inferInstance : HasCode _root_.TyCode FaultTreeKey).code ≠ hk.code)
    (hnl : (inferInstance : HasCode _root_.TyCode LeafKey).code ≠ hk.code)
    (book : Mutation StateBook) (leaf : BoundedNat (2^256)) (w : World) (hr : book.val.retired = false)
    (u : _root_.Object.UID) (k : K) :
    (_root_.Dynamic_field.has K u k (mark_faulted book leaf w).2).1 = (_root_.Dynamic_field.has K u k w).1 := by
  rw [_root_.DynamicFieldEffects.has_eq_value_code_isSome, _root_.DynamicFieldEffects.has_eq_value_code_isSome,
    mark_faulted_value_code_other hnf book leaf w hr]
  unfold marked
  rw [value_code_set_other hnl]

/-- F2, frame. Which leaves have a record is unchanged: the marked leaf had one (`HasRecord`), and no other
`LeafKey` field is touched. -/
theorem mark_faulted_has_leaf (book : Mutation StateBook) (leaf other : BoundedNat (2^256)) (w : World)
    (hr : book.val.retired = false) (hrec : HasRecord book.val leaf w) :
    (_root_.Dynamic_field.has LeafKey book.val.id ({ leaf := other } : LeafKey) (mark_faulted book leaf w).2).1 =
      (_root_.Dynamic_field.has LeafKey book.val.id ({ leaf := other } : LeafKey) w).1 := by
  rw [_root_.DynamicFieldEffects.has_eq_value_code_isSome, _root_.DynamicFieldEffects.has_eq_value_code_isSome,
    mark_faulted_value_code_other leaf_code_ne book leaf w hr]
  by_cases hne : other = leaf
  · subst hne
    unfold marked
    rw [_root_.DynamicFieldEffects.value_code_set_same]
    have hc : _root_.Dynamic_field.value_code LeafKey book.val.id ({ leaf := other } : LeafKey) w =
        some (inferInstance : HasCode _root_.TyCode Record).code := by
      unfold HasRecord _root_.Dynamic_field.borrow.aborts _root_.Dynamic_field.has_with_type at hrec
      simpa using hrec
    rw [hc]
  · unfold marked
    rw [_root_.DynamicFieldEffects.value_code_set_key_ne _ _ _ _ _ _ (fun h => hne (congrArg LeafKey.leaf h))]

/-- Marking the leaf's record leaves the fault tree as it was: the tree `mark_faulted` appends to is the one in the
world before the call. -/
theorem marked_fault_tree (b : StateBook) (leaf : BoundedNat (2^256)) (w : World) :
    (_root_.Dynamic_field.borrow FaultTreeKey FTree b.id fk (marked b leaf w)).1 =
      (_root_.Dynamic_field.borrow FaultTreeKey FTree b.id fk w).1 := by
  unfold marked
  exact borrow_set_other (K := FaultTreeKey) (K' := LeafKey) (by decide) _ _ _ _ _ _

theorem marked_has_fault_tree (b : StateBook) (leaf : BoundedNat (2^256)) (w : World) :
    (_root_.Dynamic_field.has FaultTreeKey b.id fk (marked b leaf w)).1 =
      (_root_.Dynamic_field.has FaultTreeKey b.id fk w).1 := by
  unfold marked
  exact has_set_other (K := FaultTreeKey) (K' := LeafKey) (by decide) _ _ _ _ _ _

/-- F2, frame, at the two other key types of `state_book.move`: `mark_faulted` spends no nullifier and unspends none
(`NullKey`, `:33`), and adds or drops no rolled tree's root (`DoneRootKey`, `:39`), on every object. -/
theorem mark_faulted_keeps_null (book : Mutation StateBook) (leaf n : BoundedNat (2^256)) (w : World)
    (hr : book.val.retired = false) (u : _root_.Object.UID) :
    (_root_.Dynamic_field.has NullKey u ({ nullifier := n } : NullKey) (mark_faulted book leaf w).2).1 =
      (_root_.Dynamic_field.has NullKey u ({ nullifier := n } : NullKey) w).1 :=
  mark_faulted_has_frame (by decide) (by decide) book leaf w hr u _

theorem mark_faulted_keeps_done_root (book : Mutation StateBook) (leaf r : BoundedNat (2^256)) (w : World)
    (hr : book.val.retired = false) (u : _root_.Object.UID) :
    (_root_.Dynamic_field.has DoneRootKey u ({ root := r } : DoneRootKey) (mark_faulted book leaf w).2).1 =
      (_root_.Dynamic_field.has DoneRootKey u ({ root := r } : DoneRootKey) w).1 :=
  mark_faulted_has_frame (by decide) (by decide) book leaf w hr u _

/-- A returning `fault_inner` is `mark_faulted` followed by the event (`outer.move:76-77`). -/
theorem fault_inner_eq (book : Mutation StateBook) (leaf h1 : BoundedNat (2^256))
    (plain : _root_.MoveOption.MoveOption (List (BoundedNat (2^8)))) (w : World)
    (h : fault_inner.aborts book leaf h1 plain w = .NoAbort) :
    fault_inner book leaf h1 plain w =
      ((mark_faulted book leaf w).1,
        _root_.Event.emit OuterFaulted ({ leaf := leaf } : OuterFaulted) (mark_faulted book leaf w).2) := by
  obtain ⟨_, hnf, hm, _, _⟩ := fault_inner_returns book leaf h1 plain w h
  unfold fault_inner
  simp [hnf, hm, is_faulted_world]

/-- F1, after. A returning `fault_inner` leaves the `StateBook` value as it was and the leaf's record marked. -/
theorem fault_inner_post (book : Mutation StateBook) (leaf h1 : BoundedNat (2^256))
    (plain : _root_.MoveOption.MoveOption (List (BoundedNat (2^8)))) (w : World)
    (h : fault_inner.aborts book leaf h1 plain w = .NoAbort) :
    (fault_inner book leaf h1 plain w).1.val = book.val ∧
      (is_faulted (fault_inner book leaf h1 plain w).1.val leaf (fault_inner book leaf h1 plain w).2).1 = true := by
  obtain ⟨_, _, _, hr, _⟩ := fault_inner_returns book leaf h1 plain w h
  have hv := (mark_faulted_shape book leaf w hr).1
  rw [fault_inner_eq book leaf h1 plain w h]
  refine ⟨hv, ?_⟩
  show (_root_.Dynamic_field.borrow LeafKey Record (mark_faulted book leaf w).1.val.id ({ leaf := leaf } : LeafKey)
    (_root_.Prover.World.World.bump_user_events (mark_faulted book leaf w).2)).1.faulted = true
  rw [hv, _root_.dynamic_field_borrow_bump_user_events, mark_faulted_record book leaf w hr]

/-- F2, frame of the whole world. `mark_faulted` writes dynamic fields and nothing else: events, owned, shared and
frozen objects, bags and every other part of the world are as before. -/
theorem mark_faulted_world_frame (book : Mutation StateBook) (leaf : BoundedNat (2^256)) (w : World)
    (hr : book.val.retired = false) :
    ∃ entries, (mark_faulted book leaf w).2 = { w with df_entries := entries } := by
  obtain ⟨_, m, wm, hw, _, hwm⟩ := mark_faulted_shape book leaf w hr
  rw [hw]
  rcases hwm with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- F1, F2: the world after a returning `fault_inner` differs from the world before in dynamic fields and in the
count of emitted events, which is one higher (`outer.move:77`). The model keeps no event payload. -/
theorem fault_inner_world_frame (book : Mutation StateBook) (leaf h1 : BoundedNat (2^256))
    (plain : _root_.MoveOption.MoveOption (List (BoundedNat (2^8)))) (w : World)
    (h : fault_inner.aborts book leaf h1 plain w = .NoAbort) :
    ∃ entries, (fault_inner book leaf h1 plain w).2 =
      { w with df_entries := entries, tx_user_events := BoundedNat.add w.tx_user_events 1 } := by
  obtain ⟨_, _, _, hr, _⟩ := fault_inner_returns book leaf h1 plain w h
  obtain ⟨entries, he⟩ := mark_faulted_world_frame book leaf w hr
  rw [fault_inner_eq book leaf h1 plain w h]
  refine ⟨entries, ?_⟩
  show _root_.Prover.World.World.bump_user_events (mark_faulted book leaf w).2 = _
  rw [he]
  rfl

/-- F2, marked once. After a returning `fault_inner` on a leaf, every further `fault_inner` on that leaf aborts with
`E_FAULTED` (47063), whatever plaintext and `h1` it is given. -/
theorem fault_inner_twice (book : Mutation StateBook) (leaf h1 h1' : BoundedNat (2^256))
    (plain plain' : _root_.MoveOption.MoveOption (List (BoundedNat (2^8)))) (w : World)
    (h : fault_inner.aborts book leaf h1 plain w = .NoAbort) :
    fault_inner.aborts (fault_inner book leaf h1 plain w).1 leaf h1' plain' (fault_inner book leaf h1 plain w).2 =
      .Aborted { code := large_uint_u64_47063 } := by
  obtain ⟨_, _, _, hr, _⟩ := fault_inner_returns book leaf h1 plain w h
  obtain ⟨hv, hf⟩ := fault_inner_post book leaf h1 plain w h
  refine fault_inner_aborts_faulted _ leaf h1' plain' _ ?_ hf
  rw [hv, fault_inner_eq book leaf h1 plain w h]
  unfold HasRecord _root_.Dynamic_field.borrow.aborts _root_.Dynamic_field.has_with_type
  have hc : _root_.Dynamic_field.value_code LeafKey book.val.id ({ leaf := leaf } : LeafKey)
      (_root_.Event.emit OuterFaulted ({ leaf := leaf } : OuterFaulted) (mark_faulted book leaf w).2) =
      some (inferInstance : HasCode _root_.TyCode Record).code := by
    rw [_root_.DynamicFieldEffects.value_code_eq_of_df_entries_eq LeafKey book.val.id ({ leaf := leaf } : LeafKey)
      (_root_.Event.emit OuterFaulted ({ leaf := leaf } : OuterFaulted) (mark_faulted book leaf w).2)
      (mark_faulted book leaf w).2 rfl, mark_faulted_value_code_other leaf_code_ne book leaf w hr]
    exact _root_.DynamicFieldEffects.value_code_set_same _ _ _ _
  simp [hc]

/-- F2, frame, as the book reports it: a returning `fault_inner` changes neither `is_spent` of any nullifier nor
`is_known_root` of any root (`state_book.move:96`, `:138-140`). -/
theorem fault_inner_keeps_book (book : Mutation StateBook) (leaf h1 n r : BoundedNat (2^256))
    (plain : _root_.MoveOption.MoveOption (List (BoundedNat (2^8)))) (w : World)
    (h : fault_inner.aborts book leaf h1 plain w = .NoAbort) :
    (is_spent (fault_inner book leaf h1 plain w).1.val n (fault_inner book leaf h1 plain w).2).1 =
        (is_spent book.val n w).1 ∧
      (is_known_root (fault_inner book leaf h1 plain w).1.val r (fault_inner book leaf h1 plain w).2).1 =
        (is_known_root book.val r w).1 := by
  obtain ⟨_, _, _, hr, _⟩ := fault_inner_returns book leaf h1 plain w h
  obtain ⟨hv, _⟩ := fault_inner_post book leaf h1 plain w h
  have hn := mark_faulted_keeps_null book leaf n w hr book.val.id
  have hd := mark_faulted_keeps_done_root book leaf r w hr book.val.id
  rw [hv, fault_inner_eq book leaf h1 plain w h]
  constructor
  · show (_root_.Dynamic_field.has NullKey book.val.id ({ nullifier := n } : NullKey)
      (_root_.Prover.World.World.bump_user_events (mark_faulted book leaf w).2)).1 = _
    rw [_root_.dynamic_field_has_bump_user_events, hn]
    rfl
  · have hd' : (_root_.Dynamic_field.has DoneRootKey book.val.id ({ root := r } : DoneRootKey)
        (_root_.Event.emit OuterFaulted ({ leaf := leaf } : OuterFaulted) (mark_faulted book leaf w).2)).1 =
        (_root_.Dynamic_field.has DoneRootKey book.val.id ({ root := r } : DoneRootKey) w).1 := by
      rw [← hd]
      exact _root_.dynamic_field_has_bump_user_events _ _ _
    unfold is_known_root
    cases hk : _root_.essey_v4.State_tree.is_known_root book.val.tree r <;> simp [hd']

/-- The four reads `mark_faulted` could touch, at the object `u`: the record and its presence under the leaf key `l`,
and the fault tree and its presence. `SameOff u l w w'` says `w'` reads as `w` there. -/
def SameOff (u : _root_.Object.UID) (l : BoundedNat (2^256)) (w w' : World) : Prop :=
  (_root_.Dynamic_field.borrow LeafKey Record u ({ leaf := l } : LeafKey) w').1 =
      (_root_.Dynamic_field.borrow LeafKey Record u ({ leaf := l } : LeafKey) w).1 ∧
    (_root_.Dynamic_field.has LeafKey u ({ leaf := l } : LeafKey) w').1 =
      (_root_.Dynamic_field.has LeafKey u ({ leaf := l } : LeafKey) w).1 ∧
    (_root_.Dynamic_field.borrow FaultTreeKey FTree u fk w').1 =
      (_root_.Dynamic_field.borrow FaultTreeKey FTree u fk w).1 ∧
    (_root_.Dynamic_field.has FaultTreeKey u fk w').1 = (_root_.Dynamic_field.has FaultTreeKey u fk w).1

theorem SameOff.trans {u : _root_.Object.UID} {l : BoundedNat (2^256)} {w1 w2 w3 : World}
    (h12 : SameOff u l w1 w2) (h23 : SameOff u l w2 w3) : SameOff u l w1 w3 :=
  ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, h23.2.2.1.trans h12.2.2.1, h23.2.2.2.trans h12.2.2.2⟩

/-- A write of the fault tree of another object leaves the four reads at `u` as they were. -/
theorem sameOff_set_tree (u b : _root_.Object.UID) (l : BoundedNat (2^256)) (t : FTree) (w : World)
    (hu : _root_.Dynamic_field.uidKey u ≠ _root_.Dynamic_field.uidKey b) :
    SameOff u l w (_root_.Dynamic_field.set FaultTreeKey FTree b fk t w) :=
  ⟨borrow_set_other leaf_code_ne _ _ _ _ _ _, has_set_other leaf_code_ne _ _ _ _ _ _,
    _root_.DynamicFieldEffects.borrow_set_uid_ne _ _ _ _ _ _ hu,
    _root_.dynamic_field_has_set_uid_ne _ _ _ _ _ _ hu⟩

/-- A write of a record of another object leaves the four reads at `u` as they were, whatever its leaf. -/
theorem sameOff_set_record (u b : _root_.Object.UID) (l : BoundedNat (2^256)) (k : LeafKey) (r : Record) (w : World)
    (hu : _root_.Dynamic_field.uidKey u ≠ _root_.Dynamic_field.uidKey b) :
    SameOff u l w (_root_.Dynamic_field.set LeafKey Record b k r w) :=
  ⟨_root_.DynamicFieldEffects.borrow_set_uid_ne _ _ _ _ _ _ hu, _root_.dynamic_field_has_set_uid_ne _ _ _ _ _ _ hu,
    borrow_set_other (K := FaultTreeKey) (K' := LeafKey) (by decide) _ _ _ _ _ _,
    has_set_other (K := FaultTreeKey) (K' := LeafKey) (by decide) _ _ _ _ _ _⟩

/-- F2, frame, on every other object (gap of `mark_faulted_other_record`, which covers other leaves only): on an
object whose id is not the book's, the record under any leaf key (the marked leaf's included) and the fault tree
read after `mark_faulted` as before, and none is added or removed. Every write of `state_book.move:112-116` is under
the book's own id. -/
theorem mark_faulted_other_object (book : Mutation StateBook) (leaf l : BoundedNat (2^256)) (w : World)
    (hr : book.val.retired = false) (u : _root_.Object.UID)
    (hu : _root_.Dynamic_field.uidKey u ≠ _root_.Dynamic_field.uidKey book.val.id) :
    SameOff u l w (mark_faulted book leaf w).2 := by
  obtain ⟨_, m, wm, hw, _, hwm⟩ := mark_faulted_shape book leaf w hr
  have hmk : SameOff u l w (marked book.val leaf w) := sameOff_set_record _ _ _ _ _ _ hu
  rw [hw]
  refine SameOff.trans ?_ (sameOff_set_tree _ _ _ _ _ hu)
  rcases hwm with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact hmk
  · exact hmk.trans (sameOff_set_tree _ _ _ _ _ hu)

/-- The same through `fault_inner`, whose event (`outer.move:77`) writes no dynamic field. -/
theorem fault_inner_other_object (book : Mutation StateBook) (leaf h1 l : BoundedNat (2^256))
    (plain : _root_.MoveOption.MoveOption (List (BoundedNat (2^8)))) (w : World)
    (h : fault_inner.aborts book leaf h1 plain w = .NoAbort) (u : _root_.Object.UID)
    (hu : _root_.Dynamic_field.uidKey u ≠ _root_.Dynamic_field.uidKey book.val.id) :
    SameOff u l w (fault_inner book leaf h1 plain w).2 := by
  obtain ⟨_, _, _, hr, _⟩ := fault_inner_returns book leaf h1 plain w h
  have hm := mark_faulted_other_object book leaf l w hr u hu
  rw [fault_inner_eq book leaf h1 plain w h]
  refine hm.trans ⟨?_, ?_, ?_, ?_⟩
  · exact _root_.dynamic_field_borrow_bump_user_events _ _ _
  · exact _root_.dynamic_field_has_bump_user_events _ _ _
  · exact _root_.dynamic_field_borrow_bump_user_events _ _ _
  · exact _root_.dynamic_field_has_bump_user_events _ _ _

end Proofs.FaultBook
