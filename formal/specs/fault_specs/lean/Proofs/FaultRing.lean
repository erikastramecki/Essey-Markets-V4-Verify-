import essey_v4.Outer
import Proofs.FaultBook
import Proofs.FaultEmpty
import Proofs.FaultFrame

/-! The fault tree's root ring (F2), over the generated model of `state_tree.move` and `state_book.move`. -/
namespace Proofs.FaultRing

open essey_v4.State_tree Proofs.FaultInner Proofs.FaultBook

/-- The sibling `append` hashes with at each of the 20 levels (`state_tree.move:46-50`) for the leaf at `idx`:
`zeros[level]` when the position's bit at that level is 0, `filled[level]` when it is 1. -/
def siblings (t : Tree) (idx : Nat) : List (BoundedNat (2^256)) :=
  (List.range 20).map fun l => if idx / 2 ^ l % 2 = 0 then t.zeros.getD l default else t.filled.getD l default

/-- The root a Merkle path proves: from the leaf up, the node is the left input of the pair hash when the position's
bit is 0 and the right input when it is 1. -/
def pathRoot : List (BoundedNat (2^256)) → Nat → BoundedNat (2^256) → BoundedNat (2^256)
  | [], _, node => node
  | s :: ss, pos, node => pathRoot ss (pos / 2) (if pos % 2 = 0 then hash_pair node s else hash_pair s node)

/-- The 20 levels of `append` (`state_tree.move:45-51`): the node they end with is the path root of the leaf over
the siblings of the tree they started from, and they write `filled` only, at levels already climbed: the ring, the
ring position, `zeros` and `next_index` are as they were. -/
theorem append_loop (t : Tree) (idx : BoundedNat (2^64)) :
    ∀ (n : Nat) (m : Mutation Tree) (i : BoundedNat (2^64)) (node : BoundedNat (2^256)) (pos : BoundedNat (2^64)),
      20 - i.val ≤ n → pos.val = idx.val / 2 ^ i.val → m.val.zeros = t.zeros →
      (∀ l, i.val ≤ l → m.val.filled.getD l default = t.filled.getD l default) →
      ∃ (m' : Mutation Tree) (i' : BoundedNat (2^64)) (pos' : BoundedNat (2^64)),
        append.while_0 m i node pos idx =
          append.while_0.after m' i' (pathRoot ((siblings t idx.val).drop i.val) pos.val node) pos' idx ∧
          m'.val.roots = m.val.roots ∧ m'.val.root_at = m.val.root_at ∧ m'.val.zeros = m.val.zeros ∧
          m'.val.next_index = m.val.next_index := by
  have hlen : (siblings t idx.val).length = 20 := by simp [siblings]
  have hdone : ∀ (i : BoundedNat (2^64)) (pos : Nat) (node : BoundedNat (2^256)), 20 ≤ i.val →
      pathRoot ((siblings t idx.val).drop i.val) pos node = node := by
    intro i pos node hi
    rw [List.drop_eq_nil_of_le (by rw [hlen]; exact hi)]
    rfl
  intro n
  induction n with
  | zero =>
    intro m i node pos hn _ _ _
    rw [append.while_0.eq_1]
    have hlt : BoundedNat.lt i (20 : BoundedNat (2^64)) = false := nat_blt_eq_false (by show ¬ i.val < 20; omega)
    simp only [hlt, Bool.false_eq_true, if_false]
    exact ⟨m, i, pos, by rw [hdone i pos.val node (by omega)], rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    intro m i node pos hn hpos hz hf
    rw [append.while_0.eq_1]
    cases hlt : BoundedNat.lt i (20 : BoundedNat (2^64))
    · have hi : 20 ≤ i.val := u64_lt_false hlt
      simp only [Bool.false_eq_true, if_false]
      exact ⟨m, i, pos, by rw [hdone i pos.val node hi], rfl, rfl, rfl, rfl⟩
    · have hi : i.val < 20 := u64_lt_true hlt
      have hi1 : (BoundedNat.add i 1).val = i.val + 1 := u64_add_one_val i (by omega)
      have hstep : 20 - (BoundedNat.add i 1).val ≤ n := by rw [hi1]; omega
      have hpos' : (BoundedNat.div pos (2 : BoundedNat (2^64))).val = idx.val / 2 ^ (BoundedNat.add i 1).val := by
        show pos.val / 2 = _
        rw [hi1, hpos, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      have hf' : ∀ l, (BoundedNat.add i 1).val ≤ l → m.val.filled.getD l default = t.filled.getD l default :=
        fun l hl => hf l (by omega)
      have hcons : pathRoot ((siblings t idx.val).drop i.val) pos.val node =
          pathRoot ((siblings t idx.val).drop (BoundedNat.add i 1).val) (BoundedNat.div pos (2 : BoundedNat (2^64))).val
            (if idx.val / 2 ^ i.val % 2 = 0 then hash_pair node (t.zeros.getD i.val default)
              else hash_pair (t.filled.getD i.val default) node) := by
        rw [hi1, List.drop_eq_getElem_cons (by rw [hlen]; exact hi)]
        show pathRoot _ (pos.val / 2) _ = pathRoot _ (pos.val / 2) _
        congr 1
        simp only [siblings, List.getElem_map, List.getElem_range, hpos]
        split <;> rfl
      have hmod : (BoundedNat.mod pos (2 : BoundedNat (2^64))).val = idx.val / 2 ^ i.val % 2 := by
        show pos.val % 2 = _
        rw [hpos]
      have z0 : (0 : BoundedNat (2^64)).val = 0 := rfl
      simp only [if_true]
      rw [hcons]
      cases hpar : BoundedNat.eq (BoundedNat.mod pos (2 : BoundedNat (2^64))) (0 : BoundedNat (2^64))
      · have hodd : ¬ idx.val / 2 ^ i.val % 2 = 0 := by
          intro h0
          rw [← hmod] at h0
          simp [BoundedNat.eq, h0, z0] at hpar
        simp only [Bool.false_eq_true, if_false, hodd]
        obtain ⟨m', i', pos', he, h1, h2, h3, h4⟩ := ih m (BoundedNat.add i 1)
          (hash_pair (_root_.MoveVector.borrow (BoundedNat (2^256)) m.val.filled i) node)
          (BoundedNat.div pos (2 : BoundedNat (2^64))) hstep hpos' hz hf'
        refine ⟨m', i', pos', Eq.trans he ?_, h1, h2, h3, h4⟩
        have hb : _root_.MoveVector.borrow (BoundedNat (2^256)) m.val.filled i = t.filled.getD i.val default :=
          hf i.val (Nat.le_refl _)
        rw [hb]
      · have heven : idx.val / 2 ^ i.val % 2 = 0 := by
          rw [← hmod]
          simpa [BoundedNat.eq, z0] using hpar
        simp only [if_true, heven]
        let m2 := @Prover.Mutation.Mutation.set AnyKey _ m
          ({ m.val with filled := (List.set m.val.filled i.val node) })
        have hz2 : m2.val.zeros = t.zeros := hz
        have hf2 : ∀ l, (BoundedNat.add i 1).val ≤ l → m2.val.filled.getD l default = t.filled.getD l default := by
          intro l hl
          show (List.set m.val.filled i.val node).getD l default = _
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
          exact hf' l hl
        obtain ⟨m', i', pos', he, h1, h2, h3, h4⟩ := ih m2 (BoundedNat.add i 1)
          (hash_pair node (_root_.MoveVector.borrow (BoundedNat (2^256)) m2.val.zeros i))
          (BoundedNat.div pos (2 : BoundedNat (2^64))) hstep hpos' hz2 hf2
        refine ⟨m', i', pos', Eq.trans he ?_, h1, h2, h3, h4⟩
        have hb : _root_.MoveVector.borrow (BoundedNat (2^256)) m2.val.zeros i = t.zeros.getD i.val default := by
          show m2.val.zeros.getD i.val default = _
          rw [hz2]
        rw [hb]

theorem levels_val : ((1 : BoundedNat (2^64)) <<< ((BoundedNat.convert (20 : BoundedNat (2^64))) : BoundedU8)).val
    = 2^20 := by
  decide

/-- F2, ring. `append` on a tree that is not full (`state_tree.move:43`) moves the ring position one slot on, modulo
30, writes there the path root of the leaf at index `next_index` over the tree's siblings, and leaves every other
slot of the ring as it was (`state_tree.move:45-54`). -/
theorem append_ring (m : Mutation Tree) (leaf : BoundedNat (2^256)) (hroom : m.val.next_index.val < 2^20) :
    (append m leaf).2.val.root_at = BoundedNat.mod (BoundedNat.add m.val.root_at 1) (30 : BoundedNat (2^64)) ∧
      (append m leaf).2.val.roots = List.set m.val.roots
        (BoundedNat.mod (BoundedNat.add m.val.root_at 1) (30 : BoundedNat (2^64))).val
        (pathRoot (siblings m.val m.val.next_index.val) m.val.next_index.val leaf) ∧
      (append m leaf).2.val.next_index = BoundedNat.add m.val.next_index 1 ∧
      (append m leaf).2.val.zeros = m.val.zeros := by
  have hlt : BoundedNat.lt m.val.next_index
      ((1 : BoundedNat (2^64)) <<< ((BoundedNat.convert (20 : BoundedNat (2^64))) : BoundedU8)) = true :=
    nat_blt_eq_true (by rw [levels_val]; exact hroom)
  unfold append
  simp only [hlt, if_true]
  obtain ⟨m', i', pos', he, h1, h2, h3, h4⟩ :=
    append_loop m.val m.val.next_index 20 m 0 leaf m.val.next_index (by show 20 - 0 ≤ 20; omega)
      (by show _ = _ / 1; rw [Nat.div_one]) rfl (fun _ _ => rfl)
  have z0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  rw [he]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [append.while_0.after, h2]
  · simp [append.while_0.after, h1, h2, z0]
  · simp [append.while_0.after]
  · simp [append.while_0.after, h3]

/-- F2, ring. After `append` on a ring of 30 slots the new root is the tree's root and is in the ring; the ring
still has 30 slots; every slot other than the one written holds the root it held. So the 29 roots before the
overwritten one stay known. -/
theorem append_known (m : Mutation Tree) (leaf : BoundedNat (2^256)) (hroom : m.val.next_index.val < 2^20)
    (hring : m.val.roots.length = 30) :
    (append m leaf).2.val.roots.length = 30 ∧
    root (append m leaf).2.val ∈ (append m leaf).2.val.roots ∧
    ∀ j, j ≠ (append m leaf).2.val.root_at.val →
      (append m leaf).2.val.roots.getD j default = m.val.roots.getD j default := by
  obtain ⟨h1, h2, _, _⟩ := append_ring m leaf hroom
  have hlt : (BoundedNat.mod (BoundedNat.add m.val.root_at 1) (30 : BoundedNat (2^64))).val < 30 := by
    show (BoundedNat.add m.val.root_at 1).val % 30 < 30
    exact Nat.mod_lt _ (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [h2, List.length_set, hring]
  · unfold root
    rw [h1, h2]
    simp [_root_.MoveVector.borrow, List.getD_eq_getElem?_getD, hring, hlt]
    exact List.mem_iff_getElem.mpr ⟨_, by rw [List.length_set, hring]; exact hlt, by simp⟩
  · intro j hj
    rw [h1] at hj
    rw [h2]
    simp [List.getD_eq_getElem?_getD, Ne.symm hj]

/-- A returning `append` passed the `E_TREE_FULL` test (`state_tree.move:43`). -/
theorem append_aborts_room (m : Mutation Tree) (leaf : BoundedNat (2^256)) (h : append.aborts m leaf = .NoAbort) :
    m.val.next_index.val < 2^20 := by
  unfold append.aborts at h
  have c1 : BoundedNat.convert_aborts (bound_to := 2^8) (20 : BoundedNat (2^64)) = false := by decide
  have c2 : BoundedNat.shl_bounded_aborts (1 : BoundedNat (2^64))
      ((BoundedNat.convert (20 : BoundedNat (2^64))) : BoundedU8) = false := by
    simp only [BoundedNat.shl_bounded_aborts, Nat.log2_two_pow]
    decide
  simp only [c1, c2, Bool.false_eq_true, if_false] at h
  cases hlt : BoundedNat.lt m.val.next_index
      ((1 : BoundedNat (2^64)) <<< ((BoundedNat.convert (20 : BoundedNat (2^64))) : BoundedU8))
  · simp [hlt] at h
  · have := u64_lt_true hlt
    rw [levels_val] at this
    exact this

/-- A returning `mark_faulted` appended to a fault tree that had room: the book's own tree, or the new one. -/
theorem mark_faulted_room (book : Mutation essey_v4.State_book.StateBook) (leaf : BoundedNat (2^256)) (w : World)
    (hr : book.val.retired = false) (h : essey_v4.State_book.mark_faulted.aborts book leaf w = .NoAbort) :
    ((_root_.Dynamic_field.has essey_v4.State_book.FaultTreeKey book.val.id fk (marked book.val leaf w)).1 = true →
      (_root_.Dynamic_field.borrow essey_v4.State_book.FaultTreeKey FTree book.val.id fk
        (marked book.val leaf w)).1.next_index.val < 2^20) ∧
    ((_root_.Dynamic_field.has essey_v4.State_book.FaultTreeKey book.val.id fk (marked book.val leaf w)).1 = false →
      (new (marked book.val leaf w)).1.next_index.val < 2^20) := by
  have hn : (!book.val.retired) = true := by simp [hr]
  have hnw := new_world (marked book.val leaf w)
  have hv : essey_v4.State_book.check_version.aborts book.val = .NoAbort := by
    revert h
    unfold essey_v4.State_book.mark_faulted.aborts
    cases essey_v4.State_book.check_version.aborts book.val <;> simp
  unfold essey_v4.State_book.mark_faulted.aborts at h
  simp only [hv] at h
  rw [if_pos hn] at h
  unfold essey_v4.State_book.mark_faulted.aborts.cont_0 at h
  cases hb : _root_.Dynamic_field.borrow.aborts essey_v4.State_book.LeafKey essey_v4.State_book.Record book.val.id
      ({ leaf := leaf } : essey_v4.State_book.LeafKey) w
  · constructor
    · intro hh
      simp only [marked] at hh
      simp [hb, hh, essey_v4.State_book.mark_faulted.aborts.cont_0.cont_0] at h
      split at h
      · cases h
      · exact append_aborts_room _ leaf h
    · intro hh
      simp only [marked] at hh hnw
      simp [hb, hh, hnw, essey_v4.State_book.mark_faulted.aborts.cont_0.cont_0] at h
      split at h
      · split at h
        · cases h
        · split at h
          · cases h
          · have hroom := append_aborts_room _ leaf h
            simpa [marked, _root_.dynamic_field_borrow_set_same] using hroom
      · cases h
  · simp [hb] at h

open essey_v4.State_book in
/-- The fault tree `mark_faulted` appends to (`state_book.move:114-115`): the book's own, or a new tree when the book
has none yet. -/
noncomputable def treeBefore (b : StateBook) (leaf : BoundedNat (2^256)) (w : World) : FTree :=
  if (_root_.Dynamic_field.has FaultTreeKey b.id fk (marked b leaf w)).1 = true then
    (_root_.Dynamic_field.borrow FaultTreeKey FTree b.id fk (marked b leaf w)).1
  else (new (marked b leaf w)).1

open essey_v4.State_book in
/-- F2, ring, at the book. After a returning `mark_faulted` the book has a fault tree; its ring position moved one
slot on, modulo 30, the path root of the marked leaf over the siblings of the tree before was written there, every
other slot is as in the tree before, and it holds one more leaf. -/
theorem mark_faulted_tree (book : Mutation StateBook) (leaf : BoundedNat (2^256)) (w : World)
    (hr : book.val.retired = false) (h : mark_faulted.aborts book leaf w = .NoAbort) :
    (_root_.Dynamic_field.has FaultTreeKey book.val.id fk (mark_faulted book leaf w).2).1 = true ∧
      (_root_.Dynamic_field.borrow FaultTreeKey FTree book.val.id fk (mark_faulted book leaf w).2).1.root_at =
        BoundedNat.mod (BoundedNat.add (treeBefore book.val leaf w).root_at 1) (30 : BoundedNat (2^64)) ∧
      (_root_.Dynamic_field.borrow FaultTreeKey FTree book.val.id fk (mark_faulted book leaf w).2).1.roots =
        List.set (treeBefore book.val leaf w).roots
          (BoundedNat.mod (BoundedNat.add (treeBefore book.val leaf w).root_at 1) (30 : BoundedNat (2^64))).val
          (pathRoot (siblings (treeBefore book.val leaf w) (treeBefore book.val leaf w).next_index.val)
            (treeBefore book.val leaf w).next_index.val leaf) ∧
      (_root_.Dynamic_field.borrow FaultTreeKey FTree book.val.id fk (mark_faulted book leaf w).2).1.next_index =
        BoundedNat.add (treeBefore book.val leaf w).next_index 1 := by
  obtain ⟨_, m, wm, hw, hm, hwm⟩ := mark_faulted_shape book leaf w hr
  obtain ⟨hroom1, hroom2⟩ := mark_faulted_room book leaf w hr h
  have hmt : m.val = treeBefore book.val leaf w := by
    unfold treeBefore
    rcases hwm with ⟨hh, rfl⟩ | ⟨hh, rfl⟩
    · rw [if_pos hh, hm]
    · rw [if_neg (by rw [hh]; decide), hm]
      exact _root_.dynamic_field_borrow_set_same _ _ _ _
  have hroom : m.val.next_index.val < 2^20 := by
    rw [hmt]
    unfold treeBefore
    rcases hwm with ⟨hh, _⟩ | ⟨hh, _⟩
    · rw [if_pos hh]
      exact hroom1 hh
    · rw [if_neg (by rw [hh]; decide)]
      exact hroom2 hh
  obtain ⟨h1, h2, h3, _⟩ := append_ring m leaf hroom
  rw [hw]
  refine ⟨_root_.dynamic_field_has_set_same _ _ _ _, ?_, ?_, ?_⟩
  · rw [_root_.dynamic_field_borrow_set_same, h1, hmt]
  · rw [_root_.dynamic_field_borrow_set_same, h2, hmt]
  · rw [_root_.dynamic_field_borrow_set_same, h3, hmt]

open essey_v4.State_book in
/-- A returning `mark_faulted` ran on a book that is not retired (`state_book.move:162`). -/
theorem mark_faulted_not_retired (book : Mutation StateBook) (leaf : BoundedNat (2^256)) (w : World)
    (h : mark_faulted.aborts book leaf w = .NoAbort) : book.val.retired = false := by
  cases hr : book.val.retired
  · rfl
  · revert h
    unfold mark_faulted.aborts
    cases check_version.aborts book.val <;> simp [hr]

open essey_v4.State_book essey_v4.Outer in
/-- A returning `fault_inner` (`outer.move:73-78`) had its `mark_faulted` return and is that call followed by one
event. Unlike `fault_inner_returns` and `fault_inner_eq` this does not use `matches_aborts`, so its axiom footprint
has no generator literal. -/
theorem fault_inner_mark (book : Mutation StateBook) (leaf h1 : BoundedNat (2^256))
    (plain : _root_.MoveOption.MoveOption (List (BoundedNat (2^8)))) (w : World)
    (h : fault_inner.aborts book leaf h1 plain w = .NoAbort) :
    mark_faulted.aborts book leaf w = .NoAbort ∧
      fault_inner book leaf h1 plain w =
        ((mark_faulted book leaf w).1,
          _root_.Event.emit OuterFaulted ({ leaf := leaf } : OuterFaulted) (mark_faulted book leaf w).2) := by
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
    cases hma : matches_.aborts plain h1 with
    | Aborted c => simp [hma] at h
    | NoAbort =>
      simp only [hma] at h
      cases hm : matches_ plain h1
      · simp only [hm] at h
        refine ⟨by simpa using h, ?_⟩
        unfold fault_inner
        simp [hf, hm, is_faulted_world]
      · simp [hm] at h
  · simp [hf] at h

theorem fault_root_world (b : essey_v4.State_book.StateBook) (w : World) :
    (essey_v4.State_book.fault_root b w).2 = w := by
  unfold essey_v4.State_book.fault_root _root_.Dynamic_field.has _root_.Dynamic_field.borrow
  dsimp only
  split <;> rfl

theorem next_slot_ne (r : BoundedNat (2^64)) :
    (BoundedNat.mod (BoundedNat.add r 1) (30 : BoundedNat (2^64))).val ≠ r.val := by
  have hr := r.property
  have hv : (BoundedNat.mod (BoundedNat.add r 1) (30 : BoundedNat (2^64))).val = (r.val + 1) % 2^64 % 30 := by
    show (BoundedNat.add r 1).val % 30 = _
    simp [BoundedNat.add]
    rfl
  rw [hv]
  omega

/-- Writing slot 1 of a ring keeps the root in slot 0. -/
theorem contains_set_one (x node : BoundedNat (2^256)) (l : List (BoundedNat (2^256))) :
    _root_.MoveVector.contains (BoundedNat (2^256)) (List.set (x :: l) 1 node) x = true := by
  simp [_root_.MoveVector.contains]

open essey_v4.State_book essey_v4.Outer in
/-- F2, ring, at the book. The fault root read before a returning `fault_inner` is still a known fault root after
it, or it is 0, which `is_known_root` refuses (`state_tree.move:58`). A mark on a book with a fault tree writes the
next slot of its ring, never the current one. The first mark on a book makes the tree `state_tree::new` builds and
appends to it: slot 0 of the new ring holds the empty root, which is `EMPTY_FAULT_ROOT` (`Proofs.FaultEmpty.new_root`),
the constant `fault_root` reported (`state_book.move:120`), and the append writes slot 1. -/
theorem fault_inner_old_root (book : Mutation StateBook) (leaf h1 : BoundedNat (2^256))
    (plain : _root_.MoveOption.MoveOption (List (BoundedNat (2^8)))) (w : World)
    (h : fault_inner.aborts book leaf h1 plain w = .NoAbort) :
    (fault_root book.val w).1 = 0 ∨
      (is_known_fault_root book.val (fault_root book.val w).1 (fault_inner book leaf h1 plain w).2).1 = true := by
  obtain ⟨_, _, _, hr, hmf⟩ := fault_inner_returns book leaf h1 plain w h
  obtain ⟨hhas, h1', h2', _⟩ := mark_faulted_tree book leaf w hr hmf
  have hhas' : (_root_.Dynamic_field.has FaultTreeKey book.val.id fk
      (_root_.Event.emit OuterFaulted ({ leaf := leaf } : OuterFaulted) (mark_faulted book leaf w).2)).1 = true := by
    rw [← hhas]
    exact _root_.dynamic_field_has_bump_user_events _ _ _
  have hbor : (_root_.Dynamic_field.borrow FaultTreeKey FTree book.val.id fk
      (_root_.Event.emit OuterFaulted ({ leaf := leaf } : OuterFaulted) (mark_faulted book leaf w).2)).1 =
      (_root_.Dynamic_field.borrow FaultTreeKey FTree book.val.id fk (mark_faulted book leaf w).2).1 :=
    _root_.dynamic_field_borrow_bump_user_events _ _ _
  rw [fault_inner_eq book leaf h1 plain w h]
  generalize (_root_.Dynamic_field.borrow FaultTreeKey FTree book.val.id fk (mark_faulted book leaf w).2).1 = t
    at h1' h2' hbor
  have hkn : ∀ r, (is_known_fault_root book.val r
      (_root_.Event.emit OuterFaulted ({ leaf := leaf } : OuterFaulted) (mark_faulted book leaf w).2)).1 =
      essey_v4.State_tree.is_known_root t r := by
    intro r
    unfold is_known_fault_root
    simp [hhas', hbor]
  rw [hkn]
  have hneq : ∀ r : BoundedNat (2^256), r ≠ 0 → BoundedNat.neq r (0 : BoundedNat (2^256)) = true := by
    intro r hz
    show (!Nat.beq r.val (0 : BoundedNat (2^256)).val) = true
    cases hb : Nat.beq r.val (0 : BoundedNat (2^256)).val
    · rfl
    · exact absurd (BoundedNat.ext (Nat.eq_of_beq_eq_true hb)) hz
  cases hh : (_root_.Dynamic_field.has FaultTreeKey book.val.id fk w).1
  · right
    have htb : treeBefore book.val leaf w = (essey_v4.State_tree.new (marked book.val leaf w)).1 := by
      unfold treeBefore
      rw [if_neg (by rw [marked_has_fault_tree, hh]; decide)]
    rw [htb, Proofs.FaultEmpty.new_val] at h2'
    have hold : (fault_root book.val w).1 =
        essey_v4.State_book.large_uint_u256_19476726467694243150694636071195943429153087843379888650723427850220480216251 := by
      unfold fault_root
      simp [hh]
    have hz20 : Proofs.FaultEmpty.Z20 =
        essey_v4.State_book.large_uint_u256_19476726467694243150694636071195943429153087843379888650723427850220480216251 := by
      have := Proofs.FaultEmpty.new_root w
      rw [Proofs.FaultEmpty.new_val] at this
      exact this
    rw [hold]
    unfold essey_v4.State_tree.is_known_root
    rw [hneq _ Proofs.FaultEmpty.empty_root_ne, h2', ← hz20]
    simp only [if_true]
    exact contains_set_one _ _ _
  · have htb : treeBefore book.val leaf w =
        (_root_.Dynamic_field.borrow FaultTreeKey FTree book.val.id fk w).1 := by
      unfold treeBefore
      rw [if_pos (by rw [marked_has_fault_tree]; exact hh), marked_fault_tree]
    rw [htb] at h1' h2'
    have hold : (fault_root book.val w).1 = essey_v4.State_tree.root
        (_root_.Dynamic_field.borrow FaultTreeKey FTree book.val.id fk w).1 := by
      unfold fault_root
      simp [hh]
    generalize (_root_.Dynamic_field.borrow FaultTreeKey FTree book.val.id fk w).1 = t0 at h1' h2' hold
    rw [hold]
    by_cases hz : essey_v4.State_tree.root t0 = 0
    · left
      exact hz
    · right
      have hin : t0.root_at.val < t0.roots.length := by
        refine Nat.lt_of_not_le (fun hge => hz ?_)
        unfold essey_v4.State_tree.root
        simp [_root_.MoveVector.borrow, List.getD_eq_getElem?_getD, hge]
        rfl
      have hroot : essey_v4.State_tree.root t0 = t0.roots[t0.root_at.val] := by
        unfold essey_v4.State_tree.root
        simp [_root_.MoveVector.borrow, List.getD_eq_getElem?_getD, hin]
      have hc : _root_.MoveVector.contains (BoundedNat (2^256)) t.roots (essey_v4.State_tree.root t0) = true := by
        rw [h2', hroot]
        refine List.contains_iff_mem.mpr (List.mem_iff_getElem.mpr
          ⟨t0.root_at.val, by rw [List.length_set]; exact hin, ?_⟩)
        exact List.getElem_set_ne (next_slot_ne t0.root_at) _
      unfold essey_v4.State_tree.is_known_root
      simp only [hneq _ hz, if_true, hc]

open essey_v4.State_book essey_v4.Outer in
/-- F1, membership. After a returning `fault_inner` the book's fault root is the path root of the marked leaf, at
index `next_index` of the fault tree before the mark, over that tree's siblings (`pathRoot`, `siblings`): the leaf is
a member under the new fault root. The tree before is the book's fault tree, or `state_tree::new()` when it had none
(`treeBefore`). Its ring must have the 30 slots every tree `state_tree::new` builds has (`Proofs.FaultEmpty.new_val`)
and `append` keeps (`append_known`); `fault_inner_member_first` discharges it for the first mark. -/
theorem fault_inner_member (book : Mutation StateBook) (leaf h1 : BoundedNat (2^256))
    (plain : _root_.MoveOption.MoveOption (List (BoundedNat (2^8)))) (w : World)
    (h : fault_inner.aborts book leaf h1 plain w = .NoAbort) (hring : (treeBefore book.val leaf w).roots.length = 30) :
    (fault_root (fault_inner book leaf h1 plain w).1.val (fault_inner book leaf h1 plain w).2).1 =
      pathRoot (siblings (treeBefore book.val leaf w) (treeBefore book.val leaf w).next_index.val)
        (treeBefore book.val leaf w).next_index.val leaf := by
  obtain ⟨hmf, heq⟩ := fault_inner_mark book leaf h1 plain w h
  have hr := mark_faulted_not_retired book leaf w hmf
  obtain ⟨hhas, h1', h2', _⟩ := mark_faulted_tree book leaf w hr hmf
  rw [heq]
  dsimp only
  rw [(mark_faulted_shape book leaf w hr).1]
  have hhas' : (_root_.Dynamic_field.has FaultTreeKey book.val.id fk
      (_root_.Event.emit OuterFaulted ({ leaf := leaf } : OuterFaulted) (mark_faulted book leaf w).2)).1 = true := by
    rw [← hhas]
    exact _root_.dynamic_field_has_bump_user_events _ _ _
  have hbor : (_root_.Dynamic_field.borrow FaultTreeKey FTree book.val.id fk
      (_root_.Event.emit OuterFaulted ({ leaf := leaf } : OuterFaulted) (mark_faulted book leaf w).2)).1 =
      (_root_.Dynamic_field.borrow FaultTreeKey FTree book.val.id fk (mark_faulted book leaf w).2).1 :=
    _root_.dynamic_field_borrow_bump_user_events _ _ _
  have hfr : (fault_root book.val
      (_root_.Event.emit OuterFaulted ({ leaf := leaf } : OuterFaulted) (mark_faulted book leaf w).2)).1 =
      essey_v4.State_tree.root
        (_root_.Dynamic_field.borrow FaultTreeKey FTree book.val.id fk (mark_faulted book leaf w).2).1 := by
    unfold fault_root
    simp [hhas', hbor]
  rw [hfr]
  generalize (_root_.Dynamic_field.borrow FaultTreeKey FTree book.val.id fk (mark_faulted book leaf w).2).1 = t
    at h1' h2'
  generalize treeBefore book.val leaf w = tb at h1' h2' hring ⊢
  have hk : (BoundedNat.mod (BoundedNat.add tb.root_at 1) (30 : BoundedNat (2^64))).val < 30 := by
    show (BoundedNat.add tb.root_at 1).val % 30 < 30
    exact Nat.mod_lt _ (by decide)
  unfold essey_v4.State_tree.root
  rw [h1', h2']
  simp [_root_.MoveVector.borrow, List.getD_eq_getElem?_getD, hring, hk]

open essey_v4.State_book essey_v4.Outer in
/-- F1, membership, for the first mark on a book: the fault root after it is the path root of the leaf at index 0
of `state_tree::new()`, with nothing assumed. -/
theorem fault_inner_member_first (book : Mutation StateBook) (leaf h1 : BoundedNat (2^256))
    (plain : _root_.MoveOption.MoveOption (List (BoundedNat (2^8)))) (w : World)
    (h : fault_inner.aborts book leaf h1 plain w = .NoAbort)
    (hnone : (_root_.Dynamic_field.has FaultTreeKey book.val.id fk w).1 = false) :
    (fault_root (fault_inner book leaf h1 plain w).1.val (fault_inner book leaf h1 plain w).2).1 =
      pathRoot (siblings (essey_v4.State_tree.new w).1 0) 0 leaf := by
  have htb : treeBefore book.val leaf w = (essey_v4.State_tree.new w).1 := by
    unfold treeBefore
    rw [if_neg (by rw [marked_has_fault_tree, hnone]; decide), Proofs.FaultEmpty.new_val, Proofs.FaultEmpty.new_val]
  have hm := fault_inner_member book leaf h1 plain w h (by rw [htb, Proofs.FaultEmpty.new_val]; rfl)
  rw [hm, htb, Proofs.FaultEmpty.new_val]
  rfl

/-- A tree `append` can take one more leaf: 20 canonical `zeros` and `filled` nodes, a ring of 30 slots. -/
def TreeOk (t : Tree) : Prop :=
  20 ≤ t.zeros.length ∧ 20 ≤ t.filled.length ∧ 30 ≤ t.roots.length ∧
    (∀ x ∈ t.zeros, x.val < PoseidonBn254.fieldModulus) ∧ (∀ x ∈ t.filled, x.val < PoseidonBn254.fieldModulus)

theorem hash_pair_lt (a b : BoundedNat (2^256)) : (hash_pair a b).val < PoseidonBn254.fieldModulus :=
  poseidon_lt _

theorem hash_pair_aborts (a b : BoundedNat (2^256)) (ha : a.val < PoseidonBn254.fieldModulus)
    (hb : b.val < PoseidonBn254.fieldModulus) : hash_pair.aborts a b = .NoAbort := by
  have h : _root_.Poseidon.poseidon_bn254.aborts [a, b] = false :=
    poseidon_aborts _ (by simp) (by simp) (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hb
        · cases hx)
  show (if _root_.Poseidon.poseidon_bn254.aborts [a, b] = true then
    Abort.AbortResult.Aborted ({ code := (0 : BoundedNat (2^64)) : Abort.AbortCode }) else .NoAbort) = .NoAbort
  rw [if_neg (Bool.eq_false_iff.mp h)]

theorem getD_lt (l : List (BoundedNat (2^256))) (i : Nat) (hi : i < l.length)
    (h : ∀ x ∈ l, x.val < PoseidonBn254.fieldModulus) : (l.getD i default).val < PoseidonBn254.fieldModulus := by
  have hm := h _ (List.getElem_mem hi)
  simpa [List.getD_eq_getElem?_getD, hi] using hm

theorem append_aborts_loop (idx : BoundedNat (2^64)) (hidx : idx.val + 1 < 2^64) :
    ∀ (n : Nat) (m : Mutation Tree) (i : BoundedNat (2^64)) (node : BoundedNat (2^256)) (pos : BoundedNat (2^64)),
      20 - i.val ≤ n → TreeOk m.val → m.val.root_at.val + 1 < 2^64 → node.val < PoseidonBn254.fieldModulus →
      append.aborts.while_0 m i node pos idx = .NoAbort := by
  have hend : ∀ (m : Mutation Tree) (i : BoundedNat (2^64)) (node : BoundedNat (2^256)) (pos : BoundedNat (2^64)),
      TreeOk m.val → m.val.root_at.val + 1 < 2^64 → append.aborts.while_0.after m i node pos idx = .NoAbort := by
    intro m i node pos hok hra
    have h1 := u64_add_aborts m.val.root_at 1 hra
    have h2 : BoundedNat.mod_aborts (BoundedNat.add m.val.root_at 1) (30 : BoundedNat (2^64)) = false := rfl
    have h3 : _root_.MoveVector.borrow.aborts (BoundedNat (2^256)) m.val.roots
        (BoundedNat.mod (BoundedNat.add m.val.root_at 1) (30 : BoundedNat (2^64))) = false := by
      have hlt : (BoundedNat.mod (BoundedNat.add m.val.root_at 1) (30 : BoundedNat (2^64))).val < 30 := by
        show (BoundedNat.add m.val.root_at 1).val % 30 < 30
        exact Nat.mod_lt _ (by decide)
      have := hok.2.2.1
      simp [_root_.MoveVector.borrow.aborts]
      omega
    have h4 := u64_add_aborts idx 1 hidx
    unfold append.aborts.while_0.after
    simp [h1, h2, h3, h4]
  intro n
  induction n with
  | zero =>
    intro m i node pos hn hok hra hnode
    rw [append.aborts.while_0.eq_1]
    have hlt : BoundedNat.lt i (20 : BoundedNat (2^64)) = false := nat_blt_eq_false (by show ¬ i.val < 20; omega)
    simp only [append.aborts.while_0_step, hlt, Bool.false_eq_true, if_false]
    exact hend m i node pos hok hra
  | succ n ih =>
    intro m i node pos hn hok hra hnode
    rw [append.aborts.while_0.eq_1]
    cases hlt : BoundedNat.lt i (20 : BoundedNat (2^64))
    · simp only [append.aborts.while_0_step, hlt, Bool.false_eq_true, if_false]
      exact hend m i node pos hok hra
    · have hi : i.val < 20 := u64_lt_true hlt
      obtain ⟨hz, hf, hro, hza, hfa⟩ := hok
      have hstep : 20 - (BoundedNat.add i 1).val ≤ n := by
        rw [u64_add_one_val i (by omega)]
        omega
      have m2 : BoundedNat.mod_aborts pos (2 : BoundedNat (2^64)) = false := rfl
      have a1 := u64_add_aborts i 1 (by show i.val + 1 < 2^64; omega)
      have bf : _root_.MoveVector.borrow.aborts (BoundedNat (2^256)) m.val.filled i = false := by
        simp [_root_.MoveVector.borrow.aborts]
        omega
      have bz : _root_.MoveVector.borrow.aborts (BoundedNat (2^256)) m.val.zeros i = false := by
        simp [_root_.MoveVector.borrow.aborts]
        omega
      cases hpar : BoundedNat.eq (BoundedNat.mod pos (2 : BoundedNat (2^64))) (0 : BoundedNat (2^64))
      · have hh := hash_pair_aborts (_root_.MoveVector.borrow (BoundedNat (2^256)) m.val.filled i) node
          (getD_lt _ _ (by omega) hfa) hnode
        simp only [append.aborts.while_0_step, hlt, m2, hpar, bf, hh, append.aborts.while_0.cont_0, a1, if_true,
          Bool.false_eq_true, if_false]
        exact ih _ _ _ _ hstep ⟨hz, hf, hro, hza, hfa⟩ hra (hash_pair_lt _ _)
      · have hh := hash_pair_aborts node (_root_.MoveVector.borrow (BoundedNat (2^256)) m.val.zeros i) hnode
          (getD_lt _ _ (by omega) hza)
        simp only [append.aborts.while_0_step, hlt, m2, hpar, bf, bz, hh, append.aborts.while_0.cont_0, a1,
          if_true, Bool.false_eq_true, if_false, Prover.Mutation.Mutation.val_borrowField,
          Prover.Mutation.Mutation.val_set]
        refine ih _ _ _ _ hstep ⟨hz, ?_, hro, hza, ?_⟩ hra (hash_pair_lt _ _)
        · show 20 ≤ (List.set m.val.filled i.val node).length
          rw [List.length_set]
          exact hf
        · intro x hx
          rcases List.mem_or_eq_of_mem_set hx with hx | rfl
          · exact hfa x hx
          · exact hnode

/-- `append` returns on a well-formed tree with room and a canonical leaf (`state_tree.move:41-56`). -/
theorem append_aborts_ok (m : Mutation Tree) (leaf : BoundedNat (2^256)) (hok : TreeOk m.val)
    (hroom : m.val.next_index.val < 2^20) (hra : m.val.root_at.val + 1 < 2^64)
    (hleaf : leaf.val < PoseidonBn254.fieldModulus) : append.aborts m leaf = .NoAbort := by
  have c1 : BoundedNat.convert_aborts (bound_to := 2^8) (20 : BoundedNat (2^64)) = false := by decide
  have c2 : BoundedNat.shl_bounded_aborts (1 : BoundedNat (2^64))
      ((BoundedNat.convert (20 : BoundedNat (2^64))) : BoundedU8) = false := by
    simp only [BoundedNat.shl_bounded_aborts, Nat.log2_two_pow]
    decide
  have hlt : BoundedNat.lt m.val.next_index
      ((1 : BoundedNat (2^64)) <<< ((BoundedNat.convert (20 : BoundedNat (2^64))) : BoundedU8)) = true :=
    nat_blt_eq_true (by rw [levels_val]; exact hroom)
  unfold append.aborts
  simp only [c1, c2, hlt, Bool.false_eq_true, if_false, if_true]
  exact append_aborts_loop _ (by omega) 20 m 0 leaf _ (by show 20 - 0 ≤ 20; omega) hok hra hleaf

open essey_v4.State_book essey_v4.Outer in
/-- F1, liveness. `fault_inner` returns when the leaf has an unmarked record, the plaintext does not match, the book is
at the code version and not retired, and its fault tree is well formed with room. So the theorems about a returning call are not vacuous.
The other aborts of `mark_faulted` (retired book 47015, full tree 47001, a first mark's `state_tree::new`) are not
expanded beyond `mark_faulted.aborts`. -/
theorem fault_inner_returns_ok (book : Mutation StateBook) (leaf h1 : BoundedNat (2^256))
    (plain : _root_.MoveOption.MoveOption (List (BoundedNat (2^8)))) (w : World)
    (hrec : HasRecord book.val leaf w) (hnf : (is_faulted book.val leaf w).1 = false)
    (hm : matches_ plain h1 = false) (hv : check_version.aborts book.val = .NoAbort) (hr : book.val.retired = false)
    (htree : _root_.Dynamic_field.borrow.aborts FaultTreeKey FTree book.val.id fk w = false)
    (hok : TreeOk (_root_.Dynamic_field.borrow FaultTreeKey FTree book.val.id fk w).1)
    (hroom : (_root_.Dynamic_field.borrow FaultTreeKey FTree book.val.id fk w).1.next_index.val < 2^20)
    (hra : (_root_.Dynamic_field.borrow FaultTreeKey FTree book.val.id fk w).1.root_at.val + 1 < 2^64)
    (hleaf : leaf.val < PoseidonBn254.fieldModulus) :
    fault_inner.aborts book leaf h1 plain w = .NoAbort := by
  rw [fault_inner_aborts_eq book leaf h1 plain w hrec]
  simp only [hnf, hm, Bool.false_eq_true, if_false]
  have hn : (!book.val.retired) = true := by simp [hr]
  have hvc : _root_.Dynamic_field.value_code FaultTreeKey book.val.id fk w =
      some (inferInstance : HasCode _root_.TyCode FTree).code := by
    unfold _root_.Dynamic_field.borrow.aborts _root_.Dynamic_field.has_with_type at htree
    simpa using htree
  have hvm : _root_.Dynamic_field.value_code FaultTreeKey book.val.id fk (marked book.val leaf w) =
      some (inferInstance : HasCode _root_.TyCode FTree).code := by
    unfold marked
    rw [value_code_set_other (K := FaultTreeKey) (K' := LeafKey) (by decide)]
    exact hvc
  have hh : (_root_.Dynamic_field.has FaultTreeKey book.val.id fk (marked book.val leaf w)).1 = true := by
    rw [_root_.DynamicFieldEffects.has_eq_value_code_isSome, hvm]
    rfl
  have hba : _root_.Dynamic_field.borrow.aborts FaultTreeKey FTree book.val.id fk (marked book.val leaf w) = false := by
    unfold _root_.Dynamic_field.borrow.aborts _root_.Dynamic_field.has_with_type
    simp [hvm]
  have hbt := marked_fault_tree book.val leaf w
  rw [← hbt] at hok hroom hra
  unfold HasRecord at hrec
  simp only [marked] at hh hba hok hroom hra
  unfold mark_faulted.aborts
  simp only [hv]
  rw [if_pos hn]
  unfold mark_faulted.aborts.cont_0
  simp [hrec, hh, mark_faulted.aborts.cont_0.cont_0]
  rw [if_neg (Bool.eq_false_iff.mp hba)]
  exact append_aborts_ok _ leaf hok hroom hra hleaf

open essey_v4.State_book essey_v4.Outer in
/-- A state of the model in which `fault_inner` returns: one unmarked record for leaf 0, no plaintext, and a fault
tree of zero nodes with an empty ring. -/
theorem fault_inner_returns_somewhere :
    ∃ (book : Mutation StateBook) (leaf h1 : BoundedNat (2^256))
      (plain : _root_.MoveOption.MoveOption (List (BoundedNat (2^8)))) (w : World),
      fault_inner.aborts book leaf h1 plain w = .NoAbort := by
  let t : FTree :=
    { zeros := (List.replicate 20 0), filled := (List.replicate 20 0), roots := (List.replicate 30 0),
      root_at := (0 : BoundedNat (2^64)), next_index := (0 : BoundedNat (2^64)) }
  let b : StateBook := { (default : StateBook) with version := 1 }
  let w0 : World := _root_.Dynamic_field.set LeafKey Record b.id ({ leaf := 0 } : LeafKey) (default : Record)
    (default : World)
  let w : World := _root_.Dynamic_field.set FaultTreeKey FTree b.id fk t w0
  have hbt : (_root_.Dynamic_field.borrow FaultTreeKey FTree b.id fk w).1 = t :=
    _root_.dynamic_field_borrow_set_same _ _ _ _
  have hz : ∀ x ∈ List.replicate 20 (0 : BoundedNat (2^256)), x.val < PoseidonBn254.fieldModulus := by
    intro x hx
    rw [(List.mem_replicate.mp hx).2]
    exact modulus_pos
  refine ⟨@Prover.Mutation.Mutation.ofLocal AnyKey _ 0 b, 0, 0, ⟨[]⟩, w, ?_⟩
  refine fault_inner_returns_ok _ 0 0 _ w ?_ ?_ rfl rfl rfl ?_ ?_ ?_ ?_ modulus_pos
  · unfold HasRecord _root_.Dynamic_field.borrow.aborts _root_.Dynamic_field.has_with_type
    have hc : _root_.Dynamic_field.value_code LeafKey b.id ({ leaf := 0 } : LeafKey) w =
        some (inferInstance : HasCode _root_.TyCode Record).code := by
      show _root_.Dynamic_field.value_code LeafKey b.id ({ leaf := 0 } : LeafKey)
        (_root_.Dynamic_field.set FaultTreeKey FTree b.id fk t w0) = _
      rw [value_code_set_other (K := LeafKey) (K' := FaultTreeKey) (by decide)]
      exact _root_.DynamicFieldEffects.value_code_set_same _ _ _ _
    simp [hc]
  · show (_root_.Dynamic_field.borrow LeafKey Record b.id ({ leaf := 0 } : LeafKey)
      (_root_.Dynamic_field.set FaultTreeKey FTree b.id fk t w0)).1.faulted = false
    rw [borrow_set_other (K := LeafKey) (K' := FaultTreeKey) (by decide)]
    show (_root_.Dynamic_field.borrow LeafKey Record b.id ({ leaf := 0 } : LeafKey)
      (_root_.Dynamic_field.set LeafKey Record b.id ({ leaf := 0 } : LeafKey) (default : Record)
        (default : World))).1.faulted = false
    rw [_root_.dynamic_field_borrow_set_same]
    rfl
  · have := _root_.DynamicFieldEffects.has_with_type_set_same (K := FaultTreeKey) (V := FTree) b.id fk t w0
    unfold _root_.Dynamic_field.borrow.aborts
    show (!(_root_.Dynamic_field.has_with_type FaultTreeKey FTree b.id fk w).1) = false
    rw [this]
    rfl
  · show TreeOk (_root_.Dynamic_field.borrow FaultTreeKey FTree b.id fk w).1
    rw [hbt]
    exact ⟨by simp [t], by simp [t], by simp [t], hz, hz⟩
  · show (_root_.Dynamic_field.borrow FaultTreeKey FTree b.id fk w).1.next_index.val < 2^20
    rw [hbt]
    decide
  · show (_root_.Dynamic_field.borrow FaultTreeKey FTree b.id fk w).1.root_at.val + 1 < 2^64
    rw [hbt]
    decide

open essey_v4.State_book in
/-- P1-2. The book's fault-tree ring has the 30 slots `state_tree::new` builds (`ROOT_HISTORY`,
`state_tree.move:9`, `:71-74`) whenever the book has a fault tree. -/
def FaultRingValid (b : StateBook) (w : World) : Prop :=
  (_root_.Dynamic_field.has FaultTreeKey b.id fk w).1 = true →
    (_root_.Dynamic_field.borrow FaultTreeKey FTree b.id fk w).1.roots.length = 30

/-- Base: `state_tree::new` (`state_tree.move:21-28`) builds a ring of 30 slots. -/
theorem new_roots_length (w : World) : (new w).1.roots.length = 30 := by
  unfold new
  rcases hz : zero_leaf w with ⟨z, w1⟩
  simp only [Prover.Mutation.Mutation.val_ofLocal]
  have e : _root_.MoveVector.push_back (BoundedNat (2^256)) (_root_.MoveVector.empty (BoundedNat (2^256))) z =
      (List.range ((0 : BoundedNat (2^64)).val + 1)).map (Proofs.FaultEmpty.hiter z) := rfl
  rw [e, Proofs.FaultEmpty.new_loop z w1 19 0 (by decide) (by decide)]
  show (empty_roots.while_0 0 [] (_root_.MoveVector.borrow (BoundedNat (2^256))
    ((List.range 20).map (Proofs.FaultEmpty.hiter z)) (BoundedNat.sub 20 1))).length = 30
  generalize _root_.MoveVector.borrow (BoundedNat (2^256)) ((List.range 20).map (Proofs.FaultEmpty.hiter z))
    (BoundedNat.sub 20 1) = top
  rw [show ([] : List (BoundedNat (2^256))) =
    (List.range (0 : BoundedNat (2^64)).val).map (fun j => if j = 0 then hash_pair top top else 0) from rfl,
    Proofs.FaultEmpty.roots_loop top 30 0 (by decide) (by decide)]
  simp

open essey_v4.State_book in
/-- Base: a book with no fault tree satisfies the invariant. -/
theorem no_fault_tree_valid (b : StateBook) (w : World)
    (h : (_root_.Dynamic_field.has FaultTreeKey b.id fk w).1 = false) : FaultRingValid b w := by
  intro hh
  rw [h] at hh
  cases hh

open essey_v4.State_book in
/-- The tree `mark_faulted` appends to has 30 ring slots on a book that satisfies the invariant: the book's own fault
tree, or `state_tree::new()` when it has none. This discharges `fault_inner_member`'s `hring`. -/
theorem treeBefore_ring (b : StateBook) (leaf : BoundedNat (2^256)) (w : World) (hv : FaultRingValid b w) :
    (treeBefore b leaf w).roots.length = 30 := by
  unfold treeBefore
  split
  · rename_i hh
    rw [marked_fault_tree]
    exact hv (by rw [← marked_has_fault_tree b leaf w]; exact hh)
  · exact new_roots_length _

open essey_v4.State_book in
/-- Step: a returning `mark_faulted` keeps the invariant. It appends to the tree before, and `append` only overwrites
one ring slot (`state_tree.move:53`), so the ring keeps its 30 slots. -/
theorem mark_faulted_ring_valid (book : Mutation StateBook) (leaf : BoundedNat (2^256)) (w : World)
    (h : mark_faulted.aborts book leaf w = .NoAbort) (hv : FaultRingValid book.val w) :
    FaultRingValid (mark_faulted book leaf w).1.val (mark_faulted book leaf w).2 := by
  have hr := mark_faulted_not_retired book leaf w h
  obtain ⟨_, _, h2, _⟩ := mark_faulted_tree book leaf w hr h
  rw [(mark_faulted_shape book leaf w hr).1]
  intro _
  rw [h2, List.length_set]
  exact treeBefore_ring book.val leaf w hv

open essey_v4.State_book essey_v4.Outer in
/-- Step: a returning `fault_inner` keeps the invariant (its `mark_faulted`, then an event). -/
theorem fault_inner_ring_valid (book : Mutation StateBook) (leaf h1 : BoundedNat (2^256))
    (plain : _root_.MoveOption.MoveOption (List (BoundedNat (2^8)))) (w : World)
    (h : fault_inner.aborts book leaf h1 plain w = .NoAbort) (hv : FaultRingValid book.val w) :
    FaultRingValid (fault_inner book leaf h1 plain w).1.val (fault_inner book leaf h1 plain w).2 := by
  obtain ⟨hmf, heq⟩ := fault_inner_mark book leaf h1 plain w h
  have hm := mark_faulted_ring_valid book leaf w hmf hv
  have hb := (mark_faulted_shape book leaf w (mark_faulted_not_retired book leaf w hmf)).1
  rw [hb] at hm
  rw [heq]
  show FaultRingValid (mark_faulted book leaf w).1.val
    (_root_.Event.emit OuterFaulted ({ leaf := leaf } : OuterFaulted) (mark_faulted book leaf w).2)
  rw [hb]
  intro hh
  have e1 : (_root_.Dynamic_field.has FaultTreeKey book.val.id fk
      (_root_.Event.emit OuterFaulted ({ leaf := leaf } : OuterFaulted) (mark_faulted book leaf w).2)).1 =
      (_root_.Dynamic_field.has FaultTreeKey book.val.id fk (mark_faulted book leaf w).2).1 :=
    _root_.dynamic_field_has_bump_user_events _ _ _
  have e2 : (_root_.Dynamic_field.borrow FaultTreeKey FTree book.val.id fk
      (_root_.Event.emit OuterFaulted ({ leaf := leaf } : OuterFaulted) (mark_faulted book leaf w).2)).1 =
      (_root_.Dynamic_field.borrow FaultTreeKey FTree book.val.id fk (mark_faulted book leaf w).2).1 :=
    _root_.dynamic_field_borrow_bump_user_events _ _ _
  rw [e2]
  exact hm (by rw [← e1]; exact hh)

open essey_v4.State_book in
/-- Frame: a change that keeps the book's id and, under it, the fault-tree field's presence and value keeps the
invariant. Every `state_book.move` step other than `mark_faulted` is such a change (`Proofs.FaultFrame`). -/
theorem ring_valid_of_frame {b b' : StateBook} {w w' : World} (hid : b'.id = b.id)
    (hh : (_root_.Dynamic_field.has FaultTreeKey b.id fk w').1 = (_root_.Dynamic_field.has FaultTreeKey b.id fk w).1)
    (hb : (_root_.Dynamic_field.borrow FaultTreeKey FTree b.id fk w').1 =
      (_root_.Dynamic_field.borrow FaultTreeKey FTree b.id fk w).1)
    (hv : FaultRingValid b w) : FaultRingValid b' w' := by
  intro h
  rw [hid] at h ⊢
  rw [hb]
  exact hv (by rw [← hh]; exact h)

open essey_v4.State_book in
theorem ring_valid_of_same {b b' : StateBook} {w w' : World} (hid : b'.id = b.id)
    (h : Proofs.FaultFrame.SameFault w w') (hv : FaultRingValid b w) : FaultRingValid b' w' :=
  ring_valid_of_frame hid (Proofs.FaultFrame.sameFault_has _ _ h) (Proofs.FaultFrame.sameFault_borrow _ _ h) hv

open essey_v4.State_book essey_v4.Outer in
/-- Book states reachable from one with no fault tree: by returning calls of the `state_book.move` functions that
take `&mut StateBook` (the constructors of `Proofs.BookSpend.Step` less `outside`, which
`formal/tools/check-book-step-complete.sh` checks against the compiled package), of `outer::fault_inner`, and by
changes outside `state_book.move` that keep every fault-tree field (`outside`; the key is private to that module). -/
inductive FaultReach : StateBook × World → Prop
  | start (b : StateBook) (w : World) (h : (_root_.Dynamic_field.has FaultTreeKey b.id fk w).1 = false) :
      FaultReach (b, w)
  | set_retired {cap : BookAdminCap} {book : Mutation StateBook} {retired : Bool} {w : World}
      (hr : FaultReach (book.val, w)) : FaultReach ((set_retired cap book retired).val, w)
  | migrate {cap : BookAdminCap} {book : Mutation StateBook} {w : World} (hr : FaultReach (book.val, w))
      (h : migrate.aborts cap book = .NoAbort) : FaultReach ((migrate cap book).val, w)
  | roll {book : Mutation StateBook} {w : World} (hr : FaultReach (book.val, w)) (h : roll.aborts book w = .NoAbort) :
      FaultReach ((roll book w).1.val, (roll book w).2)
  | apply {book : Mutation StateBook} {root n leaf : BoundedNat (2^256)} {d : List (BoundedNat (2^256))}
      {h1 : BoundedNat (2^256)} {o : _root_.seal_.Bf_hmac_encryption.EncryptedObject} {ext : BoundedNat (2^256)}
      {w : World} (hr : FaultReach (book.val, w)) (h : apply_.aborts book root n leaf d h1 o ext w = .NoAbort) :
      FaultReach ((apply_ book root n leaf d h1 o ext w).2.1.val, (apply_ book root n leaf d h1 o ext w).2.2)
  | mark_faulted {book : Mutation StateBook} {leaf : BoundedNat (2^256)} {w : World} (hr : FaultReach (book.val, w))
      (h : mark_faulted.aborts book leaf w = .NoAbort) :
      FaultReach ((mark_faulted book leaf w).1.val, (mark_faulted book leaf w).2)
  | imt_hint {book : Mutation StateBook} {low : BoundedNat (2^64)} {w : World} (hr : FaultReach (book.val, w))
      (h : imt_hint.aborts book low w = .NoAbort) : FaultReach ((imt_hint book low w).1.val, (imt_hint book low w).2)
  | fault_inner {book : Mutation StateBook} {leaf h1 : BoundedNat (2^256)}
      {plain : _root_.MoveOption.MoveOption (List (BoundedNat (2^8)))} {w : World} (hr : FaultReach (book.val, w))
      (h : fault_inner.aborts book leaf h1 plain w = .NoAbort) :
      FaultReach ((fault_inner book leaf h1 plain w).1.val, (fault_inner book leaf h1 plain w).2)
  | outside {b : StateBook} {w w' : World} (hr : FaultReach (b, w)) (h : Proofs.FaultFrame.SameFault w w') :
      FaultReach (b, w')

/-- P1-2: every reachable book state has a 30-slot fault ring. -/
theorem FaultReach.valid {s : essey_v4.State_book.StateBook × World} (h : FaultReach s) : FaultRingValid s.1 s.2 := by
  induction h with
  | start b w h => exact no_fault_tree_valid b w h
  | @set_retired cap book retired _ _ ih =>
    exact ring_valid_of_same (Proofs.BookSpend.set_retired_id cap book retired) rfl ih
  | @migrate cap book _ _ h ih => exact ring_valid_of_same (Proofs.BookSpend.migrate_id cap book h) rfl ih
  | roll _ h ih =>
    exact ring_valid_of_same (Proofs.FaultFrame.roll_fault _ _ h).1 (Proofs.FaultFrame.roll_fault _ _ h).2 ih
  | apply _ h ih =>
    exact ring_valid_of_same (Proofs.FaultFrame.apply_fault _ _ _ _ _ _ _ _ _ h).1
      (Proofs.FaultFrame.apply_fault _ _ _ _ _ _ _ _ _ h).2 ih
  | mark_faulted _ h ih => exact mark_faulted_ring_valid _ _ _ h ih
  | imt_hint _ _ ih =>
    exact ring_valid_of_same (Proofs.FaultFrame.imt_hint_fault _ _ _).1 (Proofs.FaultFrame.imt_hint_fault _ _ _).2 ih
  | fault_inner _ h ih => exact fault_inner_ring_valid _ _ _ _ _ h ih
  | outside _ h ih => exact ring_valid_of_same rfl h ih

end Proofs.FaultRing
