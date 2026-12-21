import Proofs.PoolInv

/-! `roll_tree` (`pool.move:636-648`) and the note tree: a call that returns moves the pool to the next tree number,
starts an empty active tree (`Proofs.PoolInv.roll_tree_cap`), and keeps every root `known_root` accepted before it,
so a note of a rolled tree stays spendable. -/
namespace Proofs.RollTree

open essey_v4_pool.Pool Proofs.PoolFrame Proofs.PoolTree Proofs.PoolAdmin Proofs.PoolInv
open essey_v4_pool.Merkle_tree (Tree)

variable (t : Type) [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t]

/-- A remove under one key type leaves the presence check of every key of another type as it was. -/
theorem has_remove_other_type {K1 K2 V : Type} [hk1 : HasCode _root_.TyCode K1] [hk2 : HasCode _root_.TyCode K2]
    [DecidableEq K1] [DecidableEq K2] [HasCode _root_.TyCode V] [Inhabited V] (ru wu : _root_.Object.UID) (k1 : K1)
    (k2 : K2) (w : World) (hne : hk1.code ≠ hk2.code) :
    (_root_.Dynamic_field.has K1 ru k1 (_root_.Dynamic_field.remove K2 V wu k2 w).2).1 =
      (_root_.Dynamic_field.has K1 ru k1 w).1 := by
  unfold _root_.Dynamic_field.has _root_.Dynamic_field.remove
  simp only
  apply ListFacts.any_filter_not_of_disjoint
  intro entry hr
  rcases Bool.and_eq_true_iff.mp hr with ⟨_, h2⟩
  simp [keyMatches_other_type entry.2 k1 k2 hne h2]

/-- An `OldRootKey` field present stays present when one more is added. -/
theorem old_root_set (uid uid' : _root_.Object.UID) (r : BoundedNat (2^256)) (k : OldRootKey) (v : Bool) (w : World)
    (h : (_root_.Dynamic_field.has OldRootKey uid { root := r } w).1 = true) :
    (_root_.Dynamic_field.has OldRootKey uid { root := r }
      (_root_.Dynamic_field.set OldRootKey Bool uid' k v w)).1 = true := by
  by_cases e : ({ root := r } : OldRootKey) = k
  · by_cases hu : _root_.Dynamic_field.uidKey uid = _root_.Dynamic_field.uidKey uid'
    · subst e
      unfold _root_.Dynamic_field.has _root_.Dynamic_field.set
      have hp := BagFacts.keyMatches_pack (U := _root_.TyCode) ({ root := r } : OldRootKey) v
      simp only [List.any_cons, hu, beq_self_eq_true, Bool.true_and]
      rw [hp]
      rfl
    · rw [dynamic_field_has_set_uid_ne uid' uid k { root := r } v w hu]
      exact h
  · rw [DynamicFieldEffects.has_set_key_ne _ _ _ _ _ _ e]
    exact h

/-- `merkle_tree::is_known_root`'s loop finds `r` only at a slot below 30 that holds it. -/
theorem known_loop : ∀ (n : Nat) (i : BoundedNat (2^64)) (tr : Tree) (r : BoundedNat (2^256)), 30 - i.val ≤ n →
    essey_v4_pool.Merkle_tree.is_known_root.while_0 i tr r = true →
    ∃ j : BoundedNat (2^64), i.val ≤ j.val ∧ j.val < 30 ∧
      _root_.MoveVector.borrow (BoundedNat (2^256)) tr.roots j = r := by
  intro n
  induction n with
  | zero =>
    intro i tr r hn h
    rw [essey_v4_pool.Merkle_tree.is_known_root.while_0.eq_1] at h
    have hlt : BoundedNat.lt i (30 : BoundedNat (2^64)) = false := by
      cases hc : BoundedNat.lt i (30 : BoundedNat (2^64))
      · rfl
      · have := lt_val hc
        have h30 : (30 : BoundedNat (2^64)).val = 30 := rfl
        omega
    simp [hlt, essey_v4_pool.Merkle_tree.is_known_root.while_0.after] at h
  | succ n ih =>
    intro i tr r hn h
    rw [essey_v4_pool.Merkle_tree.is_known_root.while_0.eq_1] at h
    cases hlt : BoundedNat.lt i (30 : BoundedNat (2^64)) with
    | false => simp [hlt, essey_v4_pool.Merkle_tree.is_known_root.while_0.after] at h
    | true =>
      have hi := lt_val hlt
      have h30 : (30 : BoundedNat (2^64)).val = 30 := rfl
      rw [h30] at hi
      simp only [hlt, if_true] at h
      cases he : BoundedNat.eq (_root_.MoveVector.borrow (BoundedNat (2^256)) tr.roots i) r with
      | true => exact ⟨i, Nat.le_refl _, hi, (bn_eq_iff_eq _ _).mp he⟩
      | false =>
        simp only [he, Bool.false_eq_true, if_false] at h
        have hv := add_one_val i (by omega)
        obtain ⟨j, hj1, hj2, hj3⟩ := ih _ tr r (by rw [hv]; omega) h
        exact ⟨j, by rw [hv] at hj1; omega, hj2, hj3⟩

/-- A root `merkle_tree::is_known_root` accepts is not 0 and sits at a slot below 30 inside the ring. -/
theorem known_slot (tr : Tree) (r : BoundedNat (2^256))
    (h : essey_v4_pool.Merkle_tree.is_known_root tr r = true) :
    r ≠ 0 ∧ ∃ j : BoundedNat (2^64), j.val < 30 ∧ j.val < tr.roots.length ∧
      _root_.MoveVector.borrow (BoundedNat (2^256)) tr.roots j = r := by
  unfold essey_v4_pool.Merkle_tree.is_known_root at h
  cases hz : BoundedNat.eq r (0 : BoundedNat (2^256)) with
  | true => simp [hz] at h
  | false =>
    simp only [hz, Bool.false_eq_true, if_false] at h
    have hr0 : r ≠ 0 := fun e => by rw [e] at hz; simp [BoundedNat.eq] at hz
    obtain ⟨j, _, hj, hb⟩ := known_loop 30 0 tr r (Nat.sub_le _ _) h
    refine ⟨hr0, j, hj, Nat.lt_of_not_le fun hn => ?_, hb⟩
    have hd : _root_.MoveVector.borrow (BoundedNat (2^256)) tr.roots j = default := by
      simp only [_root_.MoveVector.borrow]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hn]
      rfl
    rw [hd] at hb
    exact hr0 hb.symm

/-- `keep_roots`'s loop, from slot `i`: the pool's value is as it was, every `OldRootKey` field under the pool's id
stays, and every non-zero root at a slot from `i` on is filed. -/
theorem keep_loop : ∀ (k : Nat) (p : Mutation (Pool t)) (i : BoundedNat (2^64)) (w : World)
    (roots : List (BoundedNat (2^256))) (w0 : World),
    (_root_.MoveVector.length (BoundedNat (2^256)) roots).val - i.val ≤ k →
    (keep_roots.while_0 t p i w roots w0).1.val = p.val ∧
    (∀ r, (_root_.Dynamic_field.has OldRootKey p.val.id { root := r } w).1 = true →
      (_root_.Dynamic_field.has OldRootKey p.val.id { root := r } (keep_roots.while_0 t p i w roots w0).2).1 = true) ∧
    (∀ j : BoundedNat (2^64), i.val ≤ j.val → j.val < (_root_.MoveVector.length (BoundedNat (2^256)) roots).val →
      _root_.MoveVector.borrow (BoundedNat (2^256)) roots j ≠ 0 →
      (_root_.Dynamic_field.has OldRootKey p.val.id { root := _root_.MoveVector.borrow (BoundedNat (2^256)) roots j }
        (keep_roots.while_0 t p i w roots w0).2).1 = true) := by
  intro k
  induction k with
  | zero =>
    intro p i w roots w0 hk
    have hlt : BoundedNat.lt i (_root_.MoveVector.length (BoundedNat (2^256)) roots) = false := by
      unfold BoundedNat.lt
      cases h : Nat.blt i.val (_root_.MoveVector.length (BoundedNat (2^256)) roots).val
      · rfl
      · rw [Nat.blt_eq] at h; omega
    rw [keep_roots.while_0.eq_1]
    simp only [hlt, Bool.false_eq_true, if_false, keep_roots.while_0.after]
    exact ⟨by first | rfl | trivial, fun _ h => h, fun j hj1 hj2 _ => absurd hj2 (by omega)⟩
  | succ k ih =>
    intro p i w roots w0 hk
    rw [keep_roots.while_0.eq_1]
    cases hlt : BoundedNat.lt i (_root_.MoveVector.length (BoundedNat (2^256)) roots) with
    | false =>
      simp only [hlt, Bool.false_eq_true, if_false, keep_roots.while_0.after]
      have hiv := not_lt_val hlt
      exact ⟨by first | rfl | trivial, fun _ h => h, fun j hj1 hj2 _ => absurd hj2 (by omega)⟩
    | true =>
      have hiv := lt_val hlt
      have hb := (_root_.MoveVector.length (BoundedNat (2^256)) roots).property
      have hadd := add_one_val i (by omega)
      simp only [hlt, if_true]
      cases hz : BoundedNat.neq (_root_.MoveVector.borrow (BoundedNat (2^256)) roots i) (0 : BoundedNat (2^256)) with
      | false =>
        have hz' : _root_.MoveVector.borrow (BoundedNat (2^256)) roots i = 0 :=
          BoundedNat.ext (by simpa [BoundedNat.neq, BoundedNat.eq] using hz)
        simp only [hz, Bool.false_eq_true, if_false]
        obtain ⟨hv, hold, hnew⟩ := ih p _ w roots w0 (by rw [hadd]; omega)
        refine ⟨hv, hold, fun j hj1 hj2 hj3 => ?_⟩
        by_cases e : j.val = i.val
        · have : j = i := BoundedNat.ext e
          subst this
          exact absurd hz' hj3
        · exact hnew j (by rw [hadd]; omega) hj2 hj3
      | true =>
        have hz' : _root_.MoveVector.borrow (BoundedNat (2^256)) roots i ≠ 0 := by
          intro e
          rw [e] at hz
          simp [BoundedNat.neq, BoundedNat.eq] at hz
        simp only [hz, if_true]
        have hw2 : (_root_.Dynamic_field.has OldRootKey p.val.id
            { root := _root_.MoveVector.borrow (BoundedNat (2^256)) roots i } w).2 = w := rfl
        rcases hH : _root_.Dynamic_field.has OldRootKey p.val.id
            { root := _root_.MoveVector.borrow (BoundedNat (2^256)) roots i } w with ⟨b, w'⟩
        rw [hH] at hw2
        simp only at hw2
        subst hw2
        have hh : (_root_.Dynamic_field.has OldRootKey p.val.id
            { root := _root_.MoveVector.borrow (BoundedNat (2^256)) roots i } w').1 = b := by rw [hH]
        cases b with
        | true =>
          dsimp only
          simp only [Bool.not_true, Bool.false_eq_true, if_false]
          obtain ⟨hv, hold, hnew⟩ := ih p _ _ roots w0 (by rw [hadd]; omega)
          refine ⟨hv, hold, fun j hj1 hj2 hj3 => ?_⟩
          by_cases e : j.val = i.val
          · have : j = i := BoundedNat.ext e
            subst this
            exact hold _ hh
          · exact hnew j (by rw [hadd]; omega) hj2 hj3
        | false =>
          dsimp only
          obtain ⟨hv, hold, hnew⟩ := ih _ _ _ roots w0 (by rw [hadd]; omega)
          refine ⟨hv.trans rfl, fun r hr => hold r (old_root_set _ _ _ _ _ _ hr), fun j hj1 hj2 hj3 => ?_⟩
          by_cases e : j.val = i.val
          · have : j = i := BoundedNat.ext e
            subst this
            exact hold _ (by rw [_root_.Dynamic_field.add_eq_set]; exact dynamic_field_has_set_same _ _ _ _)
          · exact hnew j (by rw [hadd]; omega) hj2 hj3

/-- After `roll_tree`'s last two writes, the tree number reads as before them. -/
theorem tree_no_rolled (q : Pool t) (v : World) (tr : Tree) (E : Type) [BEq E] [Inhabited E] (e : E) :
    (tree_no t q (_root_.Event.emit E e (_root_.Dynamic_field.set ActiveTreeKey Tree q.id { dummy_field := false } tr
      v))).1 = (tree_no t q v).1 :=
  (tree_no_of_treeNo t q q v _ rfl (grows_trans (grows_set_active q.id { dummy_field := false } tr v)
    (grows_emit E e _)).1).1

/-- `roll_tree`'s writes after `keep_roots` leave every `OldRootKey` field present. -/
theorem old_rolled (uid u1 u2 : _root_.Object.UID) (r : BoundedNat (2^256)) (n : BoundedNat (2^64)) (tr : Tree)
    (E : Type) [BEq E] [Inhabited E] (e : E) (v : World)
    (h : (_root_.Dynamic_field.has OldRootKey uid { root := r } v).1 = true) :
    (_root_.Dynamic_field.has OldRootKey uid { root := r } (_root_.Event.emit E e
      (_root_.Dynamic_field.set ActiveTreeKey Tree u1 { dummy_field := false } tr
        (_root_.Dynamic_field.set TreeNoKey (BoundedNat (2^64)) u2 { dummy_field := false } n v)))).1 = true := by
  show (_root_.Dynamic_field.has OldRootKey uid { root := r }
      (_root_.Dynamic_field.set ActiveTreeKey Tree u1 { dummy_field := false } tr
        (_root_.Dynamic_field.set TreeNoKey (BoundedNat (2^64)) u2 { dummy_field := false } n v))).1 = true
  rw [has_set_other_type _ _ _ _ _ _ (by decide), has_set_other_type _ _ _ _ _ _ (by decide)]
  exact h

/-- What a `known_root` that answers true read: the active ring, or, after a roll, tree 0's ring or a kept old
root. -/
theorem known_root_cases (p : Pool t) (r : BoundedNat (2^256)) (w : World) (h : (known_root t p r w).1 = true) :
    essey_v4_pool.Merkle_tree.is_known_root (active t p w).1 r = true ∨
      (BoundedNat.eq (tree_no t p w).1 (0 : BoundedNat (2^64)) = false ∧
        (essey_v4_pool.Merkle_tree.is_known_root p.tree r = true ∨
          (_root_.Dynamic_field.has OldRootKey p.id { root := r } w).1 = true)) := by
  unfold known_root at h
  have ha := active_world t p w
  rcases hA : active t p w with ⟨a, w1⟩
  rw [hA] at ha h
  simp only at ha h
  subst ha
  have ht := tree_no_world t p w1
  rcases hT : tree_no t p w1 with ⟨n, w2⟩
  rw [hT] at ht h
  simp only at ht h
  subst ht
  cases hk : essey_v4_pool.Merkle_tree.is_known_root a r with
  | true => exact Or.inl rfl
  | false =>
    simp only [hk, Bool.false_eq_true, if_false] at h
    cases hz : BoundedNat.eq n (0 : BoundedNat (2^64)) with
    | true => simp [hz] at h
    | false =>
      simp only [hz, Bool.false_eq_true, if_false] at h
      refine Or.inr ⟨rfl, ?_⟩
      cases ht0 : essey_v4_pool.Merkle_tree.is_known_root p.tree r with
      | true => exact Or.inl rfl
      | false =>
        simp only [ht0, Bool.false_eq_true, if_false] at h
        exact Or.inr h

/-- `known_root` answers true after a roll when tree 0's ring or a kept old root holds the root. -/
theorem known_root_of_old (q : Pool t) (r : BoundedNat (2^256)) (w : World)
    (hz : BoundedNat.eq (tree_no t q w).1 (0 : BoundedNat (2^64)) = false)
    (h : essey_v4_pool.Merkle_tree.is_known_root q.tree r = true ∨
      (_root_.Dynamic_field.has OldRootKey q.id { root := r } w).1 = true) :
    (known_root t q r w).1 = true := by
  unfold known_root
  have ha := active_world t q w
  rcases hA : active t q w with ⟨a, w1⟩
  rw [hA] at ha
  simp only at ha
  subst ha
  have ht := tree_no_world t q w1
  rcases hT : tree_no t q w1 with ⟨n, w2⟩
  rw [hT] at ht hz
  simp only at ht hz
  subst ht
  dsimp only
  rw [hT]
  dsimp only
  cases hk : essey_v4_pool.Merkle_tree.is_known_root a r with
  | true => simp
  | false =>
    simp only [hk, Bool.false_eq_true, if_false, hz]
    rcases h with h | h
    · simp [h]
    · cases ht0 : essey_v4_pool.Merkle_tree.is_known_root q.tree r with
      | true => rfl
      | false => simpa [ht0] using h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- L1.4, roll-over: a `roll_tree` that returns moves the pool to the next tree number. -/
theorem roll_tree_tree_no (p : Mutation (Pool t)) (world : World) (h : roll_tree.aborts t p world = .NoAbort) :
    (tree_no t (roll_tree t p world).1.val (roll_tree t p world).2).1.val = (tree_no t p.val world).1.val + 1 := by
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
  · rename_i hk
    rw [tree_no_rolled, tree_no_set_tn]
    have h0 : (tree_no t p.val world).1.val = (0 : BoundedNat (2^64)).val := by simpa [BoundedNat.eq] using hk
    rw [h0]
    rfl
  · rename_i hk
    have hz : BoundedNat.eq (tree_no t p.val world).1 (0 : BoundedNat (2^64)) = false := by
      cases hb : BoundedNat.eq (tree_no t p.val world).1 (0 : BoundedNat (2^64))
      · rfl
      · exact absurd hb hk
    rw [tree_no_rolled, tree_no_set_tn]
    exact add_one_val _ (hov hz)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- L1.4, roll-over: every root `known_root` accepted before a `roll_tree` that returns it still accepts after, so a
note of a rolled tree stays spendable. Tree 0's ring stays in `Pool.tree`; a later active tree's non-zero roots are
filed under `OldRootKey` by `keep_roots`, and earlier `OldRootKey` fields stay. `hlen` is needed because the model's
`List` has no length bound of its own and `keep_roots` walks `roots.length()` read as a `u64`; on every pool reached
from a fresh one it holds (`Proofs.RollRing.roll_tree_known_root_reach`). -/
theorem roll_tree_known_root (p : Mutation (Pool t)) (world : World) (h : roll_tree.aborts t p world = .NoAbort)
    (hlen : BoundedNat.eq (tree_no t p.val world).1 (0 : BoundedNat (2^64)) = false →
      (active t p.val world).1.roots.length < 2^64) (r : BoundedNat (2^256))
    (hr : (known_root t p.val r world).1 = true) :
    (known_root t (roll_tree t p world).1.val r (roll_tree t p world).2).1 = true := by
  have hcase := known_root_cases t p.val r world hr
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
  · rename_i hk
    apply known_root_of_old
    · rw [tree_no_rolled, tree_no_set_tn]
      rfl
    · left
      rcases hcase with hc1 | ⟨hz, _⟩
      · rw [active_eq] at hc1
        simpa [hk] using hc1
      · rw [hk] at hz
        cases hz
  · rename_i hk
    have hz : BoundedNat.eq (tree_no t p.val world).1 (0 : BoundedNat (2^64)) = false := by
      cases hb : BoundedNat.eq (tree_no t p.val world).1 (0 : BoundedNat (2^64))
      · rfl
      · exact absurd hb hk
    have hv := hov hz
    obtain ⟨kv, kold, knew⟩ := keep_loop t (_root_.MoveVector.length (BoundedNat (2^256))
      (_root_.essey_v4_pool.Merkle_tree.roots (_root_.Dynamic_field.remove ActiveTreeKey Tree p.val.id
        { dummy_field := false } world).1)).val
      (Prover.Mutation.Mutation.set p { p.val with id := p.val.id }) (0 : BoundedNat (2^64))
      (_root_.Dynamic_field.remove ActiveTreeKey Tree p.val.id { dummy_field := false } world).2
      (_root_.essey_v4_pool.Merkle_tree.roots (_root_.Dynamic_field.remove ActiveTreeKey Tree p.val.id
        { dummy_field := false } world).1)
      (_root_.Dynamic_field.remove ActiveTreeKey Tree p.val.id { dummy_field := false } world).2 (Nat.sub_le _ _)
    simp only [Prover.Mutation.Mutation.val_set] at kv kold knew
    unfold keep_roots
    apply known_root_of_old
    · rw [tree_no_rolled, tree_no_set_tn]
      have h1 := add_one_val _ hv
      cases hb : BoundedNat.eq (BoundedNat.add (tree_no t p.val world).1 (1 : BoundedNat (2^64)))
          (0 : BoundedNat (2^64))
      · rfl
      · have h0 : (BoundedNat.add (tree_no t p.val world).1 (1 : BoundedNat (2^64))).val =
            (0 : BoundedNat (2^64)).val := by simpa [BoundedNat.eq] using hb
        have h00 : (0 : BoundedNat (2^64)).val = 0 := rfl
        omega
    · rcases hcase with hc1 | ⟨_, hc2 | hc3⟩
      · right
        have hlen := hlen hz
        rw [active_eq] at hc1 hlen
        simp only [hz, Bool.false_eq_true, if_false] at hc1 hlen
        obtain ⟨hr0, j, _, hjl, hj⟩ := known_slot _ r hc1
        have hj' : (_root_.Dynamic_field.borrow ActiveTreeKey Tree p.val.id { dummy_field := false }
            world).1.roots[j.val]?.getD default = r := by
          rw [← List.getD_eq_getElem?_getD]
          exact hj
        rw [kv]
        apply old_rolled
        have hk2 := knew j (Nat.zero_le _) (by
          rw [_root_.MoveVector.length_val_of_lt _ (by
            simpa [_root_.essey_v4_pool.Merkle_tree.roots, DynamicFieldEffects.remove_fst_eq_borrow] using hlen)]
          simpa [_root_.essey_v4_pool.Merkle_tree.roots, DynamicFieldEffects.remove_fst_eq_borrow] using hjl)
          (by simpa [_root_.essey_v4_pool.Merkle_tree.roots, DynamicFieldEffects.remove_fst_eq_borrow, hj'] using hr0)
        simpa [_root_.essey_v4_pool.Merkle_tree.roots, DynamicFieldEffects.remove_fst_eq_borrow, hj'] using hk2
      · left
        rw [kv]
        exact hc2
      · right
        rw [kv]
        apply old_rolled
        apply kold
        rw [has_remove_other_type _ _ _ _ _ (by decide)]
        exact hc3

end Proofs.RollTree
