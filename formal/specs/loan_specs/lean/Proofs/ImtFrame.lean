import essey_v4.State_book

/-! What the spent IMT's writes leave alone (`spent_imt.move`), over the generated model: `set_node`, `write_path`
and the rest of `insert` write only fields under the three `spent_imt` key types, and hand back the `UID` mutation
they were given. `BookSpend.lean` reads these facts for `state_book::apply`. -/
namespace Proofs.ImtFrame

open essey_v4.Spent_imt

abbrev DfEntry := Nat × _root_.Bag.Entry _root_.TyCode

/-- The dynamic fields of every object whose key has the type coded `c`, in store order (`BookSpend.entriesOf`). -/
def codeEntries (c : _root_.TyCode) (w : World) : List DfEntry :=
  w.df_entries.filter (fun e => decide (e.2.kc = c))

abbrev metaCode : _root_.TyCode := _root_.TyCode.essey_v4__spent_imt__MetaKey

abbrev nodeCode : _root_.TyCode := _root_.TyCode.essey_v4__spent_imt__NodeKey

abbrev leafCode : _root_.TyCode := _root_.TyCode.essey_v4__spent_imt__LeafKey

/-- A key type of the spent IMT: the only codes `insert` writes under. -/
def ImtCode (c : _root_.TyCode) : Prop := c = metaCode ∨ c = nodeCode ∨ c = leafCode

theorem filter_cons_filter_not {α : Type} (g r : α → Bool) (x : α) (xs : List α) (hx : g x = false)
    (h : ∀ y, r y = true → g y = false) : (x :: xs.filter (fun y => !r y)).filter g = xs.filter g := by
  rw [List.filter_cons_of_neg (by simp [hx])]
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    cases hr : r y
    · cases hg : g y <;> simp [hr, hg, ih]
    · simp [hr, h y hr, ih]

theorem kc_of_keyMatches {K : Type} [hk : HasCode _root_.TyCode K] [DecidableEq K]
    (e : _root_.Bag.Entry _root_.TyCode) (k : K) (h : _root_.Bag.Entry.keyMatches e k = true) : e.kc = hk.code := by
  unfold _root_.Bag.Entry.keyMatches at h
  by_cases hc : e.kc = hk.code
  · exact hc
  · simp [hc] at h

/-- A write under a key type other than `c` leaves the fields keyed by `c` as they were. -/
theorem codeEntries_set {K V : Type} [hk : HasCode _root_.TyCode K] [hv : HasCode _root_.TyCode V] [DecidableEq K]
    (c : _root_.TyCode) (hne : hk.code ≠ c) (uid : _root_.Object.UID) (k : K) (v : V) (w : World) :
    codeEntries c (_root_.Dynamic_field.set K V uid k v w) = codeEntries c w := by
  unfold codeEntries _root_.Dynamic_field.set
  exact filter_cons_filter_not _ _ _ _ (by simp [hne]) (fun e he => by
    have hc := kc_of_keyMatches e.2 k (Bool.and_eq_true_iff.mp he).2
    simp [hc, hne])

theorem node_at_world (uid : _root_.Object.UID) (z : List (BoundedNat (2^256))) (l : BoundedNat (2^8))
    (i : BoundedNat (2^64)) (w : World) : (node_at uid z l i w).2 = w := by
  unfold node_at
  simp only [dynamic_field_has_snd]
  split <;> simp [dynamic_field_borrow_snd]

/-- `set_node` writes the one node field and returns the mutation it was given. -/
theorem set_node_eq (m : Mutation _root_.Object.UID) (l : BoundedNat (2^8)) (i : BoundedNat (2^64))
    (v : BoundedNat (2^256)) (w : World) :
    set_node m l i v w = (m, _root_.Dynamic_field.set NodeKey (BoundedNat (2^256)) m.val { level := l, index := i } v w) := by
  unfold set_node
  simp only [dynamic_field_has_snd]
  split <;> simp [dynamic_field_borrow_snd, _root_.Dynamic_field.add]

/-- The 32 levels of `write_path` (`spent_imt.move:88-97`) write node fields only and return the mutation they
were given. -/
theorem write_path_loop : ∀ (k : Nat) (m : Mutation _root_.Object.UID) (lvl : BoundedNat (2^8))
    (node : BoundedNat (2^256)) (pos : BoundedNat (2^64)) (w1 : World) (z : List (BoundedNat (2^256))) (w0 : World),
    32 - lvl.val ≤ k →
    (write_path.while_0 m lvl node pos w1 z w0).2.1 = m ∧
      ∀ c, c ≠ nodeCode → codeEntries c (write_path.while_0 m lvl node pos w1 z w0).2.2 = codeEntries c w1 := by
  intro k
  induction k with
  | zero =>
    intro m lvl node pos w1 z w0 hk
    have hlt : BoundedNat.lt lvl (32 : BoundedNat (2^8)) = false := by
      simp only [BoundedNat.lt]
      cases h : Nat.blt lvl.val (32 : BoundedNat (2^8)).val
      · rfl
      · rw [Nat.blt_eq] at h
        exact absurd h (by show ¬ lvl.val < 32; omega)
    rw [write_path.while_0.eq_1]
    simp [hlt, write_path.while_0.after]
  | succ k ih =>
    intro m lvl node pos w1 z w0 hk
    rw [write_path.while_0.eq_1]
    cases hlt : BoundedNat.lt lvl (32 : BoundedNat (2^8))
    · simp [write_path.while_0.after]
    · have h32 : (32 : BoundedNat (2^8)).val = 32 := rfl
      have hl : lvl.val < 32 := by simpa [BoundedNat.lt, h32] using hlt
      have hadd : (BoundedNat.add lvl (1 : BoundedNat (2^8))).val = lvl.val + 1 := by
        simp only [BoundedNat.add]
        simp only [show (2:Nat)^8 > 0 by decide, dite_true]
        exact Nat.mod_eq_of_lt (by show lvl.val + 1 < 256; omega)
      simp only [if_true, set_node_eq]
      obtain ⟨h1, h2⟩ := ih m (BoundedNat.add lvl 1) _ _ _ z w0 (by rw [hadd]; omega)
      refine ⟨h1, fun c hc => ?_⟩
      rw [h2 c hc, node_at_world, codeEntries_set c (by intro h; exact hc h.symm)]

theorem write_path_frame (m : Mutation _root_.Object.UID) (z : List (BoundedNat (2^256))) (i : BoundedNat (2^64))
    (leaf : BoundedNat (2^256)) (w : World) :
    (write_path m z i leaf w).2.1 = m ∧
      ∀ c, c ≠ nodeCode → codeEntries c (write_path m z i leaf w).2.2 = codeEntries c w :=
  write_path_loop 32 m 0 leaf i w z w (by decide)


/-- The node, leaf and `Meta` reads of `insert` (`spent_imt.move:31-36`), on the mutation and world its first-insert
branch leaves. -/
def metaOf (m : Mutation _root_.Object.UID) (w : World) : Meta :=
  (_root_.Dynamic_field.borrow MetaKey Meta m.val { dummy_field := false } w).1

def leafOf (m : Mutation _root_.Object.UID) (i : BoundedNat (2^64)) (w : World) : Leaf :=
  (_root_.Dynamic_field.borrow LeafKey Leaf m.val { index := i } w).1

/-- `x` lies in the gap of `l`: above its value and below its successor, or `l` is the largest (`spent_imt.move:36`). -/
def InGap (l : Leaf) (x : BoundedNat (2^256)) : Prop :=
  l.value.val < x.val ∧ (l.next_value.val = 0 ∨ x.val < l.next_value.val)

/-- The checks of `insert` after its first-insert branch, read off its abort predicate: the `Meta` field is there, the
tree is not full, the hint names a leaf, and `x` is in that leaf's gap. -/
theorem cont_noabort (m : Mutation _root_.Object.UID) (x : BoundedNat (2^256)) (low : BoundedNat (2^64)) (w : World)
    (h : insert.aborts.cont_0 x low m w = .NoAbort) :
    _root_.Dynamic_field.borrow.aborts MetaKey Meta m.val { dummy_field := false } w = false ∧
      (metaOf m w).size.val < 2 ^ 32 ∧
      (_root_.Dynamic_field.has LeafKey m.val { index := low } w).1 = true ∧ InGap (leafOf m low w) x ∧
      insert.aborts.cont_0.cont_0.cont_0.cont_0 m x (metaOf m w).size low (leafOf m low w) (metaOf m w) w =
        .NoAbort := by
  unfold insert.aborts.cont_0 at h
  simp only [dynamic_field_borrow_snd, dynamic_field_has_snd] at h
  cases hb : _root_.Dynamic_field.borrow.aborts MetaKey Meta m.val { dummy_field := false } w
  · simp only [hb, Bool.false_eq_true, if_false] at h
    have hs : BoundedNat.shl_bounded_aborts (1 : BoundedNat (2^64)) (32 : BoundedNat (2^8)) = false := by decide
    simp only [hs, Bool.false_eq_true, if_false] at h
    have hsh : ((1 : BoundedNat (2^64)) <<< (32 : BoundedNat (2^8))).val = 2 ^ 32 := by decide
    cases hn : BoundedNat.lt (metaOf m w).size ((1 : BoundedNat (2^64)) <<< (32 : BoundedNat (2^8)))
    · simp [metaOf] at hn
      simp [hn] at h
    · have hn' : (metaOf m w).size.val < 2 ^ 32 := by
        simp only [BoundedNat.lt, hsh] at hn
        exact Nat.blt_eq.mp hn
      simp only [metaOf] at hn
      simp only [hn, if_true] at h
      cases hl : (_root_.Dynamic_field.has LeafKey m.val { index := low } w).1
      · simp [hl] at h
      · simp only [hl, if_true] at h
        cases hla : _root_.Dynamic_field.borrow.aborts LeafKey Leaf m.val { index := low } w
        · simp only [hla, Bool.false_eq_true, if_false] at h
          have z0 : (0 : BoundedNat (2^256)).val = 0 := rfl
          have hlt : ∀ a b : BoundedNat (2^256), BoundedNat.lt a b = decide (a.val < b.val) := by
            intro a b
            unfold BoundedNat.lt
            rw [Bool.eq_iff_iff]
            simp [Nat.blt_eq]
          have heq : ∀ a : BoundedNat (2^256), BoundedNat.eq a 0 = decide (a.val = 0) := by
            intro a
            unfold BoundedNat.eq
            rw [Bool.eq_iff_iff, z0]
            simp [Nat.beq_eq]
          simp only [hlt, heq] at h
          by_cases hg : InGap (leafOf m low w) x
          · have hg' := hg
            unfold InGap leafOf at hg'
            obtain ⟨hv, hnx⟩ := hg'
            refine ⟨rfl, hn', rfl, hg, ?_⟩
            revert h
            simp only [metaOf, leafOf, hv, decide_true, if_true]
            rcases hnx with h0 | h0 <;> simp [h0]
          · exfalso
            unfold InGap leafOf at hg
            revert h
            by_cases hv : (_root_.Dynamic_field.borrow LeafKey Leaf m.val { index := low } w).1.value.val < x.val
            · have hnx : ¬ ((_root_.Dynamic_field.borrow LeafKey Leaf m.val { index := low } w).1.next_value.val = 0 ∨
                  x.val < (_root_.Dynamic_field.borrow LeafKey Leaf m.val { index := low } w).1.next_value.val) :=
                fun hh => hg ⟨hv, hh⟩
              simp only [not_or] at hnx
              simp [hv, hnx.1, hnx.2]
            · simp [hv]
        · simp [hla] at h
  · simp [hb] at h


/-- The ring `start` builds (`spent_imt.move:83`): slot 0 holds the first root, the other seven 0. -/
def firstRing (r0 : BoundedNat (2^256)) : List (BoundedNat (2^256)) :=
  (List.range 8).map (fun j => if j = 0 then r0 else 0)

theorem start_loop : ∀ (k : Nat) (i : BoundedNat (2^64)) (acc : List (BoundedNat (2^256)))
    (m : Mutation _root_.Object.UID) (z : List (BoundedNat (2^256))) (r0 : BoundedNat (2^256)) (w : World),
    8 - i.val ≤ k → i.val ≤ 8 →
    start.while_0 i acc m z r0 w =
      (m, _root_.Dynamic_field.add MetaKey Meta m.val { dummy_field := false }
        { zeros := z, roots := acc ++ ((List.range (8 - i.val)).map (fun j => if i.val + j = 0 then r0 else 0)),
          root_at := 0, size := 1 } w) := by
  intro k
  induction k with
  | zero =>
    intro i acc m z r0 w hk hi
    have h8 : i.val = 8 := by omega
    have hlt : BoundedNat.lt i (8 : BoundedNat (2^64)) = false := by
      unfold BoundedNat.lt
      rw [h8]
      rfl
    rw [start.while_0.eq_1]
    simp [hlt, start.while_0.after, h8]
  | succ k ih =>
    intro i acc m z r0 w hk hi
    rw [start.while_0.eq_1]
    by_cases h8 : i.val = 8
    · have hlt : BoundedNat.lt i (8 : BoundedNat (2^64)) = false := by
        unfold BoundedNat.lt
        rw [h8]
        rfl
      simp [hlt, start.while_0.after, h8]
    · have hi8 : i.val < 8 := by omega
      have hlt : BoundedNat.lt i (8 : BoundedNat (2^64)) = true := by
        unfold BoundedNat.lt
        exact Nat.blt_eq.mpr hi8
      have hadd : (BoundedNat.add i (1 : BoundedNat (2^64))).val = i.val + 1 := by
        simp only [BoundedNat.add]
        simp only [show (2:Nat)^64 > 0 by decide, dite_true]
        exact Nat.mod_eq_of_lt (by show i.val + 1 < 2^64; omega)
      simp only [hlt, if_true]
      rw [ih _ _ m z r0 w (by rw [hadd]; omega) (by rw [hadd]; omega)]
      have hsplit : 8 - i.val = (8 - (i.val + 1)) + 1 := by omega
      have heq0 : (BoundedNat.eq i (0 : BoundedNat (2^64))) = decide (i.val = 0) := by
        unfold BoundedNat.eq
        rw [Bool.eq_iff_iff]
        have z0 : (0 : BoundedNat (2^64)).val = 0 := rfl
        simp [Nat.beq_eq, z0]
      congr 3
      rw [hadd, hsplit, List.range_succ_eq_map]
      simp only [_root_.MoveVector.push_back, List.append_assoc, List.map_cons, List.map_map, heq0]
      congr 1
      all_goals first
        | (by_cases h0 : i.val = 0 <;> simp [h0])
        | (apply List.map_congr_left; intro j _; simp only [Function.comp]; congr 1; omega)
        | (congr 1; apply List.map_congr_left; intro j _; simp only [Function.comp]; congr 1; omega)

/-- `start` (`spent_imt.move:78-85`): it adds the zero leaf at index 0, writes its path, and adds the `Meta` field with
the first ring; the mutation comes back as it went in. -/
theorem start_eq (m : Mutation _root_.Object.UID) (w : World) :
    start m w =
      (m, _root_.Dynamic_field.add MetaKey Meta m.val { dummy_field := false }
        { zeros := zeros,
          roots := firstRing (write_path m zeros 0 (leaf_hash { value := 0, next_index := 0, next_value := 0 })
            (_root_.Dynamic_field.add LeafKey Leaf m.val { index := 0 } { value := 0, next_index := 0, next_value := 0 }
              w)).1,
          root_at := 0, size := 1 }
        (write_path m zeros 0 (leaf_hash { value := 0, next_index := 0, next_value := 0 })
          (_root_.Dynamic_field.add LeafKey Leaf m.val { index := 0 } { value := 0, next_index := 0, next_value := 0 }
            w)).2.2) := by
  unfold start
  have hw := (write_path_frame m zeros 0 (leaf_hash { value := 0, next_index := 0, next_value := 0 })
    (_root_.Dynamic_field.add LeafKey Leaf m.val { index := 0 } { value := 0, next_index := 0, next_value := 0 } w)).1
  simp only []
  rw [start_loop 8 0 [] _ zeros _ _ (by decide) (by decide), hw]
  have z0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  simp [firstRing, z0]


/-- The leaf at the hint after `insert`: its value, relinked to the new leaf (`spent_imt.move:37`). -/
def lowered (old : Leaf) (n : BoundedNat (2^64)) (x : BoundedNat (2^256)) : Leaf :=
  { value := old.value, next_index := n, next_value := x }

/-- The new leaf: `x`, taking over the hint leaf's successor (`spent_imt.move:40`). -/
def added (old : Leaf) (x : BoundedNat (2^256)) : Leaf :=
  { value := x, next_index := old.next_index, next_value := old.next_value }

/-- The ring slot `insert` writes (`spent_imt.move:43`). -/
def ringAt (m : Meta) : BoundedNat (2^64) := BoundedNat.mod (BoundedNat.add m.root_at 1) 8

/-- The `Meta` `insert` stores (`spent_imt.move:44-47`): root `r` in the next ring slot, size one more. -/
def pushed (m : Meta) (r : BoundedNat (2^256)) : Meta :=
  { { { m with roots := List.set m.roots (ringAt m).val r } with root_at := ringAt m } with
    size := BoundedNat.add m.size 1 }

/-- The world and mutation `insert`'s first-insert branch leaves (`spent_imt.move:30`). -/
def preW (m : Mutation _root_.Object.UID) (w : World) : World :=
  if (_root_.Dynamic_field.has MetaKey m.val { dummy_field := false } w).1 then w else (start m w).2

/-- The writes of a returning `insert` on the world `w` its first-insert branch left, in order. -/
def lowW (m : Mutation _root_.Object.UID) (x : BoundedNat (2^256)) (low : BoundedNat (2^64)) (w : World) : World :=
  _root_.Dynamic_field.set LeafKey Leaf m.val { index := low } (lowered (leafOf m low w) (metaOf m w).size x) w

def lowPath (m : Mutation _root_.Object.UID) (x : BoundedNat (2^256)) (low : BoundedNat (2^64)) (w : World) :=
  write_path m (metaOf m w).zeros low (leaf_hash (lowered (leafOf m low w) (metaOf m w).size x)) (lowW m x low w)

def addW (m : Mutation _root_.Object.UID) (x : BoundedNat (2^256)) (low : BoundedNat (2^64)) (w : World) : World :=
  _root_.Dynamic_field.add LeafKey Leaf m.val { index := (metaOf m w).size } (added (leafOf m low w) x)
    (lowPath m x low w).2.2

def addPath (m : Mutation _root_.Object.UID) (x : BoundedNat (2^256)) (low : BoundedNat (2^64)) (w : World) :=
  write_path m (metaOf m w).zeros (metaOf m w).size (leaf_hash (added (leafOf m low w) x)) (addW m x low w)

def finalW (m : Mutation _root_.Object.UID) (x : BoundedNat (2^256)) (low : BoundedNat (2^64)) (w : World) : World :=
  _root_.Dynamic_field.set MetaKey Meta m.val { dummy_field := false } (pushed (metaOf m w) (addPath m x low w).1)
    (addPath m x low w).2.2

/-- The checks of the write half of `insert`: the new index is free and the ring slot is in the ring. -/
theorem cont4_noabort (m : Mutation _root_.Object.UID) (x : BoundedNat (2^256)) (low : BoundedNat (2^64)) (w : World)
    (h : insert.aborts.cont_0.cont_0.cont_0.cont_0 m x (metaOf m w).size low (leafOf m low w) (metaOf m w) w =
      .NoAbort) :
    _root_.Dynamic_field.add.aborts LeafKey Leaf m.val { index := (metaOf m w).size } (added (leafOf m low w) x)
        (lowPath m x low w).2.2 = false ∧
      (ringAt (metaOf m w)).val < (metaOf m w).roots.length := by
  have hwp : ∀ z i l w', (write_path m z i l w').2.1 = m := fun z i l w' => (write_path_frame m z i l w').1
  unfold insert.aborts.cont_0.cont_0.cont_0.cont_0 at h
  simp only [dynamic_field_borrow_snd] at h
  revert h
  cases hb : _root_.Dynamic_field.borrow.aborts LeafKey Leaf m.val { index := low } w
  · simp only [Bool.false_eq_true, if_false]
    intro h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | skip
    all_goals simp only [lowPath, lowW, lowered, added, leafOf, metaOf, ringAt] at *
    all_goals simp only [hwp] at *
    all_goals simp_all [_root_.MoveVector.borrow.aborts]
  · simp


theorem pre_noabort (m : Mutation _root_.Object.UID) (x : BoundedNat (2^256)) (low : BoundedNat (2^64)) (w : World)
    (h : insert.aborts m x low w = .NoAbort) : insert.aborts.cont_0 x low m (preW m w) = .NoAbort := by
  unfold insert.aborts at h
  unfold preW
  simp only [dynamic_field_has_snd] at h
  cases hh : (_root_.Dynamic_field.has MetaKey m.val { dummy_field := false } w).1
  · simp only [hh, Bool.not_false, if_true] at h
    simp only [Bool.false_eq_true, if_false]
    split at h
    · have hs := start_eq m w
      rw [hs] at h ⊢
      exact h
    · simp at h
  · simp only [hh, Bool.not_true, Bool.false_eq_true, if_false] at h
    simpa using h

/-- A returning `insert`, as the writes it makes: the hint leaf relinked, its path, the new leaf, its path, and the
`Meta` with the new root pushed into the ring, all on the world its first-insert branch left. -/
theorem insert_eq (m : Mutation _root_.Object.UID) (x : BoundedNat (2^256)) (low : BoundedNat (2^64)) (w : World)
    (h : insert.aborts m x low w = .NoAbort) :
    essey_v4.Spent_imt.insert m x low w = ((addPath m x low (preW m w)).1, m, finalW m x low (preW m w)) := by
  have hwp : ∀ z i l w', (write_path m z i l w').2.1 = m := fun z i l w' => (write_path_frame m z i l w').1
  have hpre := pre_noabort m x low w h
  obtain ⟨_, hn, hl, hg, _⟩ := cont_noabort m x low (preW m w) hpre
  have hsh : ((1 : BoundedNat (2^64)) <<< (32 : BoundedNat (2^8))).val = 2 ^ 32 := by decide
  have hnB : BoundedNat.lt (metaOf m (preW m w)).size ((1 : BoundedNat (2^64)) <<< (32 : BoundedNat (2^8))) = true := by
    unfold BoundedNat.lt
    rw [hsh]
    exact Nat.blt_eq.mpr hn
  have z0 : (0 : BoundedNat (2^256)).val = 0 := rfl
  have hgB : (if BoundedNat.lt (leafOf m low (preW m w)).value x = true then
      (if BoundedNat.eq (leafOf m low (preW m w)).next_value (0 : BoundedNat (2^256)) = true then true
        else BoundedNat.lt x (leafOf m low (preW m w)).next_value) else false) = true := by
    obtain ⟨hv, hnx⟩ := hg
    have hvB : BoundedNat.lt (leafOf m low (preW m w)).value x = true := Nat.blt_eq.mpr hv
    rw [if_pos hvB]
    rcases hnx with h0 | h1
    · have : BoundedNat.eq (leafOf m low (preW m w)).next_value (0 : BoundedNat (2^256)) = true := by
        unfold BoundedNat.eq
        rw [z0, h0]
        rfl
      rw [if_pos this]
    · split
      · rfl
      · exact Nat.blt_eq.mpr h1
  unfold essey_v4.Spent_imt.insert
  simp only [dynamic_field_has_snd]
  have hsp : start m w = (m, (start m w).2) := Prod.ext (by rw [start_eq]) rfl
  unfold preW at hnB hl hgB ⊢
  cases hh : (_root_.Dynamic_field.has MetaKey m.val { dummy_field := false } w).1 <;>
    simp only [hh, Bool.not_false, Bool.not_true, if_true, if_false, Bool.false_eq_true] at hnB hl hgB ⊢
  · rw [hsp]
    generalize (start m w).2 = w3 at hnB hl hgB ⊢
    simp only [metaOf, leafOf] at hnB hl hgB
    simp only [dynamic_field_borrow_snd, hnB, if_true, hl, hgB, hwp, finalW, addPath, addW, lowPath, lowW, metaOf,
      leafOf, pushed, ringAt, lowered, added, Prover.Mutation.Mutation.val_set]
    rfl
  · simp only [metaOf, leafOf] at hnB hl hgB
    simp only [dynamic_field_borrow_snd, hnB, if_true, hl, hgB, hwp, finalW, addPath, addW, lowPath, lowW, metaOf,
      leafOf, pushed, ringAt, lowered, added, Prover.Mutation.Mutation.val_set]
    rfl


/-- Whether a field exists under a key of type `K` depends only on the fields keyed by `K`'s code. -/
theorem has_of_codes {K : Type} [hk : HasCode _root_.TyCode K] [DecidableEq K] (uid : _root_.Object.UID) (k : K)
    {w w' : World} (h : codeEntries hk.code w' = codeEntries hk.code w) :
    (_root_.Dynamic_field.has K uid k w').1 = (_root_.Dynamic_field.has K uid k w).1 := by
  have any_filter : ∀ (g f : DfEntry → Bool) (xs : List DfEntry), (∀ x, f x = true → g x = true) →
      (xs.filter g).any f = xs.any f := by
    intro g f xs hfg
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases hg : g x
      · have hf : f x = false := by
          cases hfx : f x
          · rfl
          · rw [hfg x hfx] at hg
            cases hg
        simp [hg, hf, ih]
      · simp [hg, ih]
  have key : ∀ x : World, (_root_.Dynamic_field.has K uid k x).1 =
      (codeEntries hk.code x).any (fun e => e.1 == _root_.Dynamic_field.uidKey uid &&
        _root_.Bag.Entry.keyMatches e.2 k) := by
    intro x
    unfold _root_.Dynamic_field.has codeEntries
    exact (any_filter _ _ _ (fun e he => by
      have hc := kc_of_keyMatches e.2 k (Bool.and_eq_true_iff.mp he).2
      simp [hc])).symm
  rw [key, key, h]

/-- The value read under a key of type `K` depends only on the fields keyed by `K`'s code. -/
theorem borrow_of_codes {K V : Type} [hk : HasCode _root_.TyCode K] [hv : HasCode _root_.TyCode V] [DecidableEq K]
    [Inhabited V] (uid : _root_.Object.UID) (k : K) {w w' : World}
    (h : codeEntries hk.code w' = codeEntries hk.code w) :
    (_root_.Dynamic_field.borrow K V uid k w').1 = (_root_.Dynamic_field.borrow K V uid k w).1 := by
  have key : ∀ (f : DfEntry → Option V), (∀ e, decide (e.2.kc = hk.code) = false → f e = none) →
      w'.df_entries.findSome? f = w.df_entries.findSome? f := by
    intro f hf
    rw [← ListFacts.findSome?_filter_of_dropped_none w'.df_entries _ f hf,
      ← ListFacts.findSome?_filter_of_dropped_none w.df_entries _ f hf]
    exact congrArg (List.findSome? f) h
  unfold _root_.Dynamic_field.borrow
  refine congrArg (fun o : Option V => o.getD default) (key _ ?_)
  intro e he
  have hm : _root_.Bag.Entry.keyMatches e.2 k = false := by
    cases hm : _root_.Bag.Entry.keyMatches e.2 k
    · rfl
    · have hc := kc_of_keyMatches e.2 k hm
      simp [hc] at he
  simp [hm]

theorem not_meta {c : _root_.TyCode} (hc : ¬ ImtCode c) : metaCode ≠ c := fun h => hc (Or.inl h.symm)

theorem not_node {c : _root_.TyCode} (hc : ¬ ImtCode c) : c ≠ nodeCode := fun h => hc (Or.inr (Or.inl h))

theorem not_leaf {c : _root_.TyCode} (hc : ¬ ImtCode c) : leafCode ≠ c := fun h => hc (Or.inr (Or.inr h.symm))

theorem start_frame (m : Mutation _root_.Object.UID) (w : World) (c : _root_.TyCode) (hc : ¬ ImtCode c) :
    codeEntries c (start m w).2 = codeEntries c w := by
  rw [start_eq]
  show codeEntries c (_root_.Dynamic_field.set MetaKey Meta _ _ _ _) = _
  rw [codeEntries_set c (not_meta hc), (write_path_frame _ _ _ _ _).2 c (not_node hc)]
  exact codeEntries_set c (not_leaf hc) _ _ _ _

theorem preW_frame (m : Mutation _root_.Object.UID) (w : World) (c : _root_.TyCode) (hc : ¬ ImtCode c) :
    codeEntries c (preW m w) = codeEntries c w := by
  unfold preW
  split
  · rfl
  · exact start_frame m w c hc

/-- The world after a returning `insert` holds the same fields as before under every key type but the IMT's. -/
theorem finalW_frame (m : Mutation _root_.Object.UID) (x : BoundedNat (2^256)) (low : BoundedNat (2^64)) (w : World)
    (c : _root_.TyCode) (hc : ¬ ImtCode c) : codeEntries c (finalW m x low w) = codeEntries c w := by
  unfold finalW addPath addW lowPath lowW
  rw [codeEntries_set c (not_meta hc), (write_path_frame _ _ _ _ _).2 c (not_node hc)]
  show codeEntries c (_root_.Dynamic_field.set LeafKey Leaf _ _ _ _) = _
  rw [codeEntries_set c (not_leaf hc), (write_path_frame _ _ _ _ _).2 c (not_node hc)]
  exact codeEntries_set c (not_leaf hc) _ _ _ _

theorem leaf_final_from_add (m : Mutation _root_.Object.UID) (x : BoundedNat (2^256)) (low : BoundedNat (2^64))
    (w : World) : codeEntries leafCode (finalW m x low w) = codeEntries leafCode (addW m x low w) := by
  unfold finalW addPath
  rw [codeEntries_set leafCode (by decide), (write_path_frame _ _ _ _ _).2 leafCode (by decide)]

theorem leaf_low_from_lowW (m : Mutation _root_.Object.UID) (x : BoundedNat (2^256)) (low : BoundedNat (2^64))
    (w : World) : codeEntries leafCode (lowPath m x low w).2.2 = codeEntries leafCode (lowW m x low w) :=
  (write_path_frame _ _ _ _ _).2 leafCode (by decide)

/-- The new index is not the hint's: the hint's leaf is there when `insert` adds the new one, and the add found its
index free. -/
theorem size_ne_low (m : Mutation _root_.Object.UID) (x : BoundedNat (2^256)) (low : BoundedNat (2^64)) (w : World)
    (ha : _root_.Dynamic_field.add.aborts LeafKey Leaf m.val { index := (metaOf m w).size } (added (leafOf m low w) x)
      (lowPath m x low w).2.2 = false) : (metaOf m w).size ≠ low := by
  intro he
  have hl : (_root_.Dynamic_field.has LeafKey m.val { index := low } (lowPath m x low w).2.2).1 = true := by
    rw [has_of_codes m.val _ (leaf_low_from_lowW m x low w)]
    exact dynamic_field_has_set_same _ _ _ _
  have : _root_.Dynamic_field.add.aborts LeafKey Leaf m.val { index := (metaOf m w).size } (added (leafOf m low w) x)
      (lowPath m x low w).2.2 = (_root_.Dynamic_field.has LeafKey m.val { index := (metaOf m w).size }
        (lowPath m x low w).2.2).1 := rfl
  rw [this, he, hl] at ha
  cases ha

/-- After a returning `insert`: the `Meta` field holds `pushed`, the hint leaf `lowered`, the new leaf `added`, every
other leaf as it was. -/
theorem final_reads (m : Mutation _root_.Object.UID) (x : BoundedNat (2^256)) (low : BoundedNat (2^64)) (w : World)
    (hne : (metaOf m w).size ≠ low) :
    (_root_.Dynamic_field.has MetaKey m.val { dummy_field := false } (finalW m x low w)).1 = true ∧
      metaOf m (finalW m x low w) = pushed (metaOf m w) (addPath m x low w).1 ∧
      leafOf m low (finalW m x low w) = lowered (leafOf m low w) (metaOf m w).size x ∧
      leafOf m (metaOf m w).size (finalW m x low w) = added (leafOf m low w) x ∧
      (_root_.Dynamic_field.has LeafKey m.val { index := low } (finalW m x low w)).1 = true ∧
      (_root_.Dynamic_field.has LeafKey m.val { index := (metaOf m w).size } (finalW m x low w)).1 = true ∧
      ∀ j, j ≠ low → j ≠ (metaOf m w).size →
        leafOf m j (finalW m x low w) = leafOf m j w ∧
        (_root_.Dynamic_field.has LeafKey m.val { index := j } (finalW m x low w)).1 =
          (_root_.Dynamic_field.has LeafKey m.val { index := j } w).1 := by
  have hf := leaf_final_from_add m x low w
  have hl := leaf_low_from_lowW m x low w
  have hk : ∀ a b : BoundedNat (2^64), a ≠ b → ({ index := a } : LeafKey) ≠ { index := b } :=
    fun a b h e => h (by cases e; rfl)
  refine ⟨dynamic_field_has_set_same _ _ _ _, dynamic_field_borrow_set_same _ _ _ _, ?_, ?_, ?_, ?_, ?_⟩
  · unfold leafOf
    rw [borrow_of_codes m.val _ hf]
    unfold addW
    rw [DynamicFieldEffects.borrow_add_key_ne _ _ _ _ _ _ (hk _ _ (Ne.symm hne)), borrow_of_codes m.val _ hl]
    exact dynamic_field_borrow_set_same _ _ _ _
  · unfold leafOf
    rw [borrow_of_codes m.val _ hf]
    exact DynamicFieldEffects.borrow_add_same _ _ _ _
  · rw [has_of_codes m.val _ hf]
    unfold addW
    rw [DynamicFieldEffects.has_add_key_ne _ _ _ _ _ _ (hk _ _ (Ne.symm hne)), has_of_codes m.val _ hl]
    exact dynamic_field_has_set_same _ _ _ _
  · rw [has_of_codes m.val _ hf]
    exact dynamic_field_has_set_same _ _ _ _
  · intro j hjl hjn
    constructor
    · unfold leafOf
      rw [borrow_of_codes m.val _ hf]
      unfold addW
      rw [DynamicFieldEffects.borrow_add_key_ne _ _ _ _ _ _ (hk _ _ hjn), borrow_of_codes m.val _ hl]
      unfold lowW
      exact DynamicFieldEffects.borrow_set_key_ne _ _ _ _ _ _ (hk _ _ hjl)
    · rw [has_of_codes m.val _ hf]
      unfold addW
      rw [DynamicFieldEffects.has_add_key_ne _ _ _ _ _ _ (hk _ _ hjn), has_of_codes m.val _ hl]
      unfold lowW
      exact DynamicFieldEffects.has_set_key_ne _ _ _ _ _ _ (hk _ _ hjl)


theorem size_pair (u : _root_.Object.UID) (w : World) : size u w = ((size u w).1, w) := by
  unfold size
  simp only [dynamic_field_has_snd]
  split <;> simp [dynamic_field_borrow_snd]

theorem leaf_pair (u : _root_.Object.UID) (i : BoundedNat (2^64)) (w : World) :
    leaf u i w = ((leaf u i w).1, (leaf u i w).2.1, (leaf u i w).2.2.1, w) := by
  unfold leaf
  simp [dynamic_field_borrow_snd]

theorem root_pair (u : _root_.Object.UID) (w : World) : root u w = ((root u w).1, w) := by
  unfold root
  simp only [dynamic_field_has_snd]
  split <;> simp [dynamic_field_borrow_snd]

theorem is_known_root_pair (u : _root_.Object.UID) (r : BoundedNat (2^256)) (w : World) :
    is_known_root u r w = ((is_known_root u r w).1, w) := by
  unfold is_known_root
  simp only [dynamic_field_has_snd]
  split <;> simp [dynamic_field_borrow_snd]


@[simp] theorem size_snd (u : _root_.Object.UID) (w : World) : (size u w).2 = w := by
  rw [size_pair]

@[simp] theorem leaf_snd (u : _root_.Object.UID) (i : BoundedNat (2^64)) (w : World) : (leaf u i w).2.2.2 = w := by
  rw [leaf_pair]

@[simp] theorem root_snd (u : _root_.Object.UID) (w : World) : (root u w).2 = w := by
  rw [root_pair]

@[simp] theorem is_known_root_snd (u : _root_.Object.UID) (r : BoundedNat (2^256)) (w : World) :
    (is_known_root u r w).2 = w := by
  rw [is_known_root_pair]

theorem leaf_fields (m : Mutation _root_.Object.UID) (i : BoundedNat (2^64)) (w : World) :
    (leaf m.val i w).1 = (leafOf m i w).value ∧ (leaf m.val i w).2.1 = (leafOf m i w).next_index ∧
      (leaf m.val i w).2.2.1 = (leafOf m i w).next_value := ⟨rfl, rfl, rfl⟩

theorem size_of_has (m : Mutation _root_.Object.UID) (w : World)
    (h : (_root_.Dynamic_field.has MetaKey m.val { dummy_field := false } w).1 = true) :
    (size m.val w).1 = (metaOf m w).size := by
  unfold size
  simp [h, metaOf]

theorem root_of_has (m : Mutation _root_.Object.UID) (w : World)
    (h : (_root_.Dynamic_field.has MetaKey m.val { dummy_field := false } w).1 = true) :
    (root m.val w).1 = (metaOf m w).roots.getD (metaOf m w).root_at.val default := by
  unfold root
  simp [h, metaOf]

theorem known_of_has (m : Mutation _root_.Object.UID) (r : BoundedNat (2^256)) (w : World)
    (h : (_root_.Dynamic_field.has MetaKey m.val { dummy_field := false } w).1 = true) :
    (is_known_root m.val r w).1 = (BoundedNat.neq r 0 && (metaOf m w).roots.contains r) := by
  unfold is_known_root
  simp only [h, dynamic_field_has_snd, Bool.not_true, Bool.false_eq_true, if_false]
  cases hr : BoundedNat.neq r 0 <;> simp [metaOf]

theorem pushed_root (mt : Meta) (r : BoundedNat (2^256)) (h : (ringAt mt).val < mt.roots.length) :
    (pushed mt r).roots.getD (pushed mt r).root_at.val default = r := by
  simp [pushed, List.getD_eq_getElem?_getD, List.getElem?_set_self h]

theorem pushed_contains (mt : Meta) (r : BoundedNat (2^256)) (h : (ringAt mt).val < mt.roots.length) :
    (pushed mt r).roots.contains r = true := by
  simp only [pushed, List.contains_iff_mem]
  exact List.mem_iff_getElem.mpr ⟨(ringAt mt).val, by simpa using h, by simp⟩


/-- A returning `insert` hands back its mutation and changes no field under a key type outside the IMT's three. -/
theorem insert_frame (m : Mutation _root_.Object.UID) (x : BoundedNat (2^256)) (low : BoundedNat (2^64)) (w : World)
    (h : insert.aborts m x low w = .NoAbort) :
    (essey_v4.Spent_imt.insert m x low w).2.1 = m ∧
      ∀ c, ¬ ImtCode c → codeEntries c (essey_v4.Spent_imt.insert m x low w).2.2 = codeEntries c w := by
  rw [insert_eq m x low w h]
  exact ⟨rfl, fun c hc => (finalW_frame m x low _ c hc).trans (preW_frame m w c hc)⟩


theorem size_of_codes (u : _root_.Object.UID) {w w' : World} (h : codeEntries metaCode w' = codeEntries metaCode w) :
    (size u w').1 = (size u w).1 := by
  have eh : ∀ x : World, _root_.Dynamic_field.has MetaKey u { dummy_field := false } x =
      ((_root_.Dynamic_field.has MetaKey u { dummy_field := false } x).1, x) :=
    fun x => Prod.ext rfl (dynamic_field_has_snd _ _ _)
  have eb : ∀ x : World, _root_.Dynamic_field.borrow MetaKey Meta u { dummy_field := false } x =
      ((_root_.Dynamic_field.borrow MetaKey Meta u { dummy_field := false } x).1, x) :=
    fun x => Prod.ext rfl (dynamic_field_borrow_snd _ _ _)
  unfold size
  rw [eh w', eh w, has_of_codes u _ h]
  simp only []
  split
  · rfl
  · rw [eb w', eb w, borrow_of_codes u _ h]

theorem leaf_of_codes (u : _root_.Object.UID) (i : BoundedNat (2^64)) {w w' : World}
    (h : codeEntries leafCode w' = codeEntries leafCode w) : (leaf u i w').1 = (leaf u i w).1 := by
  have eb : ∀ x : World, _root_.Dynamic_field.borrow LeafKey Leaf u { index := i } x =
      ((_root_.Dynamic_field.borrow LeafKey Leaf u { index := i } x).1, x) :=
    fun x => Prod.ext rfl (dynamic_field_borrow_snd _ _ _)
  unfold leaf
  rw [eb w', eb w, borrow_of_codes u _ h]

/-- A returning `insert` grows the IMT by one leaf, `x`, at the index its size had (`spent_imt.move:41-46`). -/
theorem insert_size_leaf (m : Mutation _root_.Object.UID) (x : BoundedNat (2^256)) (low : BoundedNat (2^64))
    (w : World) (h : insert.aborts m x low w = .NoAbort) :
    (size m.val (essey_v4.Spent_imt.insert m x low w).2.2).1 = BoundedNat.add (size m.val w).1 1 ∧
      (leaf m.val (size m.val w).1 (essey_v4.Spent_imt.insert m x low w).2.2).1 = x := by
  obtain ⟨_, _, _, _, h4⟩ := cont_noabort m x low _ (pre_noabort m x low w h)
  obtain ⟨ha, _⟩ := cont4_noabort m x low _ h4
  obtain ⟨hm, hmeta, _, hnew, _, _, _⟩ := final_reads m x low _ (size_ne_low m x low _ ha)
  have hsz : (size m.val w).1 = (metaOf m (preW m w)).size := by
    unfold size preW metaOf
    cases hh : (_root_.Dynamic_field.has MetaKey m.val { dummy_field := false } w).1
    · simp only [hh, Bool.not_false, if_true, Bool.false_eq_true, if_false]
      rw [start_eq m w, DynamicFieldEffects.borrow_add_same]
    · simp [hh, dynamic_field_borrow_snd]
  rw [insert_eq m x low w h]
  refine ⟨?_, ?_⟩
  · rw [size_of_has _ _ hm, hmeta, hsz]
    rfl
  · rw [hsz, (leaf_fields m _ _).1, hnew]
    rfl


theorem root_of_codes (u : _root_.Object.UID) {w w' : World} (h : codeEntries metaCode w' = codeEntries metaCode w) :
    (root u w').1 = (root u w).1 := by
  have eh : ∀ x : World, _root_.Dynamic_field.has MetaKey u { dummy_field := false } x =
      ((_root_.Dynamic_field.has MetaKey u { dummy_field := false } x).1, x) :=
    fun x => Prod.ext rfl (dynamic_field_has_snd _ _ _)
  have eb : ∀ x : World, _root_.Dynamic_field.borrow MetaKey Meta u { dummy_field := false } x =
      ((_root_.Dynamic_field.borrow MetaKey Meta u { dummy_field := false } x).1, x) :=
    fun x => Prod.ext rfl (dynamic_field_borrow_snd _ _ _)
  unfold root
  rw [eh w', eh w, has_of_codes u _ h]
  simp only []
  split
  · rfl
  · rw [eb w', eb w, borrow_of_codes u _ h]

theorem known_of_codes (u : _root_.Object.UID) (r : BoundedNat (2^256)) {w w' : World}
    (h : codeEntries metaCode w' = codeEntries metaCode w) : (is_known_root u r w').1 = (is_known_root u r w).1 := by
  have eh : ∀ x : World, _root_.Dynamic_field.has MetaKey u { dummy_field := false } x =
      ((_root_.Dynamic_field.has MetaKey u { dummy_field := false } x).1, x) :=
    fun x => Prod.ext rfl (dynamic_field_has_snd _ _ _)
  have eb : ∀ x : World, _root_.Dynamic_field.borrow MetaKey Meta u { dummy_field := false } x =
      ((_root_.Dynamic_field.borrow MetaKey Meta u { dummy_field := false } x).1, x) :=
    fun x => Prod.ext rfl (dynamic_field_borrow_snd _ _ _)
  unfold is_known_root
  rw [eh w', eh w, has_of_codes u _ h]
  simp only []
  split
  · rfl
  · rw [eb w', eb w, borrow_of_codes u _ h]

end Proofs.ImtFrame
