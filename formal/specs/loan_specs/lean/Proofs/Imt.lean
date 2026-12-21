import Proofs.BookSpend

/-! Keeper read's spent IMT (`spent_imt.move`, `state_book.move:93-117`) over the generated model: the list stays
sorted and linked across inserts, the ring holds exactly the last 8 roots and `is_known_root` accepts exactly those,
`apply` needs a hint and inserts its nullifier, and the book's other functions leave the IMT's fields alone. -/
namespace Proofs.Imt

open essey_v4.Spent_imt Proofs.ImtFrame

/-- `w'` holds the same fields as `w` under the three IMT key types, on every object. -/
def SameImt (w w' : World) : Prop := ∀ c, ImtCode c → codeEntries c w' = codeEntries c w

theorem sameImt_refl (w : World) : SameImt w w := fun _ _ => rfl

theorem sameImt_trans {a b c : World} (h1 : SameImt a b) (h2 : SameImt b c) : SameImt a c :=
  fun k hk => (h2 k hk).trans (h1 k hk)

/-- A write under a key type outside the IMT's three leaves its fields as they were. -/
theorem sameImt_set {K V : Type} [hk : HasCode _root_.TyCode K] [hv : HasCode _root_.TyCode V] [DecidableEq K]
    (hne : ¬ ImtCode hk.code) (uid : _root_.Object.UID) (k : K) (v : V) (w : World) :
    SameImt w (_root_.Dynamic_field.set K V uid k v w) :=
  fun c hc => codeEntries_set c (fun h => hne (h ▸ hc)) uid k v w

theorem sameImt_remove {K V : Type} [hk : HasCode _root_.TyCode K] [hv : HasCode _root_.TyCode V] [DecidableEq K]
    [Inhabited V] (hne : ¬ ImtCode hk.code) (uid : _root_.Object.UID) (k : K) (w : World) :
    SameImt w (_root_.Dynamic_field.remove K V uid k w).2 :=
  fun c hc => Proofs.BookSpend.entriesOf_remove c (fun h => hne (h ▸ hc)) uid k w

section reads

variable (m : Mutation _root_.Object.UID) {w w' : World} (h : SameImt w w')

include h

theorem has_meta_same : (_root_.Dynamic_field.has MetaKey m.val { dummy_field := false } w').1 =
    (_root_.Dynamic_field.has MetaKey m.val { dummy_field := false } w).1 :=
  has_of_codes _ _ (h metaCode (Or.inl rfl))

theorem metaOf_same : metaOf m w' = metaOf m w := borrow_of_codes _ _ (h metaCode (Or.inl rfl))

theorem has_leaf_same (i : BoundedNat (2^64)) : (_root_.Dynamic_field.has LeafKey m.val { index := i } w').1 =
    (_root_.Dynamic_field.has LeafKey m.val { index := i } w).1 :=
  has_of_codes _ _ (h leafCode (Or.inr (Or.inr rfl)))

theorem leafOf_same (i : BoundedNat (2^64)) : leafOf m i w' = leafOf m i w :=
  borrow_of_codes _ _ (h leafCode (Or.inr (Or.inr rfl)))

theorem known_same (r : BoundedNat (2^256)) : (is_known_root m.val r w').1 = (is_known_root m.val r w).1 :=
  known_of_codes _ _ (h metaCode (Or.inl rfl))

end reads

/-- The leaves are exactly indices `0 .. size-1`, and each leaf either ends the list (`next_value` 0) or links to the
leaf holding its `next_value`, which is larger than its own value: a sorted linked list. -/
def Listed (m : Mutation _root_.Object.UID) (w : World) : Prop :=
  (∀ i : BoundedNat (2^64), (_root_.Dynamic_field.has LeafKey m.val { index := i } w).1 = true ↔
    i.val < (metaOf m w).size.val) ∧
  ∀ i : BoundedNat (2^64), i.val < (metaOf m w).size.val →
    (leafOf m i w).next_value.val = 0 ∨
      ((leafOf m i w).value.val < (leafOf m i w).next_value.val ∧
        (leafOf m i w).next_index.val < (metaOf m w).size.val ∧
        (leafOf m (leafOf m i w).next_index w).value = (leafOf m i w).next_value)

/-- No leaf field yet: the book before its first insert. -/
def Fresh (m : Mutation _root_.Object.UID) (w : World) : Prop :=
  ∀ i : BoundedNat (2^64), (_root_.Dynamic_field.has LeafKey m.val { index := i } w).1 = false

/-- The IMT of the book whose `UID` `m` holds is a sorted linked list once it has a `Meta` field, and empty before. -/
def Sorted (m : Mutation _root_.Object.UID) (w : World) : Prop :=
  ((_root_.Dynamic_field.has MetaKey m.val { dummy_field := false } w).1 = true → Listed m w) ∧
    ((_root_.Dynamic_field.has MetaKey m.val { dummy_field := false } w).1 = false → Fresh m w)

theorem u64_add_one (a : BoundedNat (2^64)) (h : a.val < 2 ^ 32) : (BoundedNat.add a 1).val = a.val + 1 := by
  simp only [BoundedNat.add]
  simp only [show (2:Nat)^64 > 0 by decide, dite_true]
  exact Nat.mod_eq_of_lt (by show a.val + 1 < 2^64; omega)

theorem bn64_ext {a b : BoundedNat (2^64)} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  simp only at h
  subst h
  rfl

/-- One returning `insert` on a listed IMT keeps it listed (`spent_imt.move:31-47`). -/
theorem listed_step (m : Mutation _root_.Object.UID) (x : BoundedNat (2^256)) (low : BoundedNat (2^64)) (w : World)
    (hL : Listed m w) (hmeta : (_root_.Dynamic_field.has MetaKey m.val { dummy_field := false } w).1 = true)
    (h : insert.aborts.cont_0 x low m w = .NoAbort) : Listed m (finalW m x low w) := by
  obtain ⟨_, hn, hl, hg, h4⟩ := cont_noabort m x low w h
  obtain ⟨ha, _⟩ := cont4_noabort m x low w h4
  have hne := size_ne_low m x low w ha
  obtain ⟨_, hM, hlow, hnew, hhl, hhn, hother⟩ := final_reads m x low w hne
  obtain ⟨hP1, hP2⟩ := hL
  have hsize : (metaOf m (finalW m x low w)).size.val = (metaOf m w).size.val + 1 := by
    rw [hM]
    exact u64_add_one _ hn
  have hlowlt : low.val < (metaOf m w).size.val := (hP1 low).mp hl
  have hne' : ∀ j : BoundedNat (2^64), j.val < (metaOf m w).size.val → j ≠ (metaOf m w).size :=
    fun j hj e => by rw [e] at hj; omega
  obtain ⟨hv, hnx⟩ := hg
  have hx0 : x.val ≠ 0 := by omega
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [hsize]
    by_cases hil : i = low
    · subst hil
      rw [hhl]
      simp only [true_iff]
      omega
    · by_cases hin : i = (metaOf m w).size
      · subst hin
        rw [hhn]
        simp
      · rw [(hother i hil hin).2, hP1 i]
        have : i.val ≠ (metaOf m w).size.val := fun e => hin (bn64_ext e)
        omega
  · rw [hsize] at hi
    rw [hsize]
    by_cases hil : i = low
    · subst hil
      right
      rw [hlow]
      simp only [lowered]
      refine ⟨hv, by omega, ?_⟩
      rw [hnew]
      rfl
    · by_cases hin : i = (metaOf m w).size
      · subst hin
        rw [hnew]
        simp only [added]
        rcases hP2 low hlowlt with h0 | ⟨hvo, hio, hlo⟩
        · left
          exact h0
        · rcases hnx with h0 | hxn
          · left
            exact h0
          · right
            have hnl : (leafOf m low w).next_index ≠ low := by
              intro e
              rw [e] at hlo
              have := congrArg BoundedNat.val hlo
              omega
            refine ⟨hxn, by omega, ?_⟩
            rw [(hother _ hnl (hne' _ hio)).1, hlo]
      · have hi' : i.val < (metaOf m w).size.val := by
          have : i.val ≠ (metaOf m w).size.val := fun e => hin (bn64_ext e)
          omega
        rw [(hother i hil hin).1]
        rcases hP2 i hi' with h0 | ⟨hvi, hii, hli⟩
        · left
          exact h0
        · right
          refine ⟨hvi, by omega, ?_⟩
          by_cases hj : (leafOf m i w).next_index = low
          · rw [hj, hlow]
            simp only [lowered]
            rw [← hli, hj]
          · rw [(hother _ hj (hne' _ hii)).1, hli]

/-- The world `start` leaves on a fresh book holds the zero leaf alone, listed (`spent_imt.move:78-85`). -/
theorem start_listed (m : Mutation _root_.Object.UID) (w : World) (hf : Fresh m w) :
    (_root_.Dynamic_field.has MetaKey m.val { dummy_field := false } (start m w).2).1 = true ∧
      Listed m (start m w).2 := by
  rw [start_eq m w]
  have hw := (write_path_frame m zeros 0 (leaf_hash { value := 0, next_index := 0, next_value := 0 })
    (_root_.Dynamic_field.add LeafKey Leaf m.val { index := 0 } { value := 0, next_index := 0, next_value := 0 } w)).2
    leafCode (by decide)
  have hk : codeEntries leafCode (_root_.Dynamic_field.add MetaKey Meta m.val { dummy_field := false }
      { zeros := zeros, roots := firstRing (write_path m zeros 0 (leaf_hash { value := 0, next_index := 0, next_value := 0 })
            (_root_.Dynamic_field.add LeafKey Leaf m.val { index := 0 } { value := 0, next_index := 0, next_value := 0 }
              w)).1,
        root_at := 0, size := 1 }
      (write_path m zeros 0 (leaf_hash { value := 0, next_index := 0, next_value := 0 })
        (_root_.Dynamic_field.add LeafKey Leaf m.val { index := 0 } { value := 0, next_index := 0, next_value := 0 }
          w)).2.2) =
      codeEntries leafCode (_root_.Dynamic_field.add LeafKey Leaf m.val { index := 0 }
        { value := 0, next_index := 0, next_value := 0 } w) := by
    rw [show _root_.Dynamic_field.add MetaKey Meta _ _ _ _ = _root_.Dynamic_field.set MetaKey Meta _ _ _ _ from rfl,
      codeEntries_set leafCode (by decide), hw]
  refine ⟨dynamic_field_has_set_same _ _ _ _, fun i => ?_, fun i hi => ?_⟩
  · rw [has_of_codes m.val _ hk]
    unfold metaOf
    rw [DynamicFieldEffects.borrow_add_same]
    by_cases h0 : i = 0
    · subst h0
      simp only [_root_.Dynamic_field.add, dynamic_field_has_set_same, true_iff]
      show (0 : Nat) < 1
      decide
    · rw [DynamicFieldEffects.has_add_key_ne _ _ _ _ _ _ (fun e => h0 (by cases e; rfl)), hf i]
      have : i.val ≠ 0 := fun e => h0 (bn64_ext e)
      simp only [Bool.false_eq_true, false_iff]
      show ¬ i.val < (1 : BoundedNat (2^64)).val
      have h1 : (1 : BoundedNat (2^64)).val = 1 := rfl
      omega
  · left
    unfold metaOf at hi
    rw [DynamicFieldEffects.borrow_add_same] at hi
    have h1 : (1 : BoundedNat (2^64)).val = 1 := rfl
    have hi0 : i = 0 := bn64_ext (by show i.val = 0; simp at hi; omega)
    subst hi0
    unfold leafOf
    rw [borrow_of_codes m.val _ hk, DynamicFieldEffects.borrow_add_same]
    rfl

theorem preW_has (m : Mutation _root_.Object.UID) (w : World) (hs : Sorted m w) :
    (_root_.Dynamic_field.has MetaKey m.val { dummy_field := false } (preW m w)).1 = true ∧ Listed m (preW m w) := by
  unfold preW
  cases hh : (_root_.Dynamic_field.has MetaKey m.val { dummy_field := false } w).1
  · simp only [Bool.false_eq_true, if_false]
    exact start_listed m w (hs.2 hh)
  · simp only [if_true]
    exact ⟨hh, hs.1 hh⟩

/-- L-IMT-1: a returning `insert` keeps the IMT a sorted linked list, and leaves it with a `Meta` field. -/
theorem sorted_insert (m : Mutation _root_.Object.UID) (x : BoundedNat (2^256)) (low : BoundedNat (2^64)) (w : World)
    (hs : Sorted m w) (h : insert.aborts m x low w = .NoAbort) :
    (_root_.Dynamic_field.has MetaKey m.val { dummy_field := false } (essey_v4.Spent_imt.insert m x low w).2.2).1 =
      true ∧ Sorted m (essey_v4.Spent_imt.insert m x low w).2.2 := by
  obtain ⟨hm3, hl3⟩ := preW_has m w hs
  have hL := listed_step m x low (preW m w) hl3 hm3 (pre_noabort m x low w h)
  obtain ⟨_, _, _, _, h4⟩ := cont_noabort m x low _ (pre_noabort m x low w h)
  obtain ⟨ha, _⟩ := cont4_noabort m x low _ h4
  have hmF := (final_reads m x low _ (size_ne_low m x low _ ha)).1
  rw [insert_eq m x low w h]
  exact ⟨hmF, fun _ => hL, fun hf => by rw [hmF] at hf; cases hf⟩

/-- L-IMT-2: a hint whose leaf is missing, or whose gap does not hold `x`, is refused: on a book with a `Meta` field and
room, `insert` aborts with `E_LOW` (47_016) and its model leaves the world as it was. -/
theorem insert_wrong_hint (m : Mutation _root_.Object.UID) (x : BoundedNat (2^256)) (low : BoundedNat (2^64))
    (w : World) (hm : (_root_.Dynamic_field.has MetaKey m.val { dummy_field := false } w).1 = true)
    (hb : _root_.Dynamic_field.borrow.aborts MetaKey Meta m.val { dummy_field := false } w = false)
    (hn : (metaOf m w).size.val < 2 ^ 32)
    (hlb : (_root_.Dynamic_field.has LeafKey m.val { index := low } w).1 = true →
      _root_.Dynamic_field.borrow.aborts LeafKey Leaf m.val { index := low } w = false)
    (hbad : ¬ ((_root_.Dynamic_field.has LeafKey m.val { index := low } w).1 = true ∧ InGap (leafOf m low w) x)) :
    insert.aborts m x low w = .Aborted { code := large_uint_u64_47016 } ∧
      (essey_v4.Spent_imt.insert m x low w).2.2 = w := by
  have hsh : ((1 : BoundedNat (2^64)) <<< (32 : BoundedNat (2^8))).val = 2 ^ 32 := by decide
  have hnB : BoundedNat.lt (metaOf m w).size ((1 : BoundedNat (2^64)) <<< (32 : BoundedNat (2^8))) = true := by
    unfold BoundedNat.lt
    rw [hsh]
    exact Nat.blt_eq.mpr hn
  have hs : BoundedNat.shl_bounded_aborts (1 : BoundedNat (2^64)) (32 : BoundedNat (2^8)) = false := by decide
  have z0 : (0 : BoundedNat (2^256)).val = 0 := rfl
  have hgap : ¬ (_root_.Dynamic_field.has LeafKey m.val { index := low } w).1 = true ∨
      ((_root_.Dynamic_field.has LeafKey m.val { index := low } w).1 = true ∧ ¬ InGap (leafOf m low w) x) := by
    by_cases hh : (_root_.Dynamic_field.has LeafKey m.val { index := low } w).1 = true
    · exact Or.inr ⟨hh, fun hg => hbad ⟨hh, hg⟩⟩
    · exact Or.inl hh
  unfold metaOf at hnB
  constructor
  · unfold insert.aborts insert.aborts.cont_0
    simp only [dynamic_field_has_snd, dynamic_field_borrow_snd, hm, Bool.not_true, Bool.false_eq_true, if_false,
      hb, hs, hnB, if_true]
    rcases hgap with hh | ⟨hh, hg⟩
    · simp only [Bool.not_eq_true] at hh
      simp [hh]
    · simp only [hh, if_true, hlb hh, Bool.false_eq_true, if_false]
      unfold InGap leafOf at hg
      by_cases hv : (_root_.Dynamic_field.borrow LeafKey Leaf m.val { index := low } w).1.value.val < x.val
      · have hnx : ¬ ((_root_.Dynamic_field.borrow LeafKey Leaf m.val { index := low } w).1.next_value.val = 0 ∨
            x.val < (_root_.Dynamic_field.borrow LeafKey Leaf m.val { index := low } w).1.next_value.val) :=
          fun hh => hg ⟨hv, hh⟩
        simp only [not_or] at hnx
        simp [BoundedNat.lt, BoundedNat.eq, z0, hv, hnx.1, hnx.2, Nat.blt_eq]
      · simp [BoundedNat.lt, hv, Nat.blt_eq]
  · unfold essey_v4.Spent_imt.insert
    simp only [dynamic_field_has_snd, dynamic_field_borrow_snd, hm, Bool.not_true, Bool.false_eq_true, if_false,
      hnB, if_true]
    rcases hgap with hh | ⟨hh, hg⟩
    · simp only [Bool.not_eq_true] at hh
      simp [hh]
    · simp only [hh, if_true]
      unfold InGap leafOf at hg
      by_cases hv : (_root_.Dynamic_field.borrow LeafKey Leaf m.val { index := low } w).1.value.val < x.val
      · have hnx : ¬ ((_root_.Dynamic_field.borrow LeafKey Leaf m.val { index := low } w).1.next_value.val = 0 ∨
            x.val < (_root_.Dynamic_field.borrow LeafKey Leaf m.val { index := low } w).1.next_value.val) :=
          fun hh => hg ⟨hv, hh⟩
        simp only [not_or] at hnx
        simp [BoundedNat.lt, BoundedNat.eq, z0, hv, hnx.1, hnx.2, Nat.blt_eq]
      · simp [BoundedNat.lt, hv, Nat.blt_eq]

/-- L-IMT-2, the other direction: an `insert` that returns found the hint's leaf, `x` strictly inside its gap. -/
theorem insert_hint_valid (m : Mutation _root_.Object.UID) (x : BoundedNat (2^256)) (low : BoundedNat (2^64))
    (w : World) (h : insert.aborts m x low w = .NoAbort) :
    (_root_.Dynamic_field.has LeafKey m.val { index := low } (preW m w)).1 = true ∧
      InGap (leafOf m low (preW m w)) x := by
  obtain ⟨_, _, hl, hg, _⟩ := cont_noabort m x low _ (pre_noabort m x low w h)
  exact ⟨hl, hg⟩

/-- The ring of `M` against the root history `hs`, newest first: 8 slots, the pointer on the newest, and the
slot `j` places behind the pointer holding the `j`-th newest root, or 0 when the history is shorter. -/
def RingOf (M : Meta) (hs : List (BoundedNat (2^256))) : Prop :=
  M.roots.length = 8 ∧ M.root_at.val < 8 ∧
    ∀ j, j < 8 → M.roots.getD ((M.root_at.val + 8 - j) % 8) 0 = hs.getD j 0

theorem ring_first (z : List (BoundedNat (2^256))) (r0 : BoundedNat (2^256)) :
    RingOf { zeros := z, roots := firstRing r0, root_at := 0, size := 1 } [r0] := by
  refine ⟨by simp [firstRing], by show (0 : BoundedNat (2^64)).val < 8; decide, fun j hj => ?_⟩
  have z0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  simp only [z0, Nat.zero_add]
  rcases j with _ | j
  · simp [firstRing]
  · have hidx : (8 - (j + 1)) % 8 = 7 - j := by omega
    rw [hidx]
    simp [firstRing, List.getD_eq_getElem?_getD, show 7 - j < 8 by omega, show 7 - j ≠ 0 by omega]

/-- L-IMT-3, one step: pushing a root keeps the ring the last 8 of the history (`spent_imt.move:43-45`). -/
theorem ring_push (M : Meta) (hs : List (BoundedNat (2^256))) (r : BoundedNat (2^256)) (h : RingOf M hs) :
    RingOf (pushed M r) (r :: hs) := by
  obtain ⟨hlen, hat, hring⟩ := h
  have hadd : (BoundedNat.add M.root_at (1 : BoundedNat (2^64))).val = M.root_at.val + 1 := by
    simp only [BoundedNat.add]
    simp only [show (2:Nat)^64 > 0 by decide, dite_true]
    exact Nat.mod_eq_of_lt (by show M.root_at.val + 1 < 2^64; omega)
  have hat' : (ringAt M).val = (M.root_at.val + 1) % 8 := by
    show (BoundedNat.add M.root_at 1).val % (8 : BoundedNat (2^64)).val = _
    rw [hadd]
    rfl
  refine ⟨by simp [pushed, hlen], by simp only [pushed]; rw [hat']; omega, fun j hj => ?_⟩
  simp only [pushed]
  rw [hat']
  rcases j with _ | j
  · have : ((M.root_at.val + 1) % 8 + 8 - 0) % 8 = (M.root_at.val + 1) % 8 := by omega
    rw [this, List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hlen]; omega)]
    rfl
  · have hidx : ((M.root_at.val + 1) % 8 + 8 - (j + 1)) % 8 = (M.root_at.val + 8 - j) % 8 := by omega
    have hne : (M.root_at.val + 1) % 8 ≠ (M.root_at.val + 8 - j) % 8 := by omega
    rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD,
      hring j (by omega)]
    simp

/-- The 8 slots behind the pointer are the 8 slots of the ring. -/
theorem ring_mem (M : Meta) (hs : List (BoundedNat (2^256))) (h : RingOf M hs) (r : BoundedNat (2^256)) :
    r ∈ M.roots ↔ ∃ j, j < 8 ∧ hs.getD j 0 = r := by
  obtain ⟨hlen, hat, hring⟩ := h
  constructor
  · intro hr
    obtain ⟨i, hi, hir⟩ := List.mem_iff_getElem.mp hr
    rw [hlen] at hi
    refine ⟨(M.root_at.val + 8 - i) % 8, Nat.mod_lt _ (by decide), ?_⟩
    rw [← hring _ (Nat.mod_lt _ (by decide))]
    have : (M.root_at.val + 8 - (M.root_at.val + 8 - i) % 8) % 8 = i := by omega
    rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact hi)]
    simpa using hir
  · rintro ⟨j, hj, hjr⟩
    rw [← hring j hj] at hjr
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact Nat.mod_lt _ (by decide))] at hjr
    simp only [Option.getD_some] at hjr
    rw [← hjr]
    exact List.getElem_mem _

/-- L-IMT-3: on a ring of history `hs`, a nonzero root is in the ring exactly when it is one of the 8 newest. -/
theorem getD_lt {α : Type} (l : List α) (i : Nat) (d : α) (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem getD_ge {α : Type} (l : List α) (i : Nat) (d : α) (h : l.length ≤ i) : l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

theorem neq_zero_iff (r : BoundedNat (2^256)) : BoundedNat.neq r 0 = true ↔ r.val ≠ 0 := by
  have z0 : (0 : BoundedNat (2^256)).val = 0 := rfl
  unfold BoundedNat.neq
  rw [z0]
  cases h : Nat.beq r.val 0
  · simp only [Bool.not_false, true_iff]
    intro e
    rw [e] at h
    cases h
  · simp only [Bool.not_true, Bool.false_eq_true, false_iff, Classical.not_not]
    exact Nat.eq_of_beq_eq_true h

theorem ring_known (M : Meta) (hs : List (BoundedNat (2^256))) (h : RingOf M hs) (r : BoundedNat (2^256)) :
    (BoundedNat.neq r 0 && M.roots.contains r) = true ↔ r.val ≠ 0 ∧ r ∈ hs.take 8 := by
  simp only [Bool.and_eq_true, List.contains_iff_mem, ring_mem M hs h r, neq_zero_iff]
  constructor
  · rintro ⟨hr0, j, hj, hjr⟩
    refine ⟨hr0, ?_⟩
    rcases Nat.lt_or_ge j hs.length with hjl | hjl
    · rw [getD_lt _ _ _ hjl] at hjr
      rw [← hjr]
      exact List.mem_iff_getElem.mpr ⟨j, by simp [List.length_take]; omega, by simp [List.getElem_take]⟩
    · rw [getD_ge _ _ _ hjl] at hjr
      exact absurd (by rw [← hjr]; rfl) hr0
  · rintro ⟨hr0, hmem⟩
    refine ⟨hr0, ?_⟩
    obtain ⟨j, hj, hjr⟩ := List.mem_iff_getElem.mp hmem
    simp only [List.length_take] at hj
    refine ⟨j, by omega, ?_⟩
    rw [getD_lt _ _ _ (by omega), ← hjr]
    simp [List.getElem_take]

/-- The root history an `insert` continues: the book's own when it has a `Meta` field, else the root `start` writes. -/
def histFrom (m : Mutation _root_.Object.UID) (w : World) (hs : List (BoundedNat (2^256))) :
    List (BoundedNat (2^256)) :=
  if (_root_.Dynamic_field.has MetaKey m.val { dummy_field := false } w).1 then hs
  else [(write_path m zeros 0 (leaf_hash { value := 0, next_index := 0, next_value := 0 })
    (_root_.Dynamic_field.add LeafKey Leaf m.val { index := 0 } { value := 0, next_index := 0, next_value := 0 } w)).1]

/-- The IMT state: a sorted linked list, and once there is a `Meta` field, a ring of history `hs`. -/
def ImtOk (m : Mutation _root_.Object.UID) (w : World) (hs : List (BoundedNat (2^256))) : Prop :=
  Sorted m w ∧ ((_root_.Dynamic_field.has MetaKey m.val { dummy_field := false } w).1 = true → RingOf (metaOf m w) hs)

theorem preW_ring (m : Mutation _root_.Object.UID) (w : World) (hs : List (BoundedNat (2^256))) (h : ImtOk m w hs) :
    RingOf (metaOf m (preW m w)) (histFrom m w hs) := by
  unfold preW histFrom
  cases hh : (_root_.Dynamic_field.has MetaKey m.val { dummy_field := false } w).1
  · simp only [Bool.false_eq_true, if_false]
    rw [start_eq]
    unfold metaOf
    rw [DynamicFieldEffects.borrow_add_same]
    exact ring_first _ _
  · simp only [if_true]
    exact h.2 hh

/-- L-IMT-3 and L-IMT-1 over one `insert`: the state stays sorted, and the ring takes the root `insert` returns. -/
theorem ok_insert (m : Mutation _root_.Object.UID) (x : BoundedNat (2^256)) (low : BoundedNat (2^64)) (w : World)
    (hs : List (BoundedNat (2^256))) (hok : ImtOk m w hs) (h : insert.aborts m x low w = .NoAbort) :
    ImtOk m (essey_v4.Spent_imt.insert m x low w).2.2
      ((essey_v4.Spent_imt.insert m x low w).1 :: histFrom m w hs) := by
  obtain ⟨hmF, hS⟩ := sorted_insert m x low w hok.1 h
  refine ⟨hS, fun _ => ?_⟩
  have hR := preW_ring m w hs hok
  obtain ⟨_, _, _, _, h4⟩ := cont_noabort m x low _ (pre_noabort m x low w h)
  obtain ⟨ha, _⟩ := cont4_noabort m x low _ h4
  have hM := (final_reads m x low _ (size_ne_low m x low _ ha)).2.1
  rw [insert_eq m x low w h]
  simp only []
  rw [hM]
  exact ring_push _ _ _ hR

theorem ok_same (m : Mutation _root_.Object.UID) {w w' : World} (hs : List (BoundedNat (2^256))) (hok : ImtOk m w hs)
    (h : SameImt w w') : ImtOk m w' hs := by
  obtain ⟨⟨hL, hF⟩, hR⟩ := hok
  have hmeta := has_meta_same m h
  have hmo := metaOf_same m h
  have hlv := leafOf_same m h
  have hhl := has_leaf_same m h
  refine ⟨⟨fun hm => ?_, fun hm => ?_⟩, fun hm => ?_⟩
  · obtain ⟨h1, h2⟩ := hL (hmeta ▸ hm)
    refine ⟨fun i => by rw [hhl, hmo]; exact h1 i, fun i hi => ?_⟩
    rw [hmo] at hi ⊢
    rw [hlv, hlv]
    exact h2 i hi
  · intro i
    rw [hhl]
    exact hF (hmeta ▸ hm) i
  · rw [hmo]
    exact hR (hmeta ▸ hm)

/-- Every change of the IMT of the book whose `UID` is `u`: a returning `insert` on a mutation of that `UID`, or a
change that leaves the IMT's fields as they were (the book's other functions are proven such below; for code outside
`state_book.move` and `spent_imt.move` it is Move's rule that only `spent_imt` packs its three keys, assumed here). -/
inductive Run (u : _root_.Object.UID) : World × List (BoundedNat (2^256)) → World × List (BoundedNat (2^256)) → Prop
  | refl (s : World × List (BoundedNat (2^256))) : Run u s s
  | insert {s : World × List (BoundedNat (2^256))} (m : Mutation _root_.Object.UID) (hm : m.val = u)
      (x : BoundedNat (2^256)) (low : BoundedNat (2^64)) (w : World) (hs : List (BoundedNat (2^256)))
      (prev : Run u s (w, hs)) (h : insert.aborts m x low w = .NoAbort) :
      Run u s ((essey_v4.Spent_imt.insert m x low w).2.2,
        (essey_v4.Spent_imt.insert m x low w).1 :: histFrom m w hs)
  | same {s : World × List (BoundedNat (2^256))} (w w' : World) (hs : List (BoundedNat (2^256)))
      (prev : Run u s (w, hs)) (h : SameImt w w') : Run u s (w', hs)

/-- The IMT state reads the book only through its `UID`. -/
theorem ok_val {m m' : Mutation _root_.Object.UID} (e : m.val = m'.val) {w : World} {hs : List (BoundedNat (2^256))}
    (h : ImtOk m w hs) : ImtOk m' w hs := by
  unfold ImtOk Sorted Listed Fresh metaOf leafOf at *
  rw [← e]
  exact h

theorem run_ok (m : Mutation _root_.Object.UID) {s t : World × List (BoundedNat (2^256))} (hr : Run m.val s t)
    (h0 : ImtOk m s.1 s.2) : ImtOk m t.1 t.2 := by
  induction hr with
  | refl => exact h0
  | insert m' hm x low w hs _ h ih =>
    exact ok_val hm (ok_insert m' x low w hs (ok_val hm.symm ih) h)
  | same w w' hs _ h ih => exact ok_same m hs ih h

/-- L-IMT-3 over call sequences: from a book with no IMT field yet, after any run, `is_known_root` accepts exactly the
empty tree's root before the first insert, and after it exactly the nonzero roots among the 8 newest of the history
(the root `start` wrote, then each root an `insert` returned). -/
theorem known_exactly (m : Mutation _root_.Object.UID) (w0 : World) (hf : Fresh m w0)
    (hm0 : (_root_.Dynamic_field.has MetaKey m.val { dummy_field := false } w0).1 = false) {w : World}
    {hs : List (BoundedNat (2^256))} (hr : Run m.val (w0, []) (w, hs)) (r : BoundedNat (2^256)) :
    ((_root_.Dynamic_field.has MetaKey m.val { dummy_field := false } w).1 = true →
        ((is_known_root m.val r w).1 = true ↔ r.val ≠ 0 ∧ r ∈ hs.take 8)) ∧
      ((_root_.Dynamic_field.has MetaKey m.val { dummy_field := false } w).1 = false →
        ((is_known_root m.val r w).1 = true ↔ r = empty_root)) := by
  have hs0 : Sorted m w0 := ⟨fun h => (by rw [hm0] at h; cases h), fun _ => hf⟩
  have hr0 : (_root_.Dynamic_field.has MetaKey m.val { dummy_field := false } w0).1 = true →
      RingOf (metaOf m w0) [] := fun h => by rw [hm0] at h; cases h
  have hok : ImtOk m w hs := run_ok m hr ⟨hs0, hr0⟩
  have hb : ∀ a b : BoundedNat (2^256), BoundedNat.eq a b = true ↔ a = b := by
    intro a b
    unfold BoundedNat.eq
    rw [Nat.beq_eq]
    constructor
    · intro e
      cases a
      cases b
      simp only at e
      subst e
      rfl
    · intro e
      rw [e]
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · rw [known_of_has m r w hm]
    exact ring_known _ _ (hok.2 hm) r
  · unfold is_known_root
    simp only [dynamic_field_has_snd, hm, Bool.not_false, if_true]
    exact hb r empty_root

/-- The book's other functions leave the IMT's fields as they were. -/
theorem imt_hint_same (book : Mutation essey_v4.State_book.StateBook) (low : BoundedNat (2^64)) (w : World) :
    SameImt w (essey_v4.State_book.imt_hint book low w).2 := by
  rw [(Proofs.BookSpend.imt_hint_eq book low w).2]
  exact sameImt_set (by simp [ImtCode]) _ _ _ _

theorem roll_same (book : Mutation essey_v4.State_book.StateBook) (w : World)
    (h : essey_v4.State_book.roll.aborts book w = .NoAbort) : SameImt w (essey_v4.State_book.roll book w).2 := by
  have hf := (Proofs.BookSpend.roll_noabort book w h).1
  unfold essey_v4.State_book.roll
  simp only [hf, if_true, Proofs.BookSpend.entriesOf_emit]
  intro c hc
  show codeEntries c (_root_.Event.emit _ _ _) = _
  exact (Proofs.BookSpend.entriesOf_emit c _ _ _).trans (codeEntries_set c (fun e => by
    rcases hc with e' | e' | e' <;> rw [e'] at e <;> cases e) _ _ _ _)

theorem mark_faulted_same (book : Mutation essey_v4.State_book.StateBook) (leaf : BoundedNat (2^256)) (w : World)
    (h : essey_v4.State_book.mark_faulted.aborts book leaf w = .NoAbort) :
    SameImt w (essey_v4.State_book.mark_faulted book leaf w).2 := by
  have hr := Proofs.BookSpend.mark_faulted_noabort book leaf w h
  intro c hc
  have hne : ∀ c', (c' = _root_.TyCode.essey_v4__state_book__FaultTreeKey ∨
      c' = _root_.TyCode.essey_v4__state_book__LeafKey) → c' ≠ c := by
    intro c' hc' e
    subst e
    rcases hc with e1 | e1 | e1 <;> rcases hc' with e2 | e2 <;> rw [e1] at e2 <;> cases e2
  have hFT : ∀ u k (v : essey_v4.State_tree.Tree) w',
      codeEntries c (_root_.Dynamic_field.set essey_v4.State_book.FaultTreeKey essey_v4.State_tree.Tree u k v w') =
        codeEntries c w' := fun u k v w' => codeEntries_set c (hne _ (Or.inl rfl)) u k v w'
  have hLK : ∀ u k (v : essey_v4.State_book.Record) w',
      codeEntries c (_root_.Dynamic_field.set essey_v4.State_book.LeafKey essey_v4.State_book.Record u k v w') =
        codeEntries c w' := fun u k v w' => codeEntries_set c (hne _ (Or.inr rfl)) u k v w'
  unfold essey_v4.State_book.mark_faulted
  simp only [hr, Bool.not_false, if_true, Proofs.BookSpend.new_world, dynamic_field_borrow_snd, dynamic_field_has_snd]
  split <;> simp only [_root_.Dynamic_field.add_eq_set, hFT, hLK, Proofs.BookSpend.new_world]

/-- `apply` as a run of the IMT (`state_book.move:97-100`): the hint removed and the nullifier field added, one
`insert` of the nullifier at the hint, the record added. -/
theorem apply_run (book : Mutation essey_v4.State_book.StateBook) (root n leaf : BoundedNat (2^256))
    (d : List (BoundedNat (2^256))) (h1 : BoundedNat (2^256)) (o : _root_.seal_.Bf_hmac_encryption.EncryptedObject)
    (ext : BoundedNat (2^256)) (w : World) (h : essey_v4.State_book.apply_.aborts book root n leaf d h1 o ext w = .NoAbort)
    {s : World × List (BoundedNat (2^256))} (hs : List (BoundedNat (2^256))) (prev : Run book.val.id s (w, hs)) :
    ∃ (m : Mutation _root_.Object.UID) (r : BoundedNat (2^256)) (hs' : List (BoundedNat (2^256))),
      m.val = book.val.id ∧
      Run book.val.id s ((essey_v4.State_book.apply_ book root n leaf d h1 o ext w).2.2, r :: hs') ∧
      _root_.essey_v4.Spent_imt.insert.aborts m n (Proofs.BookSpend.hintOf book.val w)
        (Proofs.BookSpend.hintless book.val n w) = .NoAbort := by
  obtain ⟨_, m, hmv, hins, hw⟩ := Proofs.BookSpend.apply_effect book root n leaf d h1 o ext w h
  have hpre : SameImt w (Proofs.BookSpend.hintless book.val n w) := by
    unfold Proofs.BookSpend.hintless
    exact sameImt_trans (sameImt_remove (by simp [ImtCode]) _ _ w) (sameImt_set (by simp [ImtCode]) _ _ _ _)
  have r1 := Run.same w _ hs prev hpre
  have r2 := Run.insert m hmv n _ _ hs r1 hins
  refine ⟨m, (essey_v4.Spent_imt.insert m n (Proofs.BookSpend.hintOf book.val w)
    (Proofs.BookSpend.hintless book.val n w)).1, histFrom m (Proofs.BookSpend.hintless book.val n w) hs, hmv, ?_, hins⟩
  rw [hw]
  exact Run.same _ _ _ r2 (sameImt_set (by simp [ImtCode]) _ _ _ _)

/-- L-IMT-4: `apply` needs the hint `imt_hint` left. With every earlier check passing (version, live book, known
root, unspent nullifier, new leaf) and no hint, it aborts with `E_NO_IMT_HINT` (`state_book.move:123`). -/
theorem apply_no_hint (book : Mutation essey_v4.State_book.StateBook) (root n leaf : BoundedNat (2^256))
    (d : List (BoundedNat (2^256))) (h1 : BoundedNat (2^256)) (o : _root_.seal_.Bf_hmac_encryption.EncryptedObject)
    (ext : BoundedNat (2^256)) (w : World)
    (hver : essey_v4.State_book.check_version.aborts book.val = .NoAbort) (hr : book.val.retired = false)
    (hk : (essey_v4.State_book.is_known_root book.val root w).1 = true)
    (hs : (essey_v4.State_book.is_spent book.val n w).1 = false)
    (hl : (_root_.Dynamic_field.has essey_v4.State_book.LeafKey book.val.id { leaf := leaf } w).1 = false)
    (hh : (_root_.Dynamic_field.has essey_v4.State_book.ImtHintKey book.val.id { dummy_field := false } w).1 = false) :
    essey_v4.State_book.apply_.aborts book root n leaf d h1 o ext w =
      .Aborted { code := essey_v4.State_book.large_uint_u64_47017 } := by
  have hka : essey_v4.State_book.is_known_root.aborts book.val root w = .NoAbort := by
    simp [essey_v4.State_book.is_known_root.aborts, _root_.essey_v4.State_tree.is_known_root.aborts,
      _root_.MoveVector.contains.aborts, _root_.essey_v4.State_tree.is_known_root.aborts.cont_0]
  have hsa : essey_v4.State_book.is_spent.aborts book.val n w = .NoAbort := rfl
  unfold essey_v4.State_book.apply_.aborts
  simp [Proofs.BookSpend.is_known_root_world, Proofs.BookSpend.is_spent_world, hver, hr, hk, hs, hl, hh, hka, hsa]

/-- L-IMT-4: a returning `apply` found the hint and leaves none behind; its IMT holds one more leaf, the nullifier, at
the index the size had. -/
theorem apply_inserts_once (book : Mutation essey_v4.State_book.StateBook) (root n leaf : BoundedNat (2^256))
    (d : List (BoundedNat (2^256))) (h1 : BoundedNat (2^256)) (o : _root_.seal_.Bf_hmac_encryption.EncryptedObject)
    (ext : BoundedNat (2^256)) (w : World) (h : essey_v4.State_book.apply_.aborts book root n leaf d h1 o ext w = .NoAbort) :
    (_root_.Dynamic_field.has essey_v4.State_book.ImtHintKey book.val.id { dummy_field := false } w).1 = true ∧
      (_root_.Dynamic_field.has essey_v4.State_book.ImtHintKey
        (essey_v4.State_book.apply_ book root n leaf d h1 o ext w).2.1.val.id { dummy_field := false }
        (essey_v4.State_book.apply_ book root n leaf d h1 o ext w).2.2).1 = false ∧
      (essey_v4.State_book.imt_size (essey_v4.State_book.apply_ book root n leaf d h1 o ext w).2.1.val
        (essey_v4.State_book.apply_ book root n leaf d h1 o ext w).2.2).1 =
          BoundedNat.add (essey_v4.State_book.imt_size book.val w).1 1 ∧
      (essey_v4.State_book.imt_leaf (essey_v4.State_book.apply_ book root n leaf d h1 o ext w).2.1.val
        (essey_v4.State_book.imt_size book.val w).1 (essey_v4.State_book.apply_ book root n leaf d h1 o ext w).2.2).1 = n := by
  obtain ⟨hr, hk, hs, hl⟩ := Proofs.BookSpend.apply_noabort book root n leaf d h1 o ext w h
  obtain ⟨hid, m, _, hins, hw⟩ := Proofs.BookSpend.apply_effect book root n leaf d h1 o ext w h
  obtain ⟨hsz, hlf⟩ := Proofs.BookSpend.apply_imt book root n leaf d h1 o ext w h
  refine ⟨?_, ?_, hsz, hlf⟩
  · cases hc : (_root_.Dynamic_field.has essey_v4.State_book.ImtHintKey book.val.id { dummy_field := false } w).1
    · have hver : essey_v4.State_book.check_version.aborts book.val = .NoAbort := by
        revert h
        unfold essey_v4.State_book.apply_.aborts
        cases essey_v4.State_book.check_version.aborts book.val <;> simp
      have := apply_no_hint book root n leaf d h1 o ext w hver hr hk hs hl hc
      rw [this] at h
      cases h
    · rfl
  · have hcode : ¬ ImtCode _root_.TyCode.essey_v4__state_book__ImtHintKey := by simp [ImtCode]
    rw [hid, hw]
    rw [has_of_codes _ _ (Proofs.BookSpend.entriesOf_add _ (by decide) _ _ _ _),
      has_of_codes _ _ ((Proofs.ImtFrame.insert_frame _ _ _ _ hins).2 _ hcode)]
    unfold Proofs.BookSpend.hintless
    rw [has_of_codes _ _ (Proofs.BookSpend.entriesOf_add _ (by decide) _ _ _ _)]
    exact dynamic_field_has_remove_same _ _ _

end Proofs.Imt
