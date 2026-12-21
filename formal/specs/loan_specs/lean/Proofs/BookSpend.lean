import essey_v4.State_book
import Proofs.ImtFrame

/-! Spend-once of `state_book.move` (L2.30), over the generated model. A book's nullifiers and records are dynamic
fields, so a book state is the `StateBook` value together with the world that holds its fields. -/
namespace Proofs.BookSpend

open essey_v4.State_book

abbrev DfEntry := Nat × _root_.Bag.Entry _root_.TyCode

/-- The dynamic fields of every object whose key has the type coded `c`, in store order. -/
def entriesOf (c : _root_.TyCode) (w : World) : List DfEntry :=
  w.df_entries.filter (fun e => decide (e.2.kc = c))

abbrev nullCode : _root_.TyCode := _root_.TyCode.essey_v4__state_book__NullKey

abbrev leafCode : _root_.TyCode := _root_.TyCode.essey_v4__state_book__LeafKey

theorem filter_cons_filter_not {α : Type} (g r : α → Bool) (x : α) (xs : List α) (hx : g x = false)
    (h : ∀ y, r y = true → g y = false) : (x :: xs.filter (fun y => !r y)).filter g = xs.filter g := by
  rw [List.filter_cons_of_neg (by simp [hx])]
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    cases hr : r y
    · cases hg : g y <;> simp [hr, hg, ih]
    · simp [hr, h y hr, ih]

theorem filter_filter_not {α : Type} (g r : α → Bool) (xs : List α) (h : ∀ y, r y = true → g y = false) :
    (xs.filter (fun y => !r y)).filter g = xs.filter g := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    cases hr : r y
    · cases hg : g y <;> simp [hr, hg, ih]
    · simp [hr, h y hr, ih]

theorem any_filter_of_imp {α : Type} (g f : α → Bool) (xs : List α) (h : ∀ x, f x = true → g x = true) :
    (xs.filter g).any f = xs.any f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hg : g x
    · have hf : f x = false := by
        cases hfx : f x
        · rfl
        · rw [h x hfx] at hg
          cases hg
      simp [hg, hf, ih]
    · simp [hg, ih]

/-- An entry that matches a key of type `K` is stored under `K`'s code. -/
theorem kc_of_keyMatches {K : Type} [hk : HasCode _root_.TyCode K] [DecidableEq K]
    (e : _root_.Bag.Entry _root_.TyCode) (k : K) (h : _root_.Bag.Entry.keyMatches e k = true) : e.kc = hk.code := by
  unfold _root_.Bag.Entry.keyMatches at h
  by_cases hc : e.kc = hk.code
  · exact hc
  · simp [hc] at h

/-- A write under a key type other than `c` leaves the fields keyed by `c` as they were. -/
theorem entriesOf_set {K V : Type} [hk : HasCode _root_.TyCode K] [hv : HasCode _root_.TyCode V] [DecidableEq K]
    (c : _root_.TyCode) (hne : hk.code ≠ c) (uid : _root_.Object.UID) (k : K) (v : V) (w : World) :
    entriesOf c (_root_.Dynamic_field.set K V uid k v w) = entriesOf c w := by
  unfold entriesOf _root_.Dynamic_field.set
  exact filter_cons_filter_not _ _ _ _ (by simp [hne]) (fun e he => by
    have hc := kc_of_keyMatches e.2 k (Bool.and_eq_true_iff.mp he).2
    simp [hc, hne])

theorem entriesOf_add {K V : Type} [hk : HasCode _root_.TyCode K] [hv : HasCode _root_.TyCode V] [DecidableEq K]
    (c : _root_.TyCode) (hne : hk.code ≠ c) (uid : _root_.Object.UID) (k : K) (v : V) (w : World) :
    entriesOf c (_root_.Dynamic_field.add K V uid k v w) = entriesOf c w :=
  entriesOf_set c hne uid k v w

/-- A removal under a key type other than `c` leaves the fields keyed by `c` as they were. -/
theorem entriesOf_remove {K V : Type} [hk : HasCode _root_.TyCode K] [hv : HasCode _root_.TyCode V] [DecidableEq K]
    [Inhabited V] (c : _root_.TyCode) (hne : hk.code ≠ c) (uid : _root_.Object.UID) (k : K) (w : World) :
    entriesOf c (_root_.Dynamic_field.remove K V uid k w).2 = entriesOf c w := by
  unfold entriesOf _root_.Dynamic_field.remove
  exact filter_filter_not _ _ _ (fun e he => by
    have hc := kc_of_keyMatches e.2 k (Bool.and_eq_true_iff.mp he).2
    simp [hc, hne])

theorem entriesOf_of_df (c : _root_.TyCode) {w w' : World} (h : w'.df_entries = w.df_entries) :
    entriesOf c w' = entriesOf c w := by
  unfold entriesOf
  rw [h]

@[simp]
theorem entriesOf_emit (c : _root_.TyCode) (T : Type) [BEq T] [Inhabited T] (e : T) (w : World) :
    entriesOf c (_root_.Event.emit T e w) = entriesOf c w := rfl

/-- Whether a field exists under a key of type `K` depends only on the fields keyed by `K`'s code. -/
theorem has_of_entries {K : Type} [hk : HasCode _root_.TyCode K] [DecidableEq K] (uid : _root_.Object.UID) (k : K)
    {w w' : World} (h : entriesOf hk.code w' = entriesOf hk.code w) :
    (_root_.Dynamic_field.has K uid k w').1 = (_root_.Dynamic_field.has K uid k w).1 := by
  have key : ∀ x : World, (_root_.Dynamic_field.has K uid k x).1 =
      (entriesOf hk.code x).any (fun e => e.1 == _root_.Dynamic_field.uidKey uid &&
        _root_.Bag.Entry.keyMatches e.2 k) := by
    intro x
    unfold _root_.Dynamic_field.has entriesOf
    exact (any_filter_of_imp _ _ _ (fun e he => by
      have hc := kc_of_keyMatches e.2 k (Bool.and_eq_true_iff.mp he).2
      simp [hc])).symm
  rw [key, key, h]

/-- The value read under a key of type `K` depends only on the fields keyed by `K`'s code. -/
theorem borrow_of_entries {K V : Type} [hk : HasCode _root_.TyCode K] [hv : HasCode _root_.TyCode V] [DecidableEq K]
    [Inhabited V] (uid : _root_.Object.UID) (k : K) {w w' : World}
    (h : entriesOf hk.code w' = entriesOf hk.code w) :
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

/-- `w'` holds the same nullifier fields and the same leaf records as `w`, on every object. -/
def SameBook (w w' : World) : Prop :=
  entriesOf nullCode w' = entriesOf nullCode w ∧ entriesOf leafCode w' = entriesOf leafCode w

theorem sameBook_refl (w : World) : SameBook w w := ⟨rfl, rfl⟩

theorem sameBook_trans {a b c : World} (h1 : SameBook a b) (h2 : SameBook b c) : SameBook a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem is_known_root_world (b : StateBook) (root : BoundedNat (2^256)) (w : World) :
    (is_known_root b root w).2 = w := by
  unfold is_known_root
  by_cases h : _root_.essey_v4.State_tree.is_known_root b.tree root = true <;> simp [h]

theorem is_spent_world (b : StateBook) (n : BoundedNat (2^256)) (w : World) : (is_spent b n w).2 = w := rfl

theorem has_leaf_world (b : StateBook) (leaf : BoundedNat (2^256)) (w : World) : (has_leaf b leaf w).2 = w := rfl

/-- The getters `record` and `is_faulted` read the leaf's `Record` field and nothing else. -/
theorem record_of_borrow (b : StateBook) (leaf : BoundedNat (2^256)) (w : World) (r : Record)
    (h : (_root_.Dynamic_field.borrow LeafKey Record b.id { leaf := leaf } w).1 = r) :
    (record b leaf w).1 = r.delivery ∧ (record b leaf w).2.1 = r.h1 ∧ (record b leaf w).2.2.1 = r.outer ∧
    (record b leaf w).2.2.2.1 = r.ext ∧ (record b leaf w).2.2.2.2 = w ∧ (is_faulted b leaf w).1 = r.faulted ∧
    (is_faulted b leaf w).2 = w := by
  subst h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `n` is spent in the book `b` whose fields the world `w` holds (`state_book::is_spent`). -/
def Spent (b : StateBook) (w : World) (n : BoundedNat (2^256)) : Prop := (is_spent b n w).1 = true

/-- The book `b` holds a record for `leaf` (`state_book::has_leaf`). -/
def Leafed (b : StateBook) (w : World) (leaf : BoundedNat (2^256)) : Prop := (has_leaf b leaf w).1 = true

theorem spent_of_same {a b : StateBook} {w w' : World} (hid : b.id = a.id)
    (h : entriesOf nullCode w' = entriesOf nullCode w) (n : BoundedNat (2^256)) : Spent b w' n ↔ Spent a w n := by
  have e : (is_spent b n w').1 = (is_spent a n w).1 := by
    show (_root_.Dynamic_field.has NullKey b.id { nullifier := n } w').1 =
      (_root_.Dynamic_field.has NullKey a.id { nullifier := n } w).1
    rw [hid]
    exact has_of_entries a.id _ h
  unfold Spent
  rw [e]

theorem leafed_of_same {a b : StateBook} {w w' : World} (hid : b.id = a.id)
    (h : entriesOf leafCode w' = entriesOf leafCode w) (l : BoundedNat (2^256)) : Leafed b w' l ↔ Leafed a w l := by
  have e : (has_leaf b l w').1 = (has_leaf a l w).1 := by
    show (_root_.Dynamic_field.has LeafKey b.id { leaf := l } w').1 =
      (_root_.Dynamic_field.has LeafKey a.id { leaf := l } w).1
    rw [hid]
    exact has_of_entries a.id _ h
  unfold Leafed
  rw [e]

@[simp]
theorem null_set_leaf (uid : _root_.Object.UID) (k : LeafKey) (v : Record) (w : World) :
    entriesOf nullCode (_root_.Dynamic_field.set LeafKey Record uid k v w) = entriesOf nullCode w :=
  entriesOf_set _ (by intro h; cases h) uid k v w

@[simp]
theorem leaf_set_null (uid : _root_.Object.UID) (k : NullKey) (v : Bool) (w : World) :
    entriesOf leafCode (_root_.Dynamic_field.set NullKey Bool uid k v w) = entriesOf leafCode w :=
  entriesOf_set _ (by intro h; cases h) uid k v w

@[simp]
theorem null_set_done (uid : _root_.Object.UID) (k : DoneRootKey) (v : BoundedNat (2^64)) (w : World) :
    entriesOf nullCode (_root_.Dynamic_field.set DoneRootKey (BoundedNat (2^64)) uid k v w) = entriesOf nullCode w :=
  entriesOf_set _ (by intro h; cases h) uid k v w

@[simp]
theorem leaf_set_done (uid : _root_.Object.UID) (k : DoneRootKey) (v : BoundedNat (2^64)) (w : World) :
    entriesOf leafCode (_root_.Dynamic_field.set DoneRootKey (BoundedNat (2^64)) uid k v w) = entriesOf leafCode w :=
  entriesOf_set _ (by intro h; cases h) uid k v w

@[simp]
theorem null_set_fault (uid : _root_.Object.UID) (k : FaultTreeKey) (v : _root_.essey_v4.State_tree.Tree)
    (w : World) :
    entriesOf nullCode (_root_.Dynamic_field.set FaultTreeKey _root_.essey_v4.State_tree.Tree uid k v w) =
      entriesOf nullCode w :=
  entriesOf_set _ (by intro h; cases h) uid k v w

@[simp]
theorem leaf_set_fault (uid : _root_.Object.UID) (k : FaultTreeKey) (v : _root_.essey_v4.State_tree.Tree)
    (w : World) :
    entriesOf leafCode (_root_.Dynamic_field.set FaultTreeKey _root_.essey_v4.State_tree.Tree uid k v w) =
      entriesOf leafCode w :=
  entriesOf_set _ (by intro h; cases h) uid k v w

/-- `imt_hint` (`state_book.move:105-108`) writes the hint field and nothing else; the book value is as it was. -/
theorem imt_hint_eq (book : Mutation StateBook) (low : BoundedNat (2^64)) (w : World) :
    (imt_hint book low w).1.val = book.val ∧
      (imt_hint book low w).2 =
        _root_.Dynamic_field.set ImtHintKey (BoundedNat (2^64)) book.val.id { dummy_field := false } low w := by
  unfold imt_hint
  simp only [dynamic_field_has_snd]
  split <;> simp [dynamic_field_borrow_snd, _root_.Dynamic_field.add]

theorem imt_hint_same (book : Mutation StateBook) (low : BoundedNat (2^64)) (w : World) :
    SameBook w (imt_hint book low w).2 := by
  rw [(imt_hint_eq book low w).2]
  exact ⟨entriesOf_set _ (by intro h; cases h) _ _ _ _, entriesOf_set _ (by intro h; cases h) _ _ _ _⟩

theorem migrate_id (cap : BookAdminCap) (book : Mutation StateBook) (h : migrate.aborts cap book = .NoAbort) :
    (migrate cap book).val.id = book.val.id := by
  unfold migrate.aborts at h
  unfold migrate
  cases hv : BoundedNat.lt book.val.version (1 : BoundedNat (2^16))
  · simp [hv] at h
  · simp [hv]

theorem set_retired_id (cap : BookAdminCap) (book : Mutation StateBook) (retired : Bool) :
    (set_retired cap book retired).val.id = book.val.id := by
  unfold set_retired
  simp

/-- A `roll` that returns found the tree full (`state_book.move:70`); it writes one `DoneRootKey` field. -/
theorem roll_noabort (book : Mutation StateBook) (w : World) (h : roll.aborts book w = .NoAbort) :
    _root_.essey_v4.State_tree.is_full book.val.tree = true ∧ (roll book w).1.val.id = book.val.id ∧
    SameBook w (roll book w).2 := by
  have hf : _root_.essey_v4.State_tree.is_full book.val.tree = true := by
    cases hf : _root_.essey_v4.State_tree.is_full book.val.tree
    · exfalso
      revert h
      unfold roll.aborts
      simp only [hf]
      repeat' split
      all_goals simp_all
    · rfl
  refine ⟨hf, ?_, ?_, ?_⟩
  · unfold roll
    simp [hf]
  · unfold roll
    simp [hf]
    exact null_set_done _ _ _ _
  · unfold roll
    simp [hf]
    exact leaf_set_done _ _ _ _

/-- L2.30, abort side of `apply` (`state_book.move:87-90`): a call that returns found the book not retired, the
root known, the nullifier unspent and the leaf new. -/
theorem apply_noabort (book : Mutation StateBook) (root n leaf : BoundedNat (2^256))
    (d : List (BoundedNat (2^256))) (h1 : BoundedNat (2^256)) (o : _root_.seal_.Bf_hmac_encryption.EncryptedObject)
    (ext : BoundedNat (2^256)) (w : World) (h : apply_.aborts book root n leaf d h1 o ext w = .NoAbort) :
    book.val.retired = false ∧ (is_known_root book.val root w).1 = true ∧
    (_root_.Dynamic_field.has NullKey book.val.id { nullifier := n } w).1 = false ∧
    (_root_.Dynamic_field.has LeafKey book.val.id { leaf := leaf } w).1 = false := by
  unfold apply_.aborts at h
  have hv : check_version.aborts book.val = .NoAbort := by
    revert h
    cases check_version.aborts book.val <;> simp
  simp only [hv] at h
  simp only [is_known_root_world, is_spent_world, dynamic_field_has_snd] at h
  have hs' : ∀ x : World, (is_spent book.val n x).1 =
      (_root_.Dynamic_field.has NullKey book.val.id { nullifier := n } x).1 := fun _ => rfl
  simp only [hs'] at h
  cases hr : book.val.retired
  · cases hk : (is_known_root book.val root w).1
    · exfalso
      revert h
      simp only [hr, hk]
      repeat' split
      all_goals simp_all
    · cases hs : (_root_.Dynamic_field.has NullKey book.val.id ({ nullifier := n } : NullKey) w).1
      · cases hl : (_root_.Dynamic_field.has LeafKey book.val.id ({ leaf := leaf } : LeafKey) w).1
        · exact ⟨rfl, rfl, rfl, rfl⟩
        · exfalso
          revert h
          simp only [hr, hk, hs, hl]
          repeat' split
          all_goals simp_all
      · exfalso
        revert h
        simp only [hr, hk, hs]
        repeat' split
        all_goals simp_all
  · simp [hr] at h

/-- The record `apply` stores under the leaf (`state_book.move:92`). -/
def recordOf (d : List (BoundedNat (2^256))) (h1 : BoundedNat (2^256))
    (o : _root_.seal_.Bf_hmac_encryption.EncryptedObject) (ext : BoundedNat (2^256)) : Record :=
  { delivery := d, h1 := h1, outer := o, ext := ext, faulted := false }

/-- The world `apply` hands `spent_imt::insert` (`state_book.move:97-99`): the hint removed, the nullifier field
added. -/
def hintless (book : StateBook) (n : BoundedNat (2^256)) (w : World) : World :=
  _root_.Dynamic_field.add NullKey Bool book.id { nullifier := n } true
    (_root_.Dynamic_field.remove ImtHintKey (BoundedNat (2^64)) book.id { dummy_field := false } w).2

/-- The low-leaf index `apply` takes from the hint `imt_hint` left (`state_book.move:98`). -/
def hintOf (book : StateBook) (w : World) : BoundedNat (2^64) :=
  (_root_.Dynamic_field.remove ImtHintKey (BoundedNat (2^64)) book.id { dummy_field := false } w).1

/-- What a returning `apply` writes: the hint removed, the nullifier field, the nullifier inserted into the spent
IMT at the hint, then the leaf's record; the book keeps its id. -/
theorem apply_effect (book : Mutation StateBook) (root n leaf : BoundedNat (2^256))
    (d : List (BoundedNat (2^256))) (h1 : BoundedNat (2^256)) (o : _root_.seal_.Bf_hmac_encryption.EncryptedObject)
    (ext : BoundedNat (2^256)) (w : World) (h : apply_.aborts book root n leaf d h1 o ext w = .NoAbort) :
    (apply_ book root n leaf d h1 o ext w).2.1.val.id = book.val.id ∧
      ∃ m : Mutation _root_.Object.UID, m.val = book.val.id ∧
        _root_.essey_v4.Spent_imt.insert.aborts m n (hintOf book.val w) (hintless book.val n w) = .NoAbort ∧
        (apply_ book root n leaf d h1 o ext w).2.2 =
          _root_.Dynamic_field.add LeafKey Record book.val.id { leaf := leaf } (recordOf d h1 o ext)
            (_root_.essey_v4.Spent_imt.insert m n (hintOf book.val w) (hintless book.val n w)).2.2 := by
  obtain ⟨hr, hk, hs, hl⟩ := apply_noabort book root n leaf d h1 o ext w h
  have hs' : (is_spent book.val n w).1 = false := hs
  have hnull : ∀ w' : World, entriesOf nullCode w' = entriesOf nullCode w →
      _root_.Dynamic_field.add.aborts NullKey Bool book.val.id { nullifier := n } true w' = false := by
    intro w' hw'
    show (_root_.Dynamic_field.has NullKey book.val.id { nullifier := n } w').1 = false
    rw [has_of_entries book.val.id _ hw', hs]
  have hrm : entriesOf nullCode
      (_root_.Dynamic_field.remove ImtHintKey (BoundedNat (2^64)) book.val.id { dummy_field := false } w).2 =
      entriesOf nullCode w := entriesOf_remove _ (by intro h; cases h) _ _ _
  have hka : is_known_root.aborts book.val root w = .NoAbort := by
    simp [is_known_root.aborts, _root_.essey_v4.State_tree.is_known_root.aborts, _root_.MoveVector.contains.aborts,
      _root_.essey_v4.State_tree.is_known_root.aborts.cont_0]
  have hsa : is_spent.aborts book.val n w = .NoAbort := rfl
  unfold apply_.aborts at h
  have hv : check_version.aborts book.val = .NoAbort := by
    revert h
    cases check_version.aborts book.val <;> simp
  simp only [hv] at h
  simp only [is_known_root_world, is_spent_world, dynamic_field_has_snd, hr, hk, hs', hl, Bool.not_false, if_true,
    hka, hsa] at h
  cases hh : (_root_.Dynamic_field.has ImtHintKey book.val.id { dummy_field := false } w).1
  · simp [hh] at h
  simp only [hh, if_true] at h
  unfold apply_.aborts.cont_0.cont_0.cont_0.cont_0.cont_0 at h
  cases hra : _root_.Dynamic_field.remove.aborts ImtHintKey (BoundedNat (2^64)) book.val.id { dummy_field := false } w
  · simp only [Prover.Mutation.Mutation.val_borrowField, hra, Bool.false_eq_true, if_false,
      Prover.Mutation.Mutation.val_set, hnull _ hrm] at h
    split at h
    · rename_i heq
      have hm := (Proofs.ImtFrame.insert_frame _ _ _ _ heq).1
      have hm' := hm
      simp only [hr] at hm'
      refine ⟨?_, _, rfl, heq, ?_⟩
      · unfold apply_
        simp only [hr, hk, hs', hl, hh, is_known_root_world, is_spent_world, dynamic_field_has_snd, Bool.not_false,
          if_true, Prover.Mutation.Mutation.val_borrowField, Prover.Mutation.Mutation.val_set]
        rw [hm']
        rfl
      · unfold apply_
        simp only [hr, hk, hs', hl, hh, is_known_root_world, is_spent_world, dynamic_field_has_snd, Bool.not_false,
          if_true, Prover.Mutation.Mutation.val_borrowField, Prover.Mutation.Mutation.val_set]
        rw [hm']
        rfl
    · simp at h
  · simp [hra] at h

theorem imt_size_world (b : StateBook) (w : World) : (imt_size b w).2 = w := by
  unfold imt_size
  exact Proofs.ImtFrame.size_snd _ _

theorem imt_root_world (b : StateBook) (w : World) : (imt_root b w).2 = w := by
  unfold imt_root
  exact Proofs.ImtFrame.root_snd _ _

theorem imt_root_fst (b : StateBook) (w : World) : (imt_root b w).1 = (_root_.essey_v4.Spent_imt.root b.id w).1 := rfl

theorem imt_size_fst (b : StateBook) (w : World) : (imt_size b w).1 = (_root_.essey_v4.Spent_imt.size b.id w).1 := rfl

theorem imt_leaf_fst (b : StateBook) (i : BoundedNat (2^64)) (w : World) :
    (imt_leaf b i w).1 = (_root_.essey_v4.Spent_imt.leaf b.id i w).1 := rfl

theorem hintless_codes (book : StateBook) (n : BoundedNat (2^256)) (w : World) (c : _root_.TyCode)
    (hc : c ≠ nullCode) (hh : c ≠ _root_.TyCode.essey_v4__state_book__ImtHintKey) :
    entriesOf c (hintless book n w) = entriesOf c w := by
  unfold hintless
  rw [show _root_.Dynamic_field.add NullKey Bool book.id { nullifier := n } true _ =
    _root_.Dynamic_field.set NullKey Bool book.id { nullifier := n } true _ from rfl,
    entriesOf_set c (fun h => hc h.symm)]
  exact entriesOf_remove c (fun h => hh h.symm) _ _ _

/-- The spent IMT of a returning `apply` (`state_book.move:99`): one leaf more, the nullifier, at the index the size
had. -/
theorem apply_imt (book : Mutation StateBook) (root n leaf : BoundedNat (2^256)) (d : List (BoundedNat (2^256)))
    (h1 : BoundedNat (2^256)) (o : _root_.seal_.Bf_hmac_encryption.EncryptedObject) (ext : BoundedNat (2^256))
    (w : World) (h : apply_.aborts book root n leaf d h1 o ext w = .NoAbort) :
    (imt_size (apply_ book root n leaf d h1 o ext w).2.1.val (apply_ book root n leaf d h1 o ext w).2.2).1 =
        BoundedNat.add (imt_size book.val w).1 1 ∧
      (imt_leaf (apply_ book root n leaf d h1 o ext w).2.1.val (imt_size book.val w).1
        (apply_ book root n leaf d h1 o ext w).2.2).1 = n := by
  obtain ⟨hid, mu, hmv, hins, hw⟩ := apply_effect book root n leaf d h1 o ext w h
  obtain ⟨hsz, hlf⟩ := Proofs.ImtFrame.insert_size_leaf mu n (hintOf book.val w) (hintless book.val n w) hins
  have hpre : (_root_.essey_v4.Spent_imt.size book.val.id (hintless book.val n w)).1 =
      (_root_.essey_v4.Spent_imt.size book.val.id w).1 :=
    Proofs.ImtFrame.size_of_codes _ (hintless_codes _ _ _ _ (by decide) (by decide))
  rw [hmv] at hsz hlf
  rw [hpre] at hsz hlf
  rw [imt_size_fst, imt_size_fst, imt_leaf_fst, hid, hw]
  constructor
  · rw [Proofs.ImtFrame.size_of_codes _ (entriesOf_add _ (by decide) _ _ _ _)]
    exact hsz
  · rw [Proofs.ImtFrame.leaf_of_codes _ _ (entriesOf_add _ (by decide) _ _ _ _)]
    exact hlf

theorem add_one_val (i n : BoundedNat (2^64)) (hlt : i.val < n.val) :
    (BoundedNat.add i (1 : BoundedNat (2^64))).val = i.val + 1 := by
  have h1 : (1 : BoundedNat (2^64)).val = 1 := rfl
  have hn := n.property
  simp only [BoundedNat.add, h1]
  simp only [show (2:Nat)^64 > 0 by decide, dite_true]
  exact Nat.mod_eq_of_lt (by omega)

/-- `state_tree::new` hashes and reads nothing else: the world it returns is the one it was given. -/
theorem new_loop_world : ∀ (k : Nat) (i : BoundedNat (2^64)) (zs : List (BoundedNat (2^256)))
    (n : BoundedNat (2^64)) (w : World), n.val - i.val ≤ k →
    (_root_.essey_v4.State_tree.new.while_0 i zs n w).2 = w := by
  intro k
  induction k with
  | zero =>
    intro i zs n w hk
    have hlt : BoundedNat.lt i n = false := by
      unfold BoundedNat.lt
      cases h : Nat.blt i.val n.val
      · rfl
      · rw [Nat.blt_eq] at h; omega
    rw [_root_.essey_v4.State_tree.new.while_0.eq_1]
    simp [hlt, _root_.essey_v4.State_tree.new.while_0.after]
  | succ k ih =>
    intro i zs n w hk
    rw [_root_.essey_v4.State_tree.new.while_0.eq_1]
    by_cases hlt : BoundedNat.lt i n = true
    · have hiv : i.val < n.val := by
        simpa [BoundedNat.lt] using hlt
      have hadd := add_one_val i n hiv
      simp only [hlt, if_true]
      exact ih _ _ _ _ (by rw [hadd]; omega)
    · simp only [Bool.not_eq_true] at hlt
      simp [hlt, _root_.essey_v4.State_tree.new.while_0.after]

theorem new_world (w : World) : (_root_.essey_v4.State_tree.new w).2 = w := by
  unfold _root_.essey_v4.State_tree.new _root_.essey_v4.State_tree.zero_leaf
  exact new_loop_world _ _ _ _ _ (Nat.le_refl _)

/-- A record written under one leaf leaves every leaf that had a record with one. -/
theorem has_leaf_set (uid : _root_.Object.UID) (l leaf : BoundedNat (2^256)) (r : Record) (w : World)
    (h : (_root_.Dynamic_field.has LeafKey uid { leaf := l } w).1 = true) :
    (_root_.Dynamic_field.has LeafKey uid { leaf := l }
      (_root_.Dynamic_field.set LeafKey Record uid { leaf := leaf } r w)).1 = true := by
  by_cases e : l = leaf
  · subst e
    exact dynamic_field_has_set_same _ _ _ _
  · rw [DynamicFieldEffects.has_set_key_ne _ _ _ _ _ _ (by intro hh; cases hh; exact e rfl)]
    exact h

/-- A nullifier field written leaves every nullifier that was spent spent. -/
theorem has_null_set (uid : _root_.Object.UID) (m n : BoundedNat (2^256)) (v : Bool) (w : World)
    (h : (_root_.Dynamic_field.has NullKey uid { nullifier := m } w).1 = true) :
    (_root_.Dynamic_field.has NullKey uid { nullifier := m }
      (_root_.Dynamic_field.set NullKey Bool uid { nullifier := n } v w)).1 = true := by
  by_cases e : m = n
  · subst e
    exact dynamic_field_has_set_same _ _ _ _
  · rw [DynamicFieldEffects.has_set_key_ne _ _ _ _ _ _ (by intro hh; cases hh; exact e rfl)]
    exact h

theorem has_leaf_set_fault (uid uid' : _root_.Object.UID) (l : BoundedNat (2^256)) (k : FaultTreeKey)
    (v : _root_.essey_v4.State_tree.Tree) (w : World) :
    (_root_.Dynamic_field.has LeafKey uid { leaf := l }
      (_root_.Dynamic_field.set FaultTreeKey _root_.essey_v4.State_tree.Tree uid' k v w)).1 =
    (_root_.Dynamic_field.has LeafKey uid { leaf := l } w).1 :=
  has_of_entries uid _ (leaf_set_fault uid' k v w)

theorem mark_faulted_noabort (book : Mutation StateBook) (leaf : BoundedNat (2^256)) (w : World)
    (h : mark_faulted.aborts book leaf w = .NoAbort) : book.val.retired = false := by
  cases hr : book.val.retired
  · rfl
  · revert h
    unfold mark_faulted.aborts
    cases check_version.aborts book.val <;> simp [hr]

/-- What a returning `mark_faulted` leaves alone: the book's id, every nullifier field, and the presence of every
leaf's record (`state_book.move:110-117` rewrites one record and the fault tree). -/
theorem mark_faulted_effect (book : Mutation StateBook) (leaf : BoundedNat (2^256)) (w : World)
    (h : mark_faulted.aborts book leaf w = .NoAbort) :
    (mark_faulted book leaf w).1.val.id = book.val.id ∧
    entriesOf nullCode (mark_faulted book leaf w).2 = entriesOf nullCode w ∧
    ∀ l, (_root_.Dynamic_field.has LeafKey book.val.id { leaf := l } w).1 = true →
      (_root_.Dynamic_field.has LeafKey book.val.id { leaf := l } (mark_faulted book leaf w).2).1 = true := by
  have hr := mark_faulted_noabort book leaf w h
  refine ⟨?_, ?_, ?_⟩
  · unfold mark_faulted
    simp [hr]
    split <;> simp
  · unfold mark_faulted
    simp [hr, new_world]
    split <;> simp
  · intro l hl
    unfold mark_faulted
    simp [hr, new_world]
    split <;> simp [has_leaf_set_fault] <;> exact has_leaf_set _ _ _ _ _ hl

/-- A book state: the `StateBook` value and the world that holds its dynamic fields. -/
abbrev BookState := StateBook × World

/-- Every nullifier spent in `a` is spent in `b`, and every leaf with a record in `a` has one in `b`. -/
def Kept (a b : BookState) : Prop :=
  (∀ n, Spent a.1 a.2 n → Spent b.1 b.2 n) ∧ (∀ l, Leafed a.1 a.2 l → Leafed b.1 b.2 l)

theorem kept_refl (a : BookState) : Kept a a := ⟨fun _ h => h, fun _ h => h⟩

theorem kept_trans {a b c : BookState} (h1 : Kept a b) (h2 : Kept b c) : Kept a c :=
  ⟨fun n h => h2.1 n (h1.1 n h), fun l h => h2.2 l (h1.2 l h)⟩

theorem kept_of_same {a b : StateBook} {w w' : World} (hid : b.id = a.id) (h : SameBook w w') :
    Kept (a, w) (b, w') :=
  ⟨fun n hs => (spent_of_same hid h.1 n).mpr hs, fun l hl => (leafed_of_same hid h.2 l).mpr hl⟩

/-- Every way a book state changes. The first six are the functions of `state_book.move` that take
`&mut StateBook`, each on a call that returns (`formal/tools/check-book-step-complete.sh` checks this list for drift).
`outside` is any other change of the world: by Move's rules, assumed here and not proven, other code cannot build a
`NullKey` or a `LeafKey` or reach the book's `UID`, so the fields under those two key types stay as they were. -/
inductive Step : BookState → BookState → Prop
  | set_retired (cap : BookAdminCap) (book : Mutation StateBook) (retired : Bool) (world : World) :
      Step (book.val, world) ((set_retired cap book retired).val, world)
  | migrate (cap : BookAdminCap) (book : Mutation StateBook) (world : World) (h : migrate.aborts cap book = .NoAbort) :
      Step (book.val, world) ((migrate cap book).val, world)
  | roll (book : Mutation StateBook) (world : World) (h : roll.aborts book world = .NoAbort) :
      Step (book.val, world) ((roll book world).1.val, (roll book world).2)
  | apply (book : Mutation StateBook) (root n leaf : BoundedNat (2^256)) (d : List (BoundedNat (2^256)))
      (h1 : BoundedNat (2^256)) (o : _root_.seal_.Bf_hmac_encryption.EncryptedObject) (ext : BoundedNat (2^256))
      (world : World) (h : apply_.aborts book root n leaf d h1 o ext world = .NoAbort) :
      Step (book.val, world)
        ((apply_ book root n leaf d h1 o ext world).2.1.val, (apply_ book root n leaf d h1 o ext world).2.2)
  | mark_faulted (book : Mutation StateBook) (leaf : BoundedNat (2^256)) (world : World)
      (h : mark_faulted.aborts book leaf world = .NoAbort) :
      Step (book.val, world) ((mark_faulted book leaf world).1.val, (mark_faulted book leaf world).2)
  | imt_hint (book : Mutation StateBook) (low : BoundedNat (2^64)) (world : World)
      (h : imt_hint.aborts book low world = .NoAbort) :
      Step (book.val, world) ((imt_hint book low world).1.val, (imt_hint book low world).2)
  | outside (b : StateBook) (w w' : World) (h : SameBook w w') : Step (b, w) (b, w')

/-- The spent IMT's insert and the hint's removal leave the nullifier and leaf-record fields as they were. -/
theorem insert_keeps_book (m : Mutation _root_.Object.UID) (x : BoundedNat (2^256)) (low : BoundedNat (2^64))
    (w : World) (h : _root_.essey_v4.Spent_imt.insert.aborts m x low w = .NoAbort) :
    entriesOf nullCode (_root_.essey_v4.Spent_imt.insert m x low w).2.2 = entriesOf nullCode w ∧
      entriesOf leafCode (_root_.essey_v4.Spent_imt.insert m x low w).2.2 = entriesOf leafCode w :=
  ⟨(Proofs.ImtFrame.insert_frame m x low w h).2 nullCode (by simp [Proofs.ImtFrame.ImtCode]),
    (Proofs.ImtFrame.insert_frame m x low w h).2 leafCode (by simp [Proofs.ImtFrame.ImtCode])⟩

theorem hintless_null (book : StateBook) (n : BoundedNat (2^256)) (w : World) (m : BoundedNat (2^256))
    (h : (_root_.Dynamic_field.has NullKey book.id { nullifier := m } w).1 = true) :
    (_root_.Dynamic_field.has NullKey book.id { nullifier := m } (hintless book n w)).1 = true := by
  unfold hintless
  refine has_null_set _ _ _ _ _ ?_
  rw [has_of_entries book.id _ (entriesOf_remove _ (by intro h; cases h) _ _ _)]
  exact h

theorem hintless_leaf (book : StateBook) (n : BoundedNat (2^256)) (w : World) :
    entriesOf leafCode (hintless book n w) = entriesOf leafCode w := by
  unfold hintless
  rw [show _root_.Dynamic_field.add NullKey Bool book.id { nullifier := n } true _ =
    _root_.Dynamic_field.set NullKey Bool book.id { nullifier := n } true _ from rfl, leaf_set_null]
  exact entriesOf_remove _ (by intro h; cases h) _ _ _

/-- What a returning `apply` does to the book's two field families: `n` becomes spent, `leaf` gets its record, and
nothing that was there is lost. -/
theorem apply_kept (book : Mutation StateBook) (root n leaf : BoundedNat (2^256)) (d : List (BoundedNat (2^256)))
    (h1 : BoundedNat (2^256)) (o : _root_.seal_.Bf_hmac_encryption.EncryptedObject) (ext : BoundedNat (2^256))
    (w : World) (h : apply_.aborts book root n leaf d h1 o ext w = .NoAbort) :
    Kept (book.val, w) ((apply_ book root n leaf d h1 o ext w).2.1.val, (apply_ book root n leaf d h1 o ext w).2.2) := by
  obtain ⟨hid, mu, _, hins, hw⟩ := apply_effect book root n leaf d h1 o ext w h
  obtain ⟨hn, hl'⟩ := insert_keeps_book mu n (hintOf book.val w) (hintless book.val n w) hins
  constructor
  · intro m hm
    show (_root_.Dynamic_field.has NullKey _ { nullifier := m } _).1 = true
    rw [hid, hw]
    rw [has_of_entries book.val.id _ (null_set_leaf book.val.id { leaf := leaf } (recordOf d h1 o ext) _),
      has_of_entries book.val.id _ hn]
    exact hintless_null _ _ _ _ hm
  · intro l hl
    show (_root_.Dynamic_field.has LeafKey _ { leaf := l } _).1 = true
    rw [hid, hw]
    refine has_leaf_set _ _ _ _ _ ?_
    rw [has_of_entries book.val.id _ hl', has_of_entries book.val.id _ (hintless_leaf book.val n w)]
    exact hl

/-- L2.30: no step removes a spent nullifier or a leaf's record. -/
theorem step_kept {a b : BookState} (h : Step a b) : Kept a b := by
  cases h with
  | set_retired cap book retired world =>
    exact kept_of_same (set_retired_id cap book retired) (sameBook_refl world)
  | migrate cap book world h => exact kept_of_same (migrate_id cap book h) (sameBook_refl world)
  | roll book world h =>
    obtain ⟨_, hid, hs⟩ := roll_noabort book world h
    exact kept_of_same hid hs
  | apply book root n leaf d h1 o ext world h => exact apply_kept book root n leaf d h1 o ext world h
  | mark_faulted book leaf world h =>
    obtain ⟨hid, hn, hl⟩ := mark_faulted_effect book leaf world h
    refine ⟨fun n hs => (spent_of_same hid hn n).mpr hs, fun l hh => ?_⟩
    show (_root_.Dynamic_field.has LeafKey _ { leaf := l } _).1 = true
    rw [hid]
    exact hl l hh
  | imt_hint book low world _ =>
    exact kept_of_same (congrArg StateBook.id (imt_hint_eq book low world).1) (imt_hint_same book low world)
  | outside b w w' h => exact kept_of_same rfl h

/-- Any finite sequence of steps. -/
inductive Steps : BookState → BookState → Prop
  | refl (a : BookState) : Steps a a
  | tail {a b c : BookState} : Steps a b → Step b c → Steps a c

/-- L2.30 over call sequences: a spent nullifier stays spent and a stored leaf stays stored, whatever calls
follow. -/
theorem spent_stays_spent {a b : BookState} (h : Steps a b) : Kept a b := by
  induction h with
  | refl => exact kept_refl _
  | tail _ hs ih => exact kept_trans ih (step_kept hs)

/-- L2.30 for one `apply` that returns: its nullifier was unspent and its leaf had no record before, and after it
the nullifier is spent and the leaf holds exactly the record passed in, not faulted. -/
theorem apply_once (book : Mutation StateBook) (root n leaf : BoundedNat (2^256)) (d : List (BoundedNat (2^256)))
    (h1 : BoundedNat (2^256)) (o : _root_.seal_.Bf_hmac_encryption.EncryptedObject) (ext : BoundedNat (2^256))
    (w : World) (h : apply_.aborts book root n leaf d h1 o ext w = .NoAbort) :
    ¬ Spent book.val w n ∧ ¬ Leafed book.val w leaf ∧
    Spent (apply_ book root n leaf d h1 o ext w).2.1.val (apply_ book root n leaf d h1 o ext w).2.2 n ∧
    Leafed (apply_ book root n leaf d h1 o ext w).2.1.val (apply_ book root n leaf d h1 o ext w).2.2 leaf ∧
    (_root_.Dynamic_field.borrow LeafKey Record (apply_ book root n leaf d h1 o ext w).2.1.val.id { leaf := leaf }
      (apply_ book root n leaf d h1 o ext w).2.2).1 = recordOf d h1 o ext := by
  obtain ⟨_, _, hs, hl⟩ := apply_noabort book root n leaf d h1 o ext w h
  obtain ⟨hid, mu, _, hins, hw⟩ := apply_effect book root n leaf d h1 o ext w h
  obtain ⟨hn, _⟩ := insert_keeps_book mu n (hintOf book.val w) (hintless book.val n w) hins
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hc
    have hc' : (_root_.Dynamic_field.has NullKey book.val.id { nullifier := n } w).1 = true := hc
    rw [hs] at hc'
    cases hc'
  · intro hc
    have hc' : (_root_.Dynamic_field.has LeafKey book.val.id { leaf := leaf } w).1 = true := hc
    rw [hl] at hc'
    cases hc'
  · show (_root_.Dynamic_field.has NullKey _ { nullifier := n } _).1 = true
    rw [hid, hw]
    rw [has_of_entries book.val.id _ (null_set_leaf book.val.id { leaf := leaf } (recordOf d h1 o ext) _),
      has_of_entries book.val.id _ hn]
    exact dynamic_field_has_set_same _ _ _ _
  · show (_root_.Dynamic_field.has LeafKey _ { leaf := leaf } _).1 = true
    rw [hid, hw]
    exact dynamic_field_has_set_same _ _ _ _
  · rw [hid, hw]
    exact DynamicFieldEffects.borrow_add_same _ _ _ _

/-- Spend once over call sequences: after an `apply` that returns, no later `apply` that returns presents its
nullifier or its leaf, whatever calls run in between. -/
theorem no_second_apply (book : Mutation StateBook) (root n leaf : BoundedNat (2^256))
    (d : List (BoundedNat (2^256))) (h1 : BoundedNat (2^256)) (o : _root_.seal_.Bf_hmac_encryption.EncryptedObject)
    (ext : BoundedNat (2^256)) (w : World) (h : apply_.aborts book root n leaf d h1 o ext w = .NoAbort)
    (book' : Mutation StateBook) (root' n' leaf' : BoundedNat (2^256)) (d' : List (BoundedNat (2^256)))
    (h1' : BoundedNat (2^256)) (o' : _root_.seal_.Bf_hmac_encryption.EncryptedObject) (ext' : BoundedNat (2^256))
    (w' : World)
    (hs : Steps ((apply_ book root n leaf d h1 o ext w).2.1.val, (apply_ book root n leaf d h1 o ext w).2.2)
      (book'.val, w'))
    (h' : apply_.aborts book' root' n' leaf' d' h1' o' ext' w' = .NoAbort) : n' ≠ n ∧ leaf' ≠ leaf := by
  obtain ⟨_, _, hsp, hlf, _⟩ := apply_once book root n leaf d h1 o ext w h
  obtain ⟨hns, hnl, _, _, _⟩ := apply_once book' root' n' leaf' d' h1' o' ext' w' h'
  have k := spent_stays_spent hs
  exact ⟨fun e => hns (e ▸ k.1 n hsp), fun e => hnl (e ▸ k.2 leaf hlf)⟩

end Proofs.BookSpend
