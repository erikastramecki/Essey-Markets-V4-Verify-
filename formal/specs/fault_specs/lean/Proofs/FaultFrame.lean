import Proofs.BookSpend

/-! The fault-tree field across the book's other steps. `BookSpend.lean` and `ImtFrame.lean` here are byte copies of
`loan_specs/lean/Proofs/` (`formal/run.sh` compares them). Each `state_book.move` function that takes
`&mut StateBook` other than `mark_faulted` keeps the book's id and every field keyed by `FaultTreeKey`. -/
namespace Proofs.FaultFrame

open essey_v4.State_book Proofs.BookSpend

abbrev faultCode : _root_.TyCode := _root_.TyCode.essey_v4__state_book__FaultTreeKey

/-- `w'` holds the same fault-tree fields as `w`, on every object. -/
def SameFault (w w' : World) : Prop := entriesOf faultCode w' = entriesOf faultCode w

theorem sameFault_has (uid : _root_.Object.UID) (k : FaultTreeKey) {w w' : World} (h : SameFault w w') :
    (_root_.Dynamic_field.has FaultTreeKey uid k w').1 = (_root_.Dynamic_field.has FaultTreeKey uid k w).1 :=
  has_of_entries uid k h

theorem sameFault_borrow (uid : _root_.Object.UID) (k : FaultTreeKey) {w w' : World} (h : SameFault w w') :
    (_root_.Dynamic_field.borrow FaultTreeKey _root_.essey_v4.State_tree.Tree uid k w').1 =
      (_root_.Dynamic_field.borrow FaultTreeKey _root_.essey_v4.State_tree.Tree uid k w).1 :=
  borrow_of_entries uid k h

/-- `roll` (`state_book.move:99-106`) writes one `DoneRootKey` field. -/
theorem roll_fault (book : Mutation StateBook) (w : World) (h : roll.aborts book w = .NoAbort) :
    (roll book w).1.val.id = book.val.id ∧ SameFault w (roll book w).2 := by
  obtain ⟨hf, hid, _⟩ := roll_noabort book w h
  refine ⟨hid, ?_⟩
  unfold roll SameFault
  simp only [hf, if_true]
  exact entriesOf_set _ (by intro h; cases h) _ _ _ _

/-- `imt_hint` (`state_book.move:131-135`) writes the hint field. -/
theorem imt_hint_fault (book : Mutation StateBook) (low : BoundedNat (2^64)) (w : World) :
    (imt_hint book low w).1.val.id = book.val.id ∧ SameFault w (imt_hint book low w).2 := by
  rw [(imt_hint_eq book low w).1, (imt_hint_eq book low w).2]
  exact ⟨rfl, entriesOf_set _ (by intro h; cases h) _ _ _ _⟩

/-- `apply` (`state_book.move:108-129`) removes the hint, adds the nullifier, inserts into the spent IMT (only its
three key types, `Proofs.ImtFrame.insert_frame`) and adds the leaf's record. -/
theorem apply_fault (book : Mutation StateBook) (root n leaf : BoundedNat (2^256)) (d : List (BoundedNat (2^256)))
    (h1 : BoundedNat (2^256)) (o : _root_.seal_.Bf_hmac_encryption.EncryptedObject) (ext : BoundedNat (2^256))
    (w : World) (h : apply_.aborts book root n leaf d h1 o ext w = .NoAbort) :
    (apply_ book root n leaf d h1 o ext w).2.1.val.id = book.val.id ∧
      SameFault w (apply_ book root n leaf d h1 o ext w).2.2 := by
  obtain ⟨hid, m, _, hins, hw⟩ := apply_effect book root n leaf d h1 o ext w h
  refine ⟨hid, ?_⟩
  unfold SameFault
  rw [hw, entriesOf_add _ (by intro h; cases h)]
  have hi := (Proofs.ImtFrame.insert_frame m n (hintOf book.val w) (hintless book.val n w) hins).2 faultCode
    (by simp [Proofs.ImtFrame.ImtCode])
  refine hi.trans ?_
  show entriesOf faultCode (hintless book.val n w) = entriesOf faultCode w
  unfold hintless
  rw [entriesOf_add _ (by intro h; cases h)]
  exact entriesOf_remove _ (by intro h; cases h) _ _ _

theorem fault_root_world (b : StateBook) (w : World) : (fault_root b w).2 = w := by
  unfold fault_root
  simp only [dynamic_field_has_snd]
  split <;> simp [dynamic_field_borrow_snd]

/-- `fault_root` (`state_book.move:170-174`) reads only the book's id and its fault-tree field. -/
theorem fault_root_eq {b b' : StateBook} {w w' : World} (hid : b'.id = b.id) (h : SameFault w w') :
    (fault_root b' w').1 = (fault_root b w).1 := by
  unfold fault_root
  simp only [dynamic_field_has_snd, hid, sameFault_has _ _ h]
  split
  · rfl
  · simp only [dynamic_field_borrow_snd, sameFault_borrow _ _ h]

end Proofs.FaultFrame
