-- sui-lean:proof-source v1
import essey_v4_loan_specs.Book_frame
import Proofs.BookSpend

-- sui-lean:obligation-fingerprint v1 name=imt_hint_keeps_spent_correct sha256=a7717bece277a2cf4079323760dca051f08b6ae0411707370855c45e95c8b797
namespace essey_v4_loan_specs.Book_frame_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem imt_hint_keeps_spent_correct (book : (Mutation _root_.essey_v4.State_book.StateBook)) (low : BoundedNat (2^64)) (n : BoundedNat (2^256)) (world : World) : essey_v4_loan_specs.Book_frame.imt_hint_keeps_spent_correct book low n world :=
  by
  unfold essey_v4_loan_specs.Book_frame.imt_hint_keeps_spent_correct
  intro hna
  have h : essey_v4.State_book.imt_hint.aborts book low world = .NoAbort := by
    revert hna
    unfold essey_v4_loan_specs.Book_frame.imt_hint_keeps_spent.aborts
    simp only [Proofs.BookSpend.is_spent_world]
    cases essey_v4.State_book.imt_hint.aborts book low world <;> simp [essey_v4.State_book.is_spent.aborts]
  have hk := (Proofs.BookSpend.step_kept (Proofs.BookSpend.Step.imt_hint book low world h)).1 n
  unfold Proofs.BookSpend.Spent at hk
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_loan_specs.Book_frame.imt_hint_keeps_spent.ensures
  simp only [Proofs.BookSpend.is_spent_world]
  cases hs : (essey_v4.State_book.is_spent book.val n world).1
  · simp
  · simpa [hs] using hk hs

end essey_v4_loan_specs.Book_frame_Proofs
export essey_v4_loan_specs.Book_frame_Proofs (imt_hint_keeps_spent_correct)

