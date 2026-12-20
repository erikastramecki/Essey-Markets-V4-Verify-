-- sui-lean:proof-source v1
import essey_v4_loan_specs.Book_frame
import Proofs.BookSpend

-- sui-lean:obligation-fingerprint v1 name=mark_faulted_keeps_spent_correct sha256=174a725ddd8d42b713d689bb7c77ea7c047cb8a9c602579b2b7f0e012ce1a49c
namespace essey_v4_loan_specs.Book_frame_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem mark_faulted_keeps_spent_correct (book : (Mutation _root_.essey_v4.State_book.StateBook)) (leaf : BoundedNat (2^256)) (n : BoundedNat (2^256)) (world : World) : essey_v4_loan_specs.Book_frame.mark_faulted_keeps_spent_correct book leaf n world :=
  by
  unfold essey_v4_loan_specs.Book_frame.mark_faulted_keeps_spent_correct
  intro hna
  have h : essey_v4.State_book.mark_faulted.aborts book leaf world = .NoAbort := by
    revert hna
    unfold essey_v4_loan_specs.Book_frame.mark_faulted_keeps_spent.aborts
    simp only [Proofs.BookSpend.is_spent_world]
    cases essey_v4.State_book.mark_faulted.aborts book leaf world <;> simp [essey_v4.State_book.is_spent.aborts]
  have hk := (Proofs.BookSpend.step_kept (Proofs.BookSpend.Step.mark_faulted book leaf world h)).1 n
  unfold Proofs.BookSpend.Spent at hk
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_loan_specs.Book_frame.mark_faulted_keeps_spent.ensures
  simp only [Proofs.BookSpend.is_spent_world]
  cases hs : (essey_v4.State_book.is_spent book.val n world).1
  · simp
  · simpa [hs] using hk hs

end essey_v4_loan_specs.Book_frame_Proofs
export essey_v4_loan_specs.Book_frame_Proofs (mark_faulted_keeps_spent_correct)

