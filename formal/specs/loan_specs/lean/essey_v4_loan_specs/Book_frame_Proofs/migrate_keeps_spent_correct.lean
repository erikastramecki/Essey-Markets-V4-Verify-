-- sui-lean:proof-source v1
import essey_v4_loan_specs.Book_frame
import Proofs.BookSpend

-- sui-lean:obligation-fingerprint v1 name=migrate_keeps_spent_correct sha256=2e3ec41ca3752a21797b3905568fea363be0a489df3ee4bb28b8dc8561612160
namespace essey_v4_loan_specs.Book_frame_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem migrate_keeps_spent_correct (cap : _root_.essey_v4.State_book.BookAdminCap) (book : (Mutation _root_.essey_v4.State_book.StateBook)) (n : BoundedNat (2^256)) (world : World) : essey_v4_loan_specs.Book_frame.migrate_keeps_spent_correct cap book n world :=
  by
  unfold essey_v4_loan_specs.Book_frame.migrate_keeps_spent_correct
  intro hna
  have h : essey_v4.State_book.migrate.aborts cap book = .NoAbort := by
    revert hna
    unfold essey_v4_loan_specs.Book_frame.migrate_keeps_spent.aborts
    simp only [Proofs.BookSpend.is_spent_world]
    cases essey_v4.State_book.migrate.aborts cap book <;> simp [essey_v4.State_book.is_spent.aborts]
  have hk := (Proofs.BookSpend.step_kept (Proofs.BookSpend.Step.migrate cap book world h)).1 n
  unfold Proofs.BookSpend.Spent at hk
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_loan_specs.Book_frame.migrate_keeps_spent.ensures
  simp only [Proofs.BookSpend.is_spent_world]
  cases hs : (essey_v4.State_book.is_spent book.val n world).1
  · simp
  · simpa [hs] using hk hs

end essey_v4_loan_specs.Book_frame_Proofs
export essey_v4_loan_specs.Book_frame_Proofs (migrate_keeps_spent_correct)

