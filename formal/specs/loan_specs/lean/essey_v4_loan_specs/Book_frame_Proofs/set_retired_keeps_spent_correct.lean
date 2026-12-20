-- sui-lean:proof-source v1
import essey_v4_loan_specs.Book_frame
import Proofs.BookSpend

-- sui-lean:obligation-fingerprint v1 name=set_retired_keeps_spent_correct sha256=0fb591896e69bec8989d4eae1c1706024eebc8aef400729b86fdbe3a074b9afb
namespace essey_v4_loan_specs.Book_frame_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem set_retired_keeps_spent_correct (cap : _root_.essey_v4.State_book.BookAdminCap) (book : (Mutation _root_.essey_v4.State_book.StateBook)) (retired : Bool) (n : BoundedNat (2^256)) (world : World) : essey_v4_loan_specs.Book_frame.set_retired_keeps_spent_correct cap book retired n world :=
  by
  unfold essey_v4_loan_specs.Book_frame.set_retired_keeps_spent_correct
  intro _
  have hk := (Proofs.BookSpend.step_kept (Proofs.BookSpend.Step.set_retired cap book retired world)).1 n
  unfold Proofs.BookSpend.Spent at hk
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_loan_specs.Book_frame.set_retired_keeps_spent.ensures
  simp only [Proofs.BookSpend.is_spent_world]
  cases hs : (essey_v4.State_book.is_spent book.val n world).1
  · simp
  · simpa [hs] using hk hs

end essey_v4_loan_specs.Book_frame_Proofs
export essey_v4_loan_specs.Book_frame_Proofs (set_retired_keeps_spent_correct)

