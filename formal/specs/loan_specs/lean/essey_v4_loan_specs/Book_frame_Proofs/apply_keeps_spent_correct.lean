-- sui-lean:proof-source v1
import essey_v4_loan_specs.Book_frame
import Proofs.BookSpend

-- sui-lean:obligation-fingerprint v1 name=apply_keeps_spent_correct sha256=c9b383e85cf73979449e42d0eb2317fdc788941151ece3efce2b4c0e7d4a4fc0
namespace essey_v4_loan_specs.Book_frame_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem apply_keeps_spent_correct (book : (Mutation _root_.essey_v4.State_book.StateBook)) (root : BoundedNat (2^256)) (nullifier : BoundedNat (2^256)) (leaf : BoundedNat (2^256)) (delivery : (List (BoundedNat (2^256)))) (h1 : BoundedNat (2^256)) (outer : _root_.seal_.Bf_hmac_encryption.EncryptedObject) (ext : BoundedNat (2^256)) (n : BoundedNat (2^256)) (world : World) : essey_v4_loan_specs.Book_frame.apply_keeps_spent_correct book root nullifier leaf delivery h1 outer ext n world :=
  by
  unfold essey_v4_loan_specs.Book_frame.apply_keeps_spent_correct
  intro hna
  have h : essey_v4.State_book.apply_.aborts book root nullifier leaf delivery h1 outer ext world = .NoAbort := by
    revert hna
    unfold essey_v4_loan_specs.Book_frame.apply_keeps_spent.aborts
    simp only [Proofs.BookSpend.is_spent_world]
    cases essey_v4.State_book.apply_.aborts book root nullifier leaf delivery h1 outer ext world <;> simp [essey_v4.State_book.is_spent.aborts]
  have hk := (Proofs.BookSpend.step_kept (Proofs.BookSpend.Step.apply book root nullifier leaf delivery h1 outer ext world h)).1 n
  unfold Proofs.BookSpend.Spent at hk
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_loan_specs.Book_frame.apply_keeps_spent.ensures
  simp only [Proofs.BookSpend.is_spent_world]
  cases hs : (essey_v4.State_book.is_spent book.val n world).1
  · simp
  · simpa [hs] using hk hs

end essey_v4_loan_specs.Book_frame_Proofs
export essey_v4_loan_specs.Book_frame_Proofs (apply_keeps_spent_correct)

