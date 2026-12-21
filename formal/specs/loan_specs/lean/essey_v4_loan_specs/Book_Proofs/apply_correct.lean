-- sui-lean:proof-source v1
import essey_v4_loan_specs.Book
import Proofs.BookSpend

-- sui-lean:obligation-fingerprint v1 name=apply_correct sha256=3d048366750e945ced78d69f046f6c9083bef5141549a508e191c83e5678eea5
namespace essey_v4_loan_specs.Book_Proofs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem apply_correct (book : (Mutation _root_.essey_v4.State_book.StateBook)) (root : BoundedNat (2^256)) (nullifier : BoundedNat (2^256)) (leaf : BoundedNat (2^256)) (delivery : (List (BoundedNat (2^256)))) (h1 : BoundedNat (2^256)) (outer : _root_.seal_.Bf_hmac_encryption.EncryptedObject) (ext : BoundedNat (2^256)) (world : World) : essey_v4_loan_specs.Book.apply_correct book root nullifier leaf delivery h1 outer ext world := by
  unfold essey_v4_loan_specs.Book.apply_correct
  intro hna
  have hno : essey_v4.State_book.apply_.aborts book root nullifier leaf delivery h1 outer ext world = .NoAbort := by
    revert hna
    cases essey_v4.State_book.apply_.aborts book root nullifier leaf delivery h1 outer ext world <;> simp
  obtain ⟨hr, hk, hs, hl⟩ := Proofs.BookSpend.apply_noabort book root nullifier leaf delivery h1 outer ext world hno
  obtain ⟨_, _, hsp, hlf, hrec⟩ := Proofs.BookSpend.apply_once book root nullifier leaf delivery h1 outer ext world
    hno
  obtain ⟨rd, rh, ro, re, rwd, rf, rfw⟩ := Proofs.BookSpend.record_of_borrow _ leaf _ _ hrec
  obtain ⟨hisz, hileaf⟩ := Proofs.BookSpend.apply_imt book root nullifier leaf delivery h1 outer ext world hno
  have hs' : (essey_v4.State_book.is_spent book.val nullifier world).1 = false := hs
  have hl' : (essey_v4.State_book.has_leaf book.val leaf world).1 = false := hl
  unfold Proofs.BookSpend.Spent at hsp
  unfold Proofs.BookSpend.Leafed at hlf
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_loan_specs.Book.apply_spec.ensures
  simp only [Proofs.BookSpend.is_known_root_world, Proofs.BookSpend.is_spent_world,
    Proofs.BookSpend.has_leaf_world, Proofs.BookSpend.imt_size_world, rwd, rfw]
  simp [essey_v4.State_book.retired, hr, hk, hs', hl', hsp, hlf, rd, rh, ro, re, rf, Proofs.BookSpend.recordOf,
    BoundedNat.eq, hisz, hileaf]

end essey_v4_loan_specs.Book_Proofs
export essey_v4_loan_specs.Book_Proofs (apply_correct)
