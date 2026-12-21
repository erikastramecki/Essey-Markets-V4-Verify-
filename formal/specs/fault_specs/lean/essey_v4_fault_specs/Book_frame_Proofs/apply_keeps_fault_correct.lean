-- sui-lean:proof-source v1
import essey_v4_fault_specs.Book_frame
import Proofs.FaultFrame

-- sui-lean:obligation-fingerprint v1 name=apply_keeps_fault_correct sha256=02aab5b1a2ad81510ddfff6d99ab4670ff7b2f63ae29e94609397eb2d1a5454d
namespace essey_v4_fault_specs.Book_frame_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem apply_keeps_fault_correct (book : (Mutation _root_.essey_v4.State_book.StateBook)) (root : BoundedNat (2^256)) (nullifier : BoundedNat (2^256)) (leaf : BoundedNat (2^256)) (delivery : (List (BoundedNat (2^256)))) (h1 : BoundedNat (2^256)) (outer : _root_.seal_.Bf_hmac_encryption.EncryptedObject) (ext : BoundedNat (2^256)) (world : World) : essey_v4_fault_specs.Book_frame.apply_keeps_fault_correct book root nullifier leaf delivery h1 outer ext world :=
  by
  unfold essey_v4_fault_specs.Book_frame.apply_keeps_fault_correct
  intro hna
  have h : essey_v4.State_book.apply_.aborts book root nullifier leaf delivery h1 outer ext world = .NoAbort := by
    revert hna
    unfold essey_v4_fault_specs.Book_frame.apply_keeps_fault.aborts
    simp only [Proofs.FaultFrame.fault_root_world]
    cases essey_v4.State_book.fault_root.aborts book.val world <;>
      cases essey_v4.State_book.apply_.aborts book root nullifier leaf delivery h1 outer ext world <;> simp
  obtain ⟨hid, hs⟩ := Proofs.FaultFrame.apply_fault book root nullifier leaf delivery h1 outer ext world h
  unfold essey_v4_fault_specs.Book_frame.apply_keeps_fault.ensures
  simp only [Proofs.FaultFrame.fault_root_world, Proofs.FaultFrame.fault_root_eq hid hs]
  simp [BoundedNat.eq]

end essey_v4_fault_specs.Book_frame_Proofs
export essey_v4_fault_specs.Book_frame_Proofs (apply_keeps_fault_correct)

