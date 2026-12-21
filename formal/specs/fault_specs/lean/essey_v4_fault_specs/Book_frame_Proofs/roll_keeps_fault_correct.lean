-- sui-lean:proof-source v1
import essey_v4_fault_specs.Book_frame
import Proofs.FaultFrame

-- sui-lean:obligation-fingerprint v1 name=roll_keeps_fault_correct sha256=39123f7d68dc8f559c528714c17676a12003d93927b2ddba35f4b3b2e6772b85
namespace essey_v4_fault_specs.Book_frame_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem roll_keeps_fault_correct (book : (Mutation _root_.essey_v4.State_book.StateBook)) (world : World) : essey_v4_fault_specs.Book_frame.roll_keeps_fault_correct book world :=
  by
  unfold essey_v4_fault_specs.Book_frame.roll_keeps_fault_correct
  intro hna
  have h : essey_v4.State_book.roll.aborts book world = .NoAbort := by
    revert hna
    unfold essey_v4_fault_specs.Book_frame.roll_keeps_fault.aborts
    simp only [Proofs.FaultFrame.fault_root_world]
    cases essey_v4.State_book.fault_root.aborts book.val world <;>
      cases essey_v4.State_book.roll.aborts book world <;> simp
  obtain ⟨hid, hs⟩ := Proofs.FaultFrame.roll_fault book world h
  unfold essey_v4_fault_specs.Book_frame.roll_keeps_fault.ensures
  simp only [Proofs.FaultFrame.fault_root_world, Proofs.FaultFrame.fault_root_eq hid hs]
  simp [BoundedNat.eq]

end essey_v4_fault_specs.Book_frame_Proofs
export essey_v4_fault_specs.Book_frame_Proofs (roll_keeps_fault_correct)

