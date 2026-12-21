-- sui-lean:proof-source v1
import essey_v4_fault_specs.Book_frame
import Proofs.FaultFrame

-- sui-lean:obligation-fingerprint v1 name=migrate_keeps_fault_correct sha256=b28c23baa46fcaa19733836e9caf662bde23e51dd6ddc13390c1dd04a02d8ef5
namespace essey_v4_fault_specs.Book_frame_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem migrate_keeps_fault_correct (cap : _root_.essey_v4.State_book.BookAdminCap) (book : (Mutation _root_.essey_v4.State_book.StateBook)) (world : World) : essey_v4_fault_specs.Book_frame.migrate_keeps_fault_correct cap book world :=
  by
  unfold essey_v4_fault_specs.Book_frame.migrate_keeps_fault_correct
  intro hna
  have h : essey_v4.State_book.migrate.aborts cap book = .NoAbort := by
    revert hna
    unfold essey_v4_fault_specs.Book_frame.migrate_keeps_fault.aborts
    simp only [Proofs.FaultFrame.fault_root_world]
    cases essey_v4.State_book.fault_root.aborts book.val world <;>
      cases essey_v4.State_book.migrate.aborts cap book <;> simp
  unfold essey_v4_fault_specs.Book_frame.migrate_keeps_fault.ensures
  simp only [Proofs.FaultFrame.fault_root_world,
    Proofs.FaultFrame.fault_root_eq (w := world) (Proofs.BookSpend.migrate_id cap book h) rfl]
  simp [BoundedNat.eq]

end essey_v4_fault_specs.Book_frame_Proofs
export essey_v4_fault_specs.Book_frame_Proofs (migrate_keeps_fault_correct)

