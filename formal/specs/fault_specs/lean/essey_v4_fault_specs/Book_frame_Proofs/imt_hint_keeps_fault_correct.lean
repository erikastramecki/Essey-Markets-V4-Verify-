-- sui-lean:proof-source v1
import essey_v4_fault_specs.Book_frame
import Proofs.FaultFrame

-- sui-lean:obligation-fingerprint v1 name=imt_hint_keeps_fault_correct sha256=4f08afed545514215c5706d71949e31475a40f12599495ec76a5ce83d5f5685d
namespace essey_v4_fault_specs.Book_frame_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem imt_hint_keeps_fault_correct (book : (Mutation _root_.essey_v4.State_book.StateBook)) (low : BoundedNat (2^64)) (world : World) : essey_v4_fault_specs.Book_frame.imt_hint_keeps_fault_correct book low world :=
  by
  unfold essey_v4_fault_specs.Book_frame.imt_hint_keeps_fault_correct
  intro hna
  obtain ⟨hid, hs⟩ := Proofs.FaultFrame.imt_hint_fault book low world
  unfold essey_v4_fault_specs.Book_frame.imt_hint_keeps_fault.ensures
  simp only [Proofs.FaultFrame.fault_root_world, Proofs.FaultFrame.fault_root_eq hid hs]
  simp [BoundedNat.eq]

end essey_v4_fault_specs.Book_frame_Proofs
export essey_v4_fault_specs.Book_frame_Proofs (imt_hint_keeps_fault_correct)

