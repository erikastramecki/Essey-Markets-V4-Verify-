-- sui-lean:proof-source v1
import essey_v4_fault_specs.Book_frame
import Proofs.FaultFrame

-- sui-lean:obligation-fingerprint v1 name=set_retired_keeps_fault_correct sha256=6995b84154e21048869c1bd2c7da36203d53cf61898ea3127da3374a11e15a71
namespace essey_v4_fault_specs.Book_frame_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem set_retired_keeps_fault_correct (cap : _root_.essey_v4.State_book.BookAdminCap) (book : (Mutation _root_.essey_v4.State_book.StateBook)) (retired : Bool) (world : World) : essey_v4_fault_specs.Book_frame.set_retired_keeps_fault_correct cap book retired world :=
  by
  unfold essey_v4_fault_specs.Book_frame.set_retired_keeps_fault_correct
  intro hna
  unfold essey_v4_fault_specs.Book_frame.set_retired_keeps_fault.ensures
  simp only [Proofs.FaultFrame.fault_root_world,
    Proofs.FaultFrame.fault_root_eq (w := world) (Proofs.BookSpend.set_retired_id cap book retired) rfl]
  simp [BoundedNat.eq]

end essey_v4_fault_specs.Book_frame_Proofs
export essey_v4_fault_specs.Book_frame_Proofs (set_retired_keeps_fault_correct)

