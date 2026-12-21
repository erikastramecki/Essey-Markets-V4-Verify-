-- sui-lean:proof-source v1
import essey_v4_fault_specs.Book_frame
import Proofs.FaultFrame

-- sui-lean:obligation-fingerprint v1 name=reads_keep_fault_correct sha256=24bf7325f155072fffaec399e4547e24999e0c5d3bd23ee2989719427593772a
namespace essey_v4_fault_specs.Book_frame_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem reads_keep_fault_correct (book : _root_.essey_v4.State_book.StateBook) (root : BoundedNat (2^256)) (index : BoundedNat (2^64)) (leaf : BoundedNat (2^256)) (world : World) : essey_v4_fault_specs.Book_frame.reads_keep_fault_correct book root index leaf world :=
  by
  unfold essey_v4_fault_specs.Book_frame.reads_keep_fault_correct
  intro hna
  have pr : ∀ {α : Type} {p : α × World} {w : World}, p.2 = w → p = (p.1, w) := fun h => by rw [← h]
  unfold essey_v4_fault_specs.Book_frame.reads_keep_fault.ensures essey_v4.State_book.imt_size
    essey_v4.State_book.imt_root essey_v4.State_book.imt_leaf essey_v4.State_book.is_known_imt_root
    essey_v4.State_book.record essey_v4.State_book.has_leaf
  rw [pr (Proofs.FaultFrame.fault_root_world book world)]
  dsimp only
  rw [Proofs.ImtFrame.size_pair]
  dsimp only
  rw [Proofs.ImtFrame.root_pair]
  dsimp only
  rw [Proofs.ImtFrame.leaf_pair]
  dsimp only
  rw [Proofs.ImtFrame.is_known_root_pair]
  dsimp only
  simp [dynamic_field_has_snd, dynamic_field_borrow_snd, BoundedNat.eq]

end essey_v4_fault_specs.Book_frame_Proofs
export essey_v4_fault_specs.Book_frame_Proofs (reads_keep_fault_correct)

