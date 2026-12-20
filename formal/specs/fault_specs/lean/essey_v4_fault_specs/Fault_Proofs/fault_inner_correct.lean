-- sui-lean:proof-source v1
import essey_v4_fault_specs.Fault
import Proofs.FaultBook
import Proofs.FaultRing

-- sui-lean:obligation-fingerprint v1 name=fault_inner_correct sha256=1885b41b5f4b8a0fb9777a1677739b964c314a0b97a4b0c8107908010efb7985
namespace essey_v4_fault_specs.Fault_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem fault_inner_correct (book : (Mutation _root_.essey_v4.State_book.StateBook)) (leaf : BoundedNat (2^256)) (h1 : BoundedNat (2^256)) (plain : (_root_.MoveOption.MoveOption (List (BoundedNat (2^8))))) (world : World) : essey_v4_fault_specs.Fault.fault_inner_correct book leaf h1 plain world :=
  by
  unfold essey_v4_fault_specs.Fault.fault_inner_correct
  intro hna
  have hno : essey_v4.Outer.fault_inner.aborts book leaf h1 plain world = .NoAbort := by
    revert hna
    cases essey_v4.Outer.fault_inner.aborts book leaf h1 plain world <;> simp
  obtain ⟨_, hnf, hm, hr, _⟩ := Proofs.FaultBook.fault_inner_returns book leaf h1 plain world hno
  obtain ⟨hv, hf⟩ := Proofs.FaultBook.fault_inner_post book leaf h1 plain world hno
  have hring := Proofs.FaultRing.fault_inner_old_root book leaf h1 plain world hno
  rw [hv] at hf
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_fault_specs.Fault.fault_inner_spec.ensures
  simp only [Proofs.FaultBook.is_faulted_world, Proofs.FaultRing.fault_root_world, hv]
  have e256 : ∀ a b : BoundedNat (2^256), a = b → BoundedNat.eq a b = true := by
    intro a b hab
    rw [hab]
    exact Nat.beq_refl _
  rcases hring with h0 | hk
  · have hz := e256 _ _ h0
    simp [hnf, hm, hr, hf, hz, essey_v4.State_book.retired, BoundedNat.eq]
  · cases hz0 : BoundedNat.eq (essey_v4.State_book.fault_root book.val world).1 (0 : BoundedNat (2^256)) <;>
      simp [hnf, hm, hr, hf, hk, essey_v4.State_book.retired, BoundedNat.eq]

end essey_v4_fault_specs.Fault_Proofs
export essey_v4_fault_specs.Fault_Proofs (fault_inner_correct)

