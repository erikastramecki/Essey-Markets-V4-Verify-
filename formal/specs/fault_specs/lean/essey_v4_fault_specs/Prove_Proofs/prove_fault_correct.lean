-- sui-lean:proof-source v1
import essey_v4_fault_specs.Prove
import Proofs.FaultBook
import Proofs.FaultProve
import Proofs.FaultRing

-- sui-lean:obligation-fingerprint v1 name=prove_fault_correct sha256=e49a81719756c3089d3679559cedf0ca92fe77a96a5783ceeaeaed2e1e1944ea
namespace essey_v4_fault_specs.Prove_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem prove_fault_correct (book : (Mutation _root_.essey_v4.State_book.StateBook)) (leaf : BoundedNat (2^256)) (key_indices : (List (BoundedNat (2^64)))) (derived_keys : (List (List (BoundedNat (2^8))))) (world : World) : essey_v4_fault_specs.Prove.prove_fault_correct book leaf key_indices derived_keys world :=
  by
  unfold essey_v4_fault_specs.Prove.prove_fault_correct
  intro hna
  have hno : essey_v4.Outer.prove_fault.aborts book leaf key_indices derived_keys world = .NoAbort := by
    revert hna
    cases essey_v4.Outer.prove_fault.aborts book leaf key_indices derived_keys world <;> simp
  have hchk := Proofs.FaultProve.prove_fault_checked book leaf key_indices derived_keys world hno
  have hring := Proofs.FaultProve.prove_fault_old_root book leaf key_indices derived_keys world hno
  obtain ⟨_, _, _, _, hfi, hval⟩ :=
    Proofs.FaultProve.prove_fault_returns book leaf key_indices derived_keys world hno
  rw [hval] at hring
  generalize (essey_v4.State_book.record book.val leaf world).2.1 = h1 at hfi hval hring
  generalize Proofs.FaultProve.opened book.val leaf key_indices derived_keys world = op at hfi hval hring
  obtain ⟨_, _, _, hr, _⟩ := Proofs.FaultBook.fault_inner_returns book leaf h1 op.1 op.2 hfi
  obtain ⟨hv, hf⟩ := Proofs.FaultBook.fault_inner_post book leaf h1 op.1 op.2 hfi
  rw [hv] at hf
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_fault_specs.Prove.prove_fault_spec.ensures
  simp only [Proofs.FaultBook.is_faulted_world, Proofs.FaultRing.fault_root_world, hval, hv]
  have e256 : ∀ a b : BoundedNat (2^256), a = b → BoundedNat.eq a b = true := by
    intro a b hab
    rw [hab]
    exact Nat.beq_refl _
  rcases hring with h0 | hk
  · have hz := e256 _ _ h0
    simp [hchk.2.1, hr, hf, hz, essey_v4.State_book.retired, BoundedNat.eq]
  · cases hz0 : BoundedNat.eq (essey_v4.State_book.fault_root book.val world).1 (0 : BoundedNat (2^256)) <;>
      simp [hchk.2.1, hr, hf, hk, essey_v4.State_book.retired, BoundedNat.eq]

end essey_v4_fault_specs.Prove_Proofs
export essey_v4_fault_specs.Prove_Proofs (prove_fault_correct)
