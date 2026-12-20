-- sui-lean:proof-source v1
import essey_v4_fault_specs.Fault
import Proofs.FaultBook

-- sui-lean:obligation-fingerprint v1 name=fault_inner_keeps_book_correct sha256=86a17460926e2a955d33d83e1ef3d1492d28eb657b2090f6345fed189a9fb524
namespace essey_v4_fault_specs.Fault_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem fault_inner_keeps_book_correct (book : (Mutation _root_.essey_v4.State_book.StateBook)) (leaf : BoundedNat (2^256)) (h1 : BoundedNat (2^256)) (plain : (_root_.MoveOption.MoveOption (List (BoundedNat (2^8))))) (nullifier : BoundedNat (2^256)) (root : BoundedNat (2^256)) (world : World) : essey_v4_fault_specs.Fault.fault_inner_keeps_book_correct book leaf h1 plain nullifier root world :=
  by
  unfold essey_v4_fault_specs.Fault.fault_inner_keeps_book_correct
  intro hna
  have hsw : ∀ (b : essey_v4.State_book.StateBook) (n : BoundedNat (2^256)) (w : World),
      (essey_v4.State_book.is_spent b n w).2 = w := fun _ _ _ => rfl
  have hkw : ∀ (b : essey_v4.State_book.StateBook) (r : BoundedNat (2^256)) (w : World),
      (essey_v4.State_book.is_known_root b r w).2 = w := by
    intro b r w
    unfold essey_v4.State_book.is_known_root _root_.Dynamic_field.has
    cases essey_v4.State_tree.is_known_root b.tree r <;> rfl
  have hno : essey_v4.Outer.fault_inner.aborts book leaf h1 plain world = .NoAbort := by
    revert hna
    unfold essey_v4_fault_specs.Fault.fault_inner_keeps_book.aborts
    simp only [hsw, hkw]
    cases essey_v4.Outer.fault_inner.aborts book leaf h1 plain world <;>
      cases hka : essey_v4.State_tree.is_known_root.aborts book.val.tree root <;>
      simp [essey_v4.State_book.is_spent.aborts, essey_v4.State_book.is_known_root.aborts, hka]
  obtain ⟨hs, hk⟩ := Proofs.FaultBook.fault_inner_keeps_book book leaf h1 nullifier root plain world hno
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_fault_specs.Fault.fault_inner_keeps_book.ensures
  simp only [hsw, hkw]
  simp [hs, hk]

end essey_v4_fault_specs.Fault_Proofs
export essey_v4_fault_specs.Fault_Proofs (fault_inner_keeps_book_correct)

