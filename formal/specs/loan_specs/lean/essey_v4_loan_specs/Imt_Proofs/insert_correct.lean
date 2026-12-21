-- sui-lean:proof-source v1
import essey_v4_loan_specs.Imt
import Proofs.ImtFrame

-- sui-lean:obligation-fingerprint v1 name=insert_correct sha256=7266c721c6b1b3e9366957c0a159feebc21f29eb39b3c7854d5cb42577588357
namespace essey_v4_loan_specs.Imt_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem insert_correct (id : (Mutation _root_.Object.UID)) (x : BoundedNat (2^256)) (low : BoundedNat (2^64)) (world : World) : essey_v4_loan_specs.Imt.insert_correct id x low world :=
  by
  unfold essey_v4_loan_specs.Imt.insert_correct
  intro hna
  have h : essey_v4.Spent_imt.insert.aborts id x low world = .NoAbort := by
    revert hna
    cases essey_v4.Spent_imt.insert.aborts id x low world <;> simp
  obtain ⟨_, hn, _, hg, h4⟩ := Proofs.ImtFrame.cont_noabort id x low _ (Proofs.ImtFrame.pre_noabort id x low world h)
  obtain ⟨ha, hr⟩ := Proofs.ImtFrame.cont4_noabort id x low _ h4
  obtain ⟨hm, hmeta, hlow, hnew, _, _, _⟩ :=
    Proofs.ImtFrame.final_reads id x low _ (Proofs.ImtFrame.size_ne_low id x low _ ha)
  have hsz : (essey_v4.Spent_imt.size id.val world).1 = (Proofs.ImtFrame.metaOf id (Proofs.ImtFrame.preW id world)).size := by
    unfold essey_v4.Spent_imt.size Proofs.ImtFrame.preW Proofs.ImtFrame.metaOf
    cases hh : (_root_.Dynamic_field.has essey_v4.Spent_imt.MetaKey id.val { dummy_field := false } world).1
    · simp only [hh, Bool.not_false, if_true, Bool.false_eq_true, if_false]
      rw [Proofs.ImtFrame.start_eq id world, DynamicFieldEffects.borrow_add_same]
    · simp [hh, dynamic_field_borrow_snd]
  unfold essey_v4_loan_specs.Imt.insert_spec.ensures
  rw [Proofs.ImtFrame.size_pair id.val world]
  simp only []
  rw [Proofs.ImtFrame.insert_eq id x low world h]
  simp only []
  simp only [Proofs.ImtFrame.size_snd, Proofs.ImtFrame.leaf_snd, Proofs.ImtFrame.root_snd]
  have hl := Proofs.ImtFrame.leaf_fields id low (Proofs.ImtFrame.finalW id x low (Proofs.ImtFrame.preW id world))
  have hn' := Proofs.ImtFrame.leaf_fields id (Proofs.ImtFrame.metaOf id (Proofs.ImtFrame.preW id world)).size
    (Proofs.ImtFrame.finalW id x low (Proofs.ImtFrame.preW id world))
  rw [hsz, Proofs.ImtFrame.size_of_has _ _ hm, Proofs.ImtFrame.root_of_has _ _ hm, Proofs.ImtFrame.known_of_has _ _ _ hm,
    hl.1, hl.2.1, hl.2.2, hn'.1, hn'.2.2, hmeta, hlow, hnew, Proofs.ImtFrame.pushed_root _ _ hr,
    Proofs.ImtFrame.pushed_contains _ _ hr]
  obtain ⟨hv, hnx⟩ := hg
  have z0 : (0 : BoundedNat (2^256)).val = 0 := rfl
  have hvB : Nat.blt (Proofs.ImtFrame.leafOf id low (Proofs.ImtFrame.preW id world)).value.val x.val = true :=
    Nat.blt_eq.mpr hv
  simp only [Proofs.ImtFrame.lowered, Proofs.ImtFrame.added, Proofs.ImtFrame.pushed, BoundedNat.eq, BoundedNat.lt,
    BoundedNat.neq, Nat.beq_refl, hvB, if_true, Bool.true_and, Bool.and_true]
  rcases hnx with h0 | h1
  · simp [h0, z0]
  · by_cases h0 : (Proofs.ImtFrame.leafOf id low (Proofs.ImtFrame.preW id world)).next_value.val = 0
    · simp [h0, z0]
    · simp [h0, z0, Nat.blt_eq.mpr h1]

end essey_v4_loan_specs.Imt_Proofs
export essey_v4_loan_specs.Imt_Proofs (insert_correct)

