-- sui-lean:proof-source v1
import essey_v4_loan_specs.Imt
import Proofs.BookSpend

-- sui-lean:obligation-fingerprint v1 name=imt_hint_correct sha256=f2e58b9355f4f1afc2dde576b178a62b8004a9c6118f6abaf37b69b2767496d1
namespace essey_v4_loan_specs.Imt_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem imt_hint_correct (book : (Mutation _root_.essey_v4.State_book.StateBook)) (low : BoundedNat (2^64)) (world : World) : essey_v4_loan_specs.Imt.imt_hint_correct book low world :=
  by
  unfold essey_v4_loan_specs.Imt.imt_hint_correct
  intro _
  unfold essey_v4_loan_specs.Imt.imt_hint_spec.ensures
  obtain ⟨hv, hw⟩ := Proofs.BookSpend.imt_hint_eq book low world
  have hc := Proofs.BookSpend.entriesOf_set Proofs.ImtFrame.metaCode (by decide) book.val.id
    ({ dummy_field := false } : essey_v4.State_book.ImtHintKey) low world
  simp only [Proofs.BookSpend.imt_size_world, Proofs.BookSpend.imt_root_world, hv, hw]
  rw [Proofs.BookSpend.imt_size_fst, Proofs.BookSpend.imt_size_fst, Proofs.BookSpend.imt_root_fst,
    Proofs.BookSpend.imt_root_fst, Proofs.ImtFrame.size_of_codes _ hc, Proofs.ImtFrame.root_of_codes _ hc]
  simp [BoundedNat.eq]

end essey_v4_loan_specs.Imt_Proofs
export essey_v4_loan_specs.Imt_Proofs (imt_hint_correct)

