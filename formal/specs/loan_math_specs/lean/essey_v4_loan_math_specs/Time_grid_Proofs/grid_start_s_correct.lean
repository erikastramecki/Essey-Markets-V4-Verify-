-- sui-lean:proof-source v1
import essey_v4_loan_math_specs.Time_grid
import Proofs.TimeGrid

-- sui-lean:obligation-fingerprint v1 name=grid_start_s_correct sha256=74b01e8a29769f21a8f8c79e8685118d7366f6c0fae52621062aee075b201a54
namespace essey_v4_loan_math_specs.Time_grid_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem grid_start_s_correct (clock : _root_.Clock.Clock) : essey_v4_loan_math_specs.Time_grid.grid_start_s_correct clock :=
  by
  unfold essey_v4_loan_math_specs.Time_grid.grid_start_s_correct
  obtain ⟨h1, h2, h3⟩ := Proofs.TimeGrid.grid_start_s_bounds clock
  have hs := Proofs.TimeGrid.clockS_lt clock
  unfold Proofs.TimeGrid.clockS at h2 h3 hs
  have v300 : (300 : BoundedNat (2^64)).val = 300 := rfl
  have v0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  have v1000 : (1000 : BoundedNat (2^64)).val = 1000 := rfl
  have hadd : (BoundedNat.add (BoundedNat.div (_root_.Clock.timestamp_ms clock) (1000 : BoundedNat (2^64)))
      (300 : BoundedNat (2^64))).val = clock.timestamp_ms.val / 1000 + 300 :=
    BoundedNat.add_val_of_no_overflow _ _ (by show clock.timestamp_ms.val / 1000 + 300 < 2^64; omega)
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_loan_math_specs.Time_grid.grid_start_s_spec.ensures
  have hsv : (BoundedNat.div (_root_.Clock.timestamp_ms clock) (1000 : BoundedNat (2^64))).val
      = clock.timestamp_ms.val / 1000 := rfl
  simp [BoundedNat.mod, hsv, hadd, v300, v0, h1, h2, h3]

end essey_v4_loan_math_specs.Time_grid_Proofs
export essey_v4_loan_math_specs.Time_grid_Proofs (grid_start_s_correct)

