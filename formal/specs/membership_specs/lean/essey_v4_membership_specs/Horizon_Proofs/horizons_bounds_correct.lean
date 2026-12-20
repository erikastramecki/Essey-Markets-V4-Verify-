-- sui-lean:proof-source v1
import essey_v4_membership_specs.Horizon
import Proofs.MembershipHorizon

-- sui-lean:obligation-fingerprint v1 name=horizons_bounds_correct sha256=6943e2a9ad7d46bd2e2a1255d3086eb1daa97c979d93bb2c0faa1b5a74b30e3e
namespace essey_v4_membership_specs.Horizon_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem horizons_bounds_correct (now_ms : BoundedNat (2^64)) : essey_v4_membership_specs.Horizon.horizons_bounds_correct now_ms :=
  by
  unfold essey_v4_membership_specs.Horizon.horizons_bounds_correct
  intro hna
  have h : essey_v4_membership.Membership.horizons.aborts now_ms = .NoAbort := by
    revert hna
    unfold essey_v4_membership_specs.Horizon.horizons_bounds.aborts
    simp only [essey_v4_membership.Membership.horizons_for_testing.aborts]
    cases essey_v4_membership.Membership.horizons.aborts now_ms <;> simp
  obtain ⟨b1, b2, b3, b4⟩ := Proofs.MembershipHorizon.horizons_bracket now_ms h
  have hS : essey_v4_membership_specs.Horizon.large_uint_u64_3600000.val = Proofs.MembershipHorizon.Hour :=
    essey_v4_membership_specs.Horizon.large_uint_u64_3600000_val
  have clauses : ∀ near far : BoundedNat (2^64), now_ms.val < near.val →
      near.val ≤ now_ms.val + Proofs.MembershipHorizon.Hour → near.val % Proofs.MembershipHorizon.Hour = 0 →
      far.val = near.val + Proofs.MembershipHorizon.Hour →
      (BoundedNat.gt near now_ms &&
        decide (_root_.Integer.lte (_root_.Integer.sub (_root_.Integer.from_u64 near) (_root_.Integer.from_u64 now_ms))
          (_root_.Integer.from_u64 essey_v4_membership_specs.Horizon.large_uint_u64_3600000)) &&
        BoundedNat.eq (BoundedNat.mod near essey_v4_membership_specs.Horizon.large_uint_u64_3600000) 0 &&
        (_root_.Integer.from_u64 far == _root_.Integer.add (_root_.Integer.from_u64 near)
          (_root_.Integer.from_u64 essey_v4_membership_specs.Horizon.large_uint_u64_3600000))) = true := by
    intro near far c1 c2 c3 c4
    have g1 : BoundedNat.gt near now_ms = true := Nat.blt_eq.mpr c1
    have g2 : _root_.Integer.lte (_root_.Integer.sub (_root_.Integer.from_u64 near) (_root_.Integer.from_u64 now_ms))
        (_root_.Integer.from_u64 essey_v4_membership_specs.Horizon.large_uint_u64_3600000) := by
      show (near.val : Int) - (now_ms.val : Int) ≤
        (essey_v4_membership_specs.Horizon.large_uint_u64_3600000.val : Int)
      rw [hS]
      omega
    have g3 : BoundedNat.eq (BoundedNat.mod near essey_v4_membership_specs.Horizon.large_uint_u64_3600000) 0
        = true := by
      rw [Proofs.MembershipBase.eq_dec, Proofs.MembershipBase.v64_0]
      show decide (near.val % essey_v4_membership_specs.Horizon.large_uint_u64_3600000.val = 0) = true
      rw [hS]
      exact decide_eq_true c3
    have g4 : _root_.Integer.from_u64 far = _root_.Integer.add (_root_.Integer.from_u64 near)
        (_root_.Integer.from_u64 essey_v4_membership_specs.Horizon.large_uint_u64_3600000) := by
      show (far.val : Int) =
        (near.val : Int) + (essey_v4_membership_specs.Horizon.large_uint_u64_3600000.val : Int)
      rw [hS, c4]
      omega
    simp [g1, g2, g3, g4]
  unfold essey_v4_membership_specs.Horizon.horizons_bounds.ensures
  simp only [essey_v4_membership.Membership.horizons_for_testing]
  exact eq_true (clauses _ _ b1 b2 b3 b4)

end essey_v4_membership_specs.Horizon_Proofs
export essey_v4_membership_specs.Horizon_Proofs (horizons_bounds_correct)

