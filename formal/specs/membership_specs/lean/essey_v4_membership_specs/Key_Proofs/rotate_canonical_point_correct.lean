-- sui-lean:proof-source v1
import essey_v4_membership_specs.Key
import Proofs.MembershipKey
import Proofs.MembershipCurve
import Proofs.MembershipIssuer

-- sui-lean:obligation-fingerprint v1 name=rotate_canonical_point_correct sha256=9717071130891eda456e0f580c6cf7c2aa6562611f2be8d0be7a1eb098b2254e
namespace essey_v4_membership_specs.Key_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem rotate_canonical_point_correct (cap : (Mutation _root_.essey_v4_membership.Membership.PassAdminCap)) (key : (Mutation _root_.essey_v4_membership.Membership.PassKey)) (ax : BoundedNat (2^256)) (ay : BoundedNat (2^256)) (world : World) : essey_v4_membership_specs.Key.rotate_canonical_point_correct cap key ax ay world :=
  by
  unfold essey_v4_membership_specs.Key.rotate_canonical_point_correct
  intro hna
  have h : essey_v4_membership.Membership.rotate.aborts cap key ax ay world = .NoAbort := by
    revert hna
    unfold essey_v4_membership_specs.Key.rotate_canonical_point.aborts
    cases essey_v4_membership.Membership.rotate.aborts cap key ax ay world <;> simp
  obtain ⟨hax, hay, hne, _, _⟩ := Proofs.MembershipKey.rotate_checks cap key ax ay world h
  have e1 : BoundedNat.lt ax essey_v4_membership_specs.Key.large_uint_u256_21888242871839275222246405745257275088548364400416034343698204186575808495617 = true := by
    rw [Proofs.MembershipBase.lt_dec,
      essey_v4_membership_specs.Key.large_uint_u256_21888242871839275222246405745257275088548364400416034343698204186575808495617_val]
    exact decide_eq_true hax
  have e2 : BoundedNat.lt ay essey_v4_membership_specs.Key.large_uint_u256_21888242871839275222246405745257275088548364400416034343698204186575808495617 = true := by
    rw [Proofs.MembershipBase.lt_dec,
      essey_v4_membership_specs.Key.large_uint_u256_21888242871839275222246405745257275088548364400416034343698204186575808495617_val]
    exact decide_eq_true hay
  have e3 : (if BoundedNat.eq ax 0 = true then BoundedNat.eq ay 1 else false) = false := by
    simp only [Proofs.MembershipBase.eq_dec, Proofs.MembershipBase.v256_0, Proofs.MembershipBase.v256_1]
    by_cases a : ax.val = 0
    · by_cases b : ay.val = 1
      · exact absurd ⟨a, b⟩ hne
      · simp [a, b]
    · simp [a]
  unfold essey_v4_membership_specs.Key.rotate_canonical_point.ensures
  split
  simp only [e1, e2, e3]
  simp

end essey_v4_membership_specs.Key_Proofs
export essey_v4_membership_specs.Key_Proofs (rotate_canonical_point_correct)

