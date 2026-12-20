-- sui-lean:proof-source v1
import essey_v4_membership_specs.Mint
import Proofs.MembershipFlow
import Proofs.MembershipMint
import Proofs.MembershipLanes

-- sui-lean:obligation-fingerprint v1 name=from_proof_canonical_correct sha256=e529a01f3e362e305cb949ea26e2915a914eb9295e9175b4bf92438ef54cf99f
namespace essey_v4_membership_specs.Mint_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem from_proof_canonical_correct (key : _root_.essey_v4_membership.Membership.PassKey) (tag : BoundedNat (2^256)) (proof : (List (BoundedNat (2^8)))) (room : _root_.Object.ID) (n0 : (_root_.MoveOption.MoveOption (BoundedNat (2^256)))) (nonce : BoundedNat (2^256)) (domain : BoundedNat (2^8)) (clock : _root_.Clock.Clock) (ctx : _root_.Tx_context.TxContext) (world : World) : essey_v4_membership_specs.Mint.from_proof_canonical_correct key tag proof room n0 nonce domain clock ctx world :=
  by
  unfold essey_v4_membership_specs.Mint.from_proof_canonical_correct
  intro hna
  have h : essey_v4_membership.Membership.from_proof.aborts key tag proof room n0 nonce domain clock ctx world
      = .NoAbort := by
    revert hna
    unfold essey_v4_membership_specs.Mint.from_proof_canonical.aborts
    cases essey_v4_membership.Membership.from_proof.aborts key tag proof room n0 nonce domain clock ctx world <;>
      simp
  obtain ⟨c1, c2, hdom, hn0, _, _, _⟩ :=
    Proofs.MembershipMint.from_proof_checks key tag proof room n0 nonce domain clock ctx world h
  have e1 : BoundedNat.lt tag essey_v4_membership_specs.Mint.large_uint_u256_21888242871839275222246405745257275088548364400416034343698204186575808495617 = true := by
    rw [Proofs.MembershipBase.lt_dec,
      essey_v4_membership_specs.Mint.large_uint_u256_21888242871839275222246405745257275088548364400416034343698204186575808495617_val]
    exact decide_eq_true c1
  have e2 : BoundedNat.lt nonce essey_v4_membership_specs.Mint.large_uint_u256_21888242871839275222246405745257275088548364400416034343698204186575808495617 = true := by
    rw [Proofs.MembershipBase.lt_dec,
      essey_v4_membership_specs.Mint.large_uint_u256_21888242871839275222246405745257275088548364400416034343698204186575808495617_val]
    exact decide_eq_true c2
  unfold essey_v4_membership_specs.Mint.from_proof_canonical.ensures
  split
  simp only [e1, e2, Proofs.MembershipBase.eq_dec, Proofs.MembershipBase.v8_1, Proofs.MembershipBase.v8_2,
    Proofs.MembershipBase.v8_3, _root_.MoveOption.is_some, _root_.MoveVector.is_empty]
  by_cases hv : n0.vec = []
  · have d2 : ¬ domain.val = 2 := fun d => hn0.mpr d hv
    rcases hdom with d | d | d <;> simp [d, hv] <;> omega
  · have d2 : domain.val = 2 := hn0.mp hv
    simp [d2, hv]

end essey_v4_membership_specs.Mint_Proofs
export essey_v4_membership_specs.Mint_Proofs (from_proof_canonical_correct)

