-- sui-lean:proof-source v1
import essey_v4_membership_specs.Key
import Proofs.MembershipKey

-- sui-lean:obligation-fingerprint v1 name=new_pass_key_role_correct sha256=49a74687c511acb87d4c0829b883aa2a1ad12dce44b3bc0e53c8931258c005ca
namespace essey_v4_membership_specs.Key_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem new_pass_key_role_correct (cap : _root_.essey_v4_membership.Membership.PassAdminCap) (role : BoundedNat (2^8)) (ctx : (Mutation _root_.Tx_context.TxContext)) (world : World) : essey_v4_membership_specs.Key.new_pass_key_role_correct cap role ctx world :=
  by
  unfold essey_v4_membership_specs.Key.new_pass_key_role_correct
  intro hna
  have h : essey_v4_membership.Membership.new_pass_key.aborts cap role ctx world = .NoAbort := by
    revert hna
    unfold essey_v4_membership_specs.Key.new_pass_key_role.aborts
    cases essey_v4_membership.Membership.new_pass_key.aborts cap role ctx world <;> simp
  have hr := Proofs.MembershipKey.new_pass_key_role cap role ctx world h
  unfold essey_v4_membership_specs.Key.new_pass_key_role.ensures
  split
  simp only [Proofs.MembershipBase.eq_dec, Proofs.MembershipBase.v8_0, Proofs.MembershipBase.v8_1]
  rcases hr with r | r <;> simp [r]

end essey_v4_membership_specs.Key_Proofs
export essey_v4_membership_specs.Key_Proofs (new_pass_key_role_correct)

