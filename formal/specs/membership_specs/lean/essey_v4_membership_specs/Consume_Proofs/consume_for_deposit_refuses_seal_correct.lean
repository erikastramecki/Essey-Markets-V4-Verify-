-- sui-lean:proof-source v1
import essey_v4_membership_specs.Consume
import Proofs.MembershipPass

-- sui-lean:obligation-fingerprint v1 name=consume_for_deposit_refuses_seal_correct sha256=7d1ddb5a946a79e844850b96b9497f264b80ffa8912080cdda0de3b4f2e8c947
namespace essey_v4_membership_specs.Consume_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem consume_for_deposit_refuses_seal_correct (tag : BoundedNat (2^256)) (seal_ : _root_.essey_v4_membership.Membership.SealContext) (role : BoundedNat (2^8)) (nonce : BoundedNat (2^256)) : essey_v4_membership_specs.Consume.consume_for_deposit_refuses_seal_correct tag seal_ role nonce :=
  by
  unfold essey_v4_membership_specs.Consume.consume_for_deposit_refuses_seal_correct
  intro hna
  have h : essey_v4_membership.Membership.consume_for_deposit.aborts
      (essey_v4_membership.Membership.mint_seal_for_testing tag seal_ role nonce) = .NoAbort := by
    revert hna
    unfold essey_v4_membership_specs.Consume.consume_for_deposit_refuses_seal.aborts
    simp only [essey_v4_membership.Membership.mint_for_testing.aborts, essey_v4_membership.Membership.mint_seal_for_testing.aborts,
      _root_.MoveOption.none.aborts, _root_.MoveOption.some.aborts, _root_.MoveOption.is_none.aborts]
    cases essey_v4_membership.Membership.consume_for_deposit.aborts
      (essey_v4_membership.Membership.mint_seal_for_testing tag seal_ role nonce) <;> simp
  have hc := (Proofs.MembershipPass.consume_for_deposit_returns_iff _).mp h
  exfalso
  simp [Proofs.MembershipPass.DepositClass, Proofs.MembershipPass.NoN0, essey_v4_membership.Membership.mint_for_testing, essey_v4_membership.Membership.mint_seal_for_testing,
    Proofs.MembershipBase.eq_dec, Proofs.MembershipBase.neq_dec, Proofs.MembershipBase.v8_0, Proofs.MembershipBase.v8_1, Proofs.MembershipBase.v8_3,
    Proofs.MembershipBase.v8_4, Proofs.MembershipBase.v256_0, _root_.MoveOption.is_none, _root_.MoveOption.none, _root_.MoveOption.some,
    _root_.MoveVector.empty, _root_.MoveVector.singleton, _root_.MoveVector.is_empty, Proofs.MembershipPass.opt_eq_some, Proofs.MembershipPass.opt_eq_mk] at hc

end essey_v4_membership_specs.Consume_Proofs
export essey_v4_membership_specs.Consume_Proofs (consume_for_deposit_refuses_seal_correct)

