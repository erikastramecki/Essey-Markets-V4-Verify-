-- sui-lean:proof-source v1
import essey_v4_membership_specs.Consume
import Proofs.MembershipPass

-- sui-lean:obligation-fingerprint v1 name=consume_for_keeper_class_correct sha256=c4fcf0746130190579f40ddcae4da979da68465eaf95eb837f899a4f44e3a0b9
namespace essey_v4_membership_specs.Consume_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem consume_for_keeper_class_correct (tag : BoundedNat (2^256)) (room : _root_.Object.ID) (domain : BoundedNat (2^8)) (role : BoundedNat (2^8)) (n0 : (_root_.MoveOption.MoveOption (BoundedNat (2^256)))) (nonce : BoundedNat (2^256)) (registry : _root_.Object.ID) : essey_v4_membership_specs.Consume.consume_for_keeper_class_correct tag room domain role n0 nonce registry :=
  by
  unfold essey_v4_membership_specs.Consume.consume_for_keeper_class_correct
  intro hna
  have h : essey_v4_membership.Membership.consume_for_keeper.aborts
      (essey_v4_membership.Membership.mint_for_testing tag room domain role n0 nonce) registry = .NoAbort := by
    revert hna
    unfold essey_v4_membership_specs.Consume.consume_for_keeper_class.aborts
    simp only [essey_v4_membership.Membership.mint_for_testing.aborts, essey_v4_membership.Membership.mint_seal_for_testing.aborts,
      _root_.MoveOption.none.aborts, _root_.MoveOption.some.aborts, _root_.MoveOption.is_none.aborts]
    cases essey_v4_membership.Membership.consume_for_keeper.aborts
      (essey_v4_membership.Membership.mint_for_testing tag room domain role n0 nonce) registry <;> simp
  have hc := (Proofs.MembershipPass.consume_for_keeper_returns_iff _ _).mp h
  have hr := Proofs.MembershipPass.consume_for_keeper_result _ _ hc
  unfold Proofs.MembershipPass.KeeperClass at hc
  simp only [Proofs.MembershipPass.NoN0, essey_v4_membership.Membership.mint_for_testing, essey_v4_membership.Membership.mint_seal_for_testing] at hc hr
  unfold essey_v4_membership_specs.Consume.consume_for_keeper_class.ensures
  simp only [essey_v4_membership.Membership.mint_for_testing, essey_v4_membership.Membership.mint_seal_for_testing, hr]
  simp [Proofs.MembershipBase.eq_dec, Proofs.MembershipBase.neq_dec, Proofs.MembershipBase.v8_0, Proofs.MembershipBase.v8_1, Proofs.MembershipBase.v8_3,
    Proofs.MembershipBase.v8_4, Proofs.MembershipBase.v256_0, _root_.MoveOption.is_none, _root_.MoveOption.none, _root_.MoveOption.some,
    _root_.MoveVector.empty, _root_.MoveVector.singleton, _root_.MoveVector.is_empty, Proofs.MembershipPass.opt_eq_some, Proofs.MembershipPass.opt_eq_mk, hc]

end essey_v4_membership_specs.Consume_Proofs
export essey_v4_membership_specs.Consume_Proofs (consume_for_keeper_class_correct)

