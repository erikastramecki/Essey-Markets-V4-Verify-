import Proofs.MembershipMint
import Proofs.MembershipPass

/-! `membership.move` end to end: a pass that a consume variant accepts was built by a mint whose proof verified
under the `PassKey`'s epoch and issuer key at the time of the mint. `Membership` has no ability
(membership.move:80), so Move itself gives each built pass exactly one consume; that half is the type rule and is
not proved in Lean. The first two theorems are for the two variants the V4 loan package calls. -/
namespace Proofs.MembershipFlow

open essey_v4_membership.Membership Proofs.MembershipBase Proofs.MembershipMint Proofs.MembershipPass

/-- `consume_for_spend` on a pass from `from_proof`: the pass is a member's, in the spend domain, bound to the
`n0` the caller names, at nonce 0, and its proof verified for that binding. -/
theorem spend_pass_verified (key : PassKey) (tag : BoundedNat (2^256)) (proof : List (BoundedNat (2^8)))
    (room : _root_.Object.ID) (n0 : _root_.MoveOption.MoveOption (BoundedNat (2^256))) (nonce : BoundedNat (2^256))
    (domain : BoundedNat (2^8)) (clock : _root_.Clock.Clock) (ctx : _root_.Tx_context.TxContext) (world : World)
    (spend_n0 : BoundedNat (2^256))
    (hm : from_proof.aborts key tag proof room n0 nonce domain clock ctx world = .NoAbort)
    (hc : consume_for_spend.aborts (from_proof key tag proof room n0 nonce domain clock ctx world).1 spend_n0
      = .NoAbort) :
    consume_for_spend (from_proof key tag proof room n0 nonce domain clock ctx world).1 spend_n0 = (tag, room) ∧
      key.role.val = 0 ∧ domain.val = 2 ∧ n0.vec = [spend_n0] ∧ nonce.val = 0 ∧
      Verified key tag (context_of (BoundedNat.convert domain) room (bindOf n0 domain ctx world)) nonce proof
        clock := by
  have hcls := (consume_for_spend_returns_iff _ _).mp hc
  have hres := consume_for_spend_result _ _ hcls
  rw [from_proof_val key tag proof room n0 nonce domain clock ctx world hm] at hcls hres
  obtain ⟨_, _, _, hn0, _, _, hv⟩ := from_proof_checks key tag proof room n0 nonce domain clock ctx world hm
  obtain ⟨r, n, z⟩ := hcls
  have hn : n0.vec = [spend_n0] := n
  refine ⟨?_, r, hn0.mp (by rw [hn]; simp), hn, z, hv⟩
  rw [from_proof_val key tag proof room n0 nonce domain clock ctx world hm]
  exact hres

/-- `consume_for_seal` on a pass from `from_proof_seal`: the pass is a member's, its seal context is the one the
caller expects, and its proof verified for that context's room and `bind`. -/
theorem seal_pass_verified (key : PassKey) (tag : BoundedNat (2^256)) (proof : List (BoundedNat (2^8)))
    (sc expected : SealContext) (nonce : BoundedNat (2^256)) (clock : _root_.Clock.Clock)
    (hm : from_proof_seal.aborts key tag proof sc nonce clock = .NoAbort)
    (hc : consume_for_seal.aborts (from_proof_seal key tag proof sc nonce clock) expected = .NoAbort) :
    consume_for_seal (from_proof_seal key tag proof sc nonce clock) expected = (tag, sc.room) ∧
      key.role.val = 0 ∧ sc = expected ∧
      Verified key tag (context_of (BoundedNat.convert (1 : BoundedNat (2^8))) sc.room sc.bind) nonce proof
        clock := by
  have hcls := (consume_for_seal_returns_iff _ _).mp hc
  have hres := consume_for_seal_result _ _ hcls
  rw [from_proof_seal_val key tag proof sc nonce clock hm] at hcls hres
  obtain ⟨_, _, _, hv⟩ := from_proof_seal_checks key tag proof sc nonce clock hm
  obtain ⟨r, e⟩ := hcls
  have he : sc = expected := by
    simpa [_root_.MoveOption.some, _root_.MoveVector.singleton] using e
  refine ⟨?_, r, he, hv⟩
  rw [from_proof_seal_val key tag proof sc nonce clock hm]
  exact hres

/-- A pass from `from_proof` is never accepted as a seal pass, and a pass from `from_proof_seal` is accepted by
no variant but `consume_for_seal`. -/
theorem mint_paths_apart (key : PassKey) (tag : BoundedNat (2^256)) (proof : List (BoundedNat (2^8)))
    (room : _root_.Object.ID) (n0 : _root_.MoveOption.MoveOption (BoundedNat (2^256))) (nonce : BoundedNat (2^256))
    (domain : BoundedNat (2^8)) (clock : _root_.Clock.Clock) (ctx : _root_.Tx_context.TxContext) (world : World)
    (expected : SealContext)
    (hm : from_proof.aborts key tag proof room n0 nonce domain clock ctx world = .NoAbort) :
    ¬ SealClass (from_proof key tag proof room n0 nonce domain clock ctx world).1 expected := by
  rw [from_proof_val key tag proof room n0 nonce domain clock ctx world hm]
  intro hs
  have : (_root_.MoveOption.none SealContext).vec = [expected] := hs.2
  simp [_root_.MoveOption.none, _root_.MoveVector.empty] at this

theorem seal_pass_only_for_seal (key : PassKey) (tag : BoundedNat (2^256)) (proof : List (BoundedNat (2^8)))
    (sc : SealContext) (nonce : BoundedNat (2^256)) (clock : _root_.Clock.Clock) (spend_n0 : BoundedNat (2^256))
    (registry : _root_.Object.ID) (hm : from_proof_seal.aborts key tag proof sc nonce clock = .NoAbort) :
    ¬ ConsumeClass (from_proof_seal key tag proof sc nonce clock) ∧
      ¬ DepositClass (from_proof_seal key tag proof sc nonce clock) ∧
      ¬ SpendClass (from_proof_seal key tag proof sc nonce clock) spend_n0 ∧
      ¬ KeeperClass (from_proof_seal key tag proof sc nonce clock) registry ∧
      ¬ KeeperReadClass (from_proof_seal key tag proof sc nonce clock) registry := by
  rw [from_proof_seal_val key tag proof sc nonce clock hm]
  refine ⟨fun h => h.2.1 v8_4, fun h => h.2.1 v8_4, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have : (_root_.MoveOption.none (BoundedNat (2^256))).vec = [spend_n0] := h.2.1
    simp [_root_.MoveOption.none, _root_.MoveVector.empty] at this
  · have : (4 : BoundedNat (2^8)).val = 3 := h.2.1
    rw [v8_4] at this
    omega
  · have : (4 : BoundedNat (2^8)).val = 3 := h.2.1
    rw [v8_4] at this
    omega

end Proofs.MembershipFlow
