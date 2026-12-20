-- sui-lean:proof-source v1
import essey_v4_loan_math_specs.Capacity
import Proofs.Capacity

-- sui-lean:obligation-fingerprint v1 name=assert_new_business_room_correct sha256=19ba4c2ee6c4ba16a6e969e53f88e7bca3cc2fa2edbdae7c92213c139982a0da
namespace essey_v4_loan_math_specs.Capacity_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem assert_new_business_room_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (p : (_root_.essey_v4_pool.Pool.Pool t_tv0)) (pairs : BoundedNat (2^64)) (world : World) : essey_v4_loan_math_specs.Capacity.assert_new_business_room_correct t_tv0 p pairs world :=
  by
  unfold essey_v4_loan_math_specs.Capacity.assert_new_business_room_correct
  intro hna
  have hno : essey_v4_pool.Pool.assert_new_business_room.aborts t_tv0 p pairs world = .NoAbort := by
    revert hna
    cases essey_v4_pool.Pool.assert_new_business_room.aborts t_tv0 p pairs world <;> simp
  obtain ⟨_, hfit⟩ := Proofs.Capacity.assert_new_business_room_returned t_tv0 p pairs world hno
  have hs := Proofs.Capacity.spec_sum (_root_.essey_v4_pool.Merkle_tree.next_index (essey_v4_pool.Pool.active t_tv0 p world).1)
    (BoundedNat.convert (essey_v4_pool.Pool.reserved_pairs t_tv0 p)) (BoundedNat.convert pairs)
    (Proofs.Capacity.conv_u64_lt _) (Proofs.Capacity.conv_u64_lt _)
  rw [Proofs.Capacity.conv_u64, Proofs.Capacity.conv_u64] at hs
  have hcap := essey_v4_loan_math_specs.Capacity.large_uint_u128_1048576_val
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_loan_math_specs.Capacity.assert_new_business_room_spec.ensures
  rw [Proofs.Capacity.next_index_eq]
  dsimp only
  show Nat.ble _ _ = true
  rw [hs, hcap, Proofs.NatBool.ble_eq_decide]
  simpa [Proofs.Capacity.leavesAfter, Proofs.Capacity.nextIdx, essey_v4_pool.Pool.reserved_pairs] using hfit

end essey_v4_loan_math_specs.Capacity_Proofs
export essey_v4_loan_math_specs.Capacity_Proofs (assert_new_business_room_correct)

