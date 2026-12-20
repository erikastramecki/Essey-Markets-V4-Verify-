-- sui-lean:proof-source v1
import essey_v4_loan_math_specs.Capacity
import Proofs.Capacity

-- sui-lean:obligation-fingerprint v1 name=in_reserve_correct sha256=b5a7c57c92ef9d085a3a29c5cfafa090bfab289720b45cf319bc1f269e3168d3
namespace essey_v4_loan_math_specs.Capacity_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem in_reserve_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (p : (_root_.essey_v4_pool.Pool.Pool t_tv0)) (pairs : BoundedNat (2^64)) (world : World) : essey_v4_loan_math_specs.Capacity.in_reserve_correct t_tv0 p pairs world :=
  by
  unfold essey_v4_loan_math_specs.Capacity.in_reserve_correct
  intro _
  have hs := Proofs.Capacity.spec_sum (_root_.essey_v4_pool.Merkle_tree.next_index (essey_v4_pool.Pool.active t_tv0 p world).1)
    (BoundedNat.convert (essey_v4_pool.Pool.reserved_pairs t_tv0 p)) (BoundedNat.convert pairs)
    (Proofs.Capacity.conv_u64_lt _) (Proofs.Capacity.conv_u64_lt _)
  rw [Proofs.Capacity.conv_u64, Proofs.Capacity.conv_u64] at hs
  have hcap := essey_v4_loan_math_specs.Capacity.large_uint_u128_1048576_val
  have hv := Proofs.Capacity.in_reserve_value t_tv0 p pairs world
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_loan_math_specs.Capacity.in_reserve_spec.ensures
  rw [Proofs.Capacity.next_index_eq]
  dsimp only
  rcases hR : essey_v4.Unpriced.in_reserve t_tv0 p pairs world with ⟨b, w1⟩
  rw [hR] at hv
  simp only at hv
  subst hv
  show (_ == Nat.blt _ _) = true
  rw [hs, hcap, Proofs.NatBool.blt_eq_decide]
  simp [Proofs.Capacity.leavesAfter, Proofs.Capacity.nextIdx, essey_v4_pool.Pool.reserved_pairs]

end essey_v4_loan_math_specs.Capacity_Proofs
export essey_v4_loan_math_specs.Capacity_Proofs (in_reserve_correct)

