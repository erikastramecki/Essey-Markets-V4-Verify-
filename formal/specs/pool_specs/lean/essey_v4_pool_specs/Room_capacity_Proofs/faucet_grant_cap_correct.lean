-- sui-lean:proof-source v1
import essey_v4_pool_specs.Room_capacity
import Proofs.PoolInv

-- sui-lean:obligation-fingerprint v1 name=faucet_grant_cap_correct sha256=f32c52ce7593e260215823772d08e0a4411a4e0a1841ab45b64190b163ae276f
namespace essey_v4_pool_specs.Room_capacity_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem faucet_grant_cap_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (cap : _root_.essey_v4_pool.Pool.FaucetCap) (cfg : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv0)) (proof : (List (BoundedNat (2^8)))) (note : BoundedNat (2^256)) (fee_note : BoundedNat (2^256)) (eph_x : BoundedNat (2^256)) (eph_y : BoundedNat (2^256)) (fee_ct : BoundedNat (2^256)) (fee_commit : BoundedNat (2^256)) (enc_note : (List (BoundedNat (2^8)))) (enc_fee : (List (BoundedNat (2^8)))) (clock : _root_.Clock.Clock) (world : World) : essey_v4_pool_specs.Room_capacity.faucet_grant_cap_correct t_tv0 p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock world :=
  by
  unfold essey_v4_pool_specs.Room_capacity.faucet_grant_cap_correct
  intro hna
  have h2 : (2 : BoundedNat (2^64)).val = 2 := rfl
  have h : essey_v4_pool.Pool.faucet_grant.aborts t_tv0 p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock world = .NoAbort := by
    revert hna
    unfold essey_v4_pool_specs.Room_capacity.faucet_grant_cap.aborts
    simp only [Proofs.PoolTree.next_index_world]
    cases essey_v4_pool.Pool.faucet_grant.aborts t_tv0 p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock world <;> simp
  obtain ⟨c, _, _, r, n⟩ := Proofs.PoolInv.faucet_grant_ins t_tv0 p cap cfg proof note fee_note eph_x eph_y fee_ct fee_commit enc_note enc_fee clock world h
  unfold essey_v4_pool_specs.Room_capacity.faucet_grant_cap.ensures essey_v4_pool_specs.Room_capacity.leaves_after
  simp only [Proofs.PoolTree.next_index_world]
  simp only [_root_.Integer.from_u64, _root_.Integer.add, _root_.Integer.mul, _root_.Integer.sub, _root_.Integer.lte,
    essey_v4_pool.Pool.reserved_pairs, Proofs.PoolInv.next_index_nextOf, h2,
    essey_v4_pool_specs.Room_capacity.large_uint_u64_1048576_val]
  simp only [eq_iff_iff, iff_true, Bool.and_eq_true, decide_eq_true_eq]
  rw [n, r]
  have c2 : Proofs.PoolInv.nextOf t_tv0 p.val world + 2 + 2 * p.val.reserved_pairs.val ≤ 1048576 := by omega
  exact_mod_cast c2

end essey_v4_pool_specs.Room_capacity_Proofs
export essey_v4_pool_specs.Room_capacity_Proofs (faucet_grant_cap_correct)

