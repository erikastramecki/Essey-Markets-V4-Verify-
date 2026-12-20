-- sui-lean:proof-source v1
import essey_v4_pool_specs.Room_capacity
import Proofs.PoolInv

-- sui-lean:obligation-fingerprint v1 name=room_apply_cap_correct sha256=03e3f43323a7817c435af3b66bf6bf9262465cf96a0070d4b1dd425439e4b066
namespace essey_v4_pool_specs.Room_capacity_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem room_apply_cap_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (w : t_tv1) (root : BoundedNat (2^256)) (nulls : (List (BoundedNat (2^256)))) (leaves : (List (BoundedNat (2^256)))) (encs : (List (List (BoundedNat (2^8))))) (world : World) : essey_v4_pool_specs.Room_capacity.room_apply_cap_correct t_tv0 t_tv1 p w root nulls leaves encs world :=
  by
  unfold essey_v4_pool_specs.Room_capacity.room_apply_cap_correct
  intro hna
  have h2 : (2 : BoundedNat (2^64)).val = 2 := rfl
  have h : essey_v4_pool.Pool.room_apply.aborts t_tv0 t_tv1 p w root nulls leaves encs world = .NoAbort := by
    revert hna
    unfold essey_v4_pool_specs.Room_capacity.room_apply_cap.aborts
    simp only [Proofs.PoolTree.next_index_world]
    cases essey_v4_pool.Pool.room_apply.aborts t_tv0 t_tv1 p w root nulls leaves encs world <;> simp
    cases essey_v4_pool.Pool.next_index.aborts t_tv0 p.val world <;> simp [h2]
  obtain ⟨c, _, _, r, n⟩ := Proofs.PoolInv.room_apply_ins t_tv0 t_tv1 p w root nulls leaves encs world h
  unfold essey_v4_pool_specs.Room_capacity.room_apply_cap.ensures essey_v4_pool_specs.Room_capacity.leaves_after
  simp only [Proofs.PoolTree.next_index_world]
  simp only [_root_.Integer.from_u64, _root_.Integer.add, _root_.Integer.mul, _root_.Integer.sub, _root_.Integer.lte,
    essey_v4_pool.Pool.reserved_pairs, Proofs.PoolInv.next_index_nextOf, h2,
    essey_v4_pool_specs.Room_capacity.large_uint_u64_1048576_val]
  simp only [eq_iff_iff, iff_true, Bool.and_eq_true, decide_eq_true_eq]
  rw [n, r]
  have c2 : Proofs.PoolInv.nextOf t_tv0 p.val world + 4 + 2 * p.val.reserved_pairs.val ≤ 1048576 := by omega
  exact ⟨by exact_mod_cast (show Proofs.PoolInv.nextOf t_tv0 p.val world + 2 * p.val.reserved_pairs.val + 4 ≤
    1048576 by omega), by exact_mod_cast c2⟩

end essey_v4_pool_specs.Room_capacity_Proofs
export essey_v4_pool_specs.Room_capacity_Proofs (room_apply_cap_correct)

