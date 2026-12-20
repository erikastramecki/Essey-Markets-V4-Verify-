-- sui-lean:proof-source v1
import essey_v4_pool_specs.Ledger
import Proofs.PoolReserve

-- sui-lean:obligation-fingerprint v1 name=room_reserve_book_correct sha256=bc0e240f67195ddb44ff3871acdca917ccda6a7e9d14c7e3542cab7d9895e760
namespace essey_v4_pool_specs.Ledger_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem room_reserve_book_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (w : t_tv1) (room : _root_.Object.ID) (pairs : BoundedNat (2^64)) (world : World) : essey_v4_pool_specs.Ledger.room_reserve_book_correct t_tv0 t_tv1 p w room pairs world :=
  by
  unfold essey_v4_pool_specs.Ledger.room_reserve_book_correct
  intro hna
  have h : essey_v4_pool.Pool.room_reserve.aborts t_tv0 t_tv1 p w room pairs world = .NoAbort := by
    revert hna
    unfold essey_v4_pool_specs.Ledger.room_reserve_book.aborts
    cases essey_v4_pool.Pool.room_reserve.aborts t_tv0 t_tv1 p w room pairs world <;> simp
  have ht := Proofs.PoolReserve.room_reserve_total t_tv0 t_tv1 p w room pairs world h
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Ledger.room_reserve_book.ensures
  simp [_root_.Integer.from_u64, _root_.Integer.add, essey_v4_pool.Pool.reserved_pairs]
  rw [ht]
  exact Int.natCast_add _ _

end essey_v4_pool_specs.Ledger_Proofs
export essey_v4_pool_specs.Ledger_Proofs (room_reserve_book_correct)

