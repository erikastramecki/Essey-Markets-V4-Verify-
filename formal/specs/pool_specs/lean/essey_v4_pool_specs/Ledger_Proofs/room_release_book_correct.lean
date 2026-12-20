-- sui-lean:proof-source v1
import essey_v4_pool_specs.Ledger
import Proofs.PoolReserve

-- sui-lean:obligation-fingerprint v1 name=room_release_book_correct sha256=133358f2a946abc65e32e4313e51ba73ec12521bdea2f5b07754c14bd0f9542a
namespace essey_v4_pool_specs.Ledger_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem room_release_book_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (w : t_tv1) (room : _root_.Object.ID) (pairs : BoundedNat (2^64)) : essey_v4_pool_specs.Ledger.room_release_book_correct t_tv0 t_tv1 p w room pairs :=
  by
  unfold essey_v4_pool_specs.Ledger.room_release_book_correct
  intro hna
  have h : essey_v4_pool.Pool.room_release.aborts t_tv0 t_tv1 p w room pairs = .NoAbort := by
    revert hna
    unfold essey_v4_pool_specs.Ledger.room_release_book.aborts
    cases essey_v4_pool.Pool.room_release.aborts t_tv0 t_tv1 p w room pairs <;> simp
  have ht := Proofs.PoolReserve.room_release_total t_tv0 t_tv1 p w room pairs h
  have hle : pairs.val ≤ p.val.reserved_pairs.val := by omega
  have ht' : (essey_v4_pool.Pool.room_release t_tv0 t_tv1 p w room pairs).val.reserved_pairs.val =
      p.val.reserved_pairs.val - pairs.val := by omega
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Ledger.room_release_book.ensures
  simp [_root_.Integer.from_u64, _root_.Integer.sub, essey_v4_pool.Pool.reserved_pairs]
  rw [ht']
  exact Int.ofNat_sub hle

end essey_v4_pool_specs.Ledger_Proofs
export essey_v4_pool_specs.Ledger_Proofs (room_release_book_correct)

