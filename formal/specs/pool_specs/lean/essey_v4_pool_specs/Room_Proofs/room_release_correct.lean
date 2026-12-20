-- sui-lean:proof-source v1
import essey_v4_pool_specs.Room
import Proofs.RoomGate

-- sui-lean:obligation-fingerprint v1 name=room_release_correct sha256=72b334a618317335c36f54da9743e815b40a2ecc35c5d08c44ad4f35c98cc867
namespace essey_v4_pool_specs.Room_Proofs

open essey_v4_pool.Pool Proofs.RoomGate

/-- R1 for `room_release` (`pool.move:616-622`): it returns only if `W` is on the allow list, and when the pool is
live for it and `W` is not on the list it aborts with 41_008. -/
theorem room_release_gate (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1]
    (p : Mutation (Pool t_tv0)) (_w : t_tv1)
    (room : _root_.Object.ID) (pairs : BoundedNat (2^64)) :
    (room_release.aborts t_tv0 t_tv1 p _w room pairs = .NoAbort →
      allowed t_tv0 t_tv1 p.val = true) ∧
    (live.aborts t_tv0 p.val = .NoAbort → allowed t_tv0 t_tv1 p.val = false →
      room_release.aborts t_tv0 t_tv1 p _w room pairs = .Aborted roomNotAllowed) :=
  ⟨fun h => (room_release_noabort t_tv0 t_tv1 h).2.1, fun hl ha => room_release_refuses t_tv0 t_tv1 hl ha⟩

/-- R2 for `room_release`: a call that returns keeps `reserved_pairs` equal to the sum of the per-room reservations. -/
theorem room_release_keeps_sum (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1]
    (p : Mutation (Pool t_tv0)) (_w : t_tv1)
    (room : _root_.Object.ID) (pairs : BoundedNat (2^64))
    (h : room_release.aborts t_tv0 t_tv1 p _w room pairs = .NoAbort)
    (hinv : resInv t_tv0 p.val) :
    resInv t_tv0 (room_release t_tv0 t_tv1 p _w room pairs).val :=
  room_release_inv t_tv0 t_tv1 h hinv

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem room_release_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (_w : t_tv1) (room : _root_.Object.ID) (pairs : BoundedNat (2^64)) : essey_v4_pool_specs.Room.room_release_correct t_tv0 t_tv1 p _w room pairs :=
  by
  unfold essey_v4_pool_specs.Room.room_release_correct
  intro hna
  have h : room_release.aborts t_tv0 t_tv1 p _w room pairs = .NoAbort := by
    revert hna
    cases room_release.aborts t_tv0 t_tv1 p _w room pairs <;> simp
  obtain ⟨hl, _, hheld, hdeb⟩ := room_release_noabort t_tv0 t_tv1 h
  have hval := room_release_val t_tv0 t_tv1 h
  have ha := (room_release_noabort t_tv0 t_tv1 h).2.1
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Room.room_release_spec.ensures
  simp only [Bool.and_eq_true]
  rw [hval]
  cases h0 : BoundedNat.eq pairs (0 : BoundedNat (2^64))
  · obtain ⟨hc, hh, hr⟩ := debit_noabort t_tv0 p room pairs h0 (hdeb h0)
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simpa [room_reserved_eq] using hheld
    · simpa [mode] using live_mode t_tv0 p.val hl
    · simp [balance]
    · simp [faucet_balance]
    · simp [mode]
    · simp [reserved_pairs, _root_.Integer.from_u64, _root_.Integer.sub, BoundedNat.sub]
      exact Int.ofNat_sub hr
    · simp [room_reserved_eq, held_debited_same _ _ _ hc, _root_.Integer.from_u64, _root_.Integer.sub,
        BoundedNat.sub]
      exact Int.ofNat_sub hh
    · exact ha
    · exact ha
  · have hz : pairs.val = (0 : BoundedNat (2^64)).val := by simpa [BoundedNat.eq] using h0
    have hz' : pairs.val = 0 := hz.trans rfl
    simp only [↓reduceIte]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simpa [room_reserved_eq] using hheld
    · simpa [mode] using live_mode t_tv0 p.val hl
    · simp
    · simp
    · simp
    · simp [_root_.Integer.from_u64, _root_.Integer.sub, hz']
    · simp [_root_.Integer.from_u64, _root_.Integer.sub, hz']
    · exact ha
    · exact ha

end essey_v4_pool_specs.Room_Proofs
export essey_v4_pool_specs.Room_Proofs (room_release_correct)

