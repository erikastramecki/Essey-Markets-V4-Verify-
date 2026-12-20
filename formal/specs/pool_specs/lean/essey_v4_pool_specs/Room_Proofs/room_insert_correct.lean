-- sui-lean:proof-source v1
import essey_v4_pool_specs.Room
import Proofs.RoomGate

-- sui-lean:obligation-fingerprint v1 name=room_insert_correct sha256=624b365c92bd59a744d1ed059e8b451f953746b79938a322cba43dd30126e233
namespace essey_v4_pool_specs.Room_Proofs

open essey_v4_pool.Pool Proofs.RoomGate

/-- R1 for `room_insert` (`pool.move:561-579`): it returns only if `W` is on the allow list, and when the pool is live
for it and `W` is not on the list it aborts with 41_008. -/
theorem room_insert_gate (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1]
    (p : Mutation (Pool t_tv0)) (_w : t_tv1)
    (room : _root_.Object.ID) (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8))))
    (from_reserved : BoundedNat (2^64)) (world : World) :
    (room_insert.aborts t_tv0 t_tv1 p _w room leaves encs from_reserved world = .NoAbort →
      allowed t_tv0 t_tv1 p.val = true) ∧
    (live.aborts t_tv0 p.val = .NoAbort → allowed t_tv0 t_tv1 p.val = false →
      room_insert.aborts t_tv0 t_tv1 p _w room leaves encs from_reserved world = .Aborted roomNotAllowed) :=
  ⟨fun h => (room_insert_noabort t_tv0 t_tv1 h).2.1, fun hl ha => room_insert_refuses t_tv0 t_tv1 hl ha⟩

/-- R2 for `room_insert`: a call that returns keeps `reserved_pairs` equal to the sum of the per-room reservations. -/
theorem room_insert_keeps_sum (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1]
    (p : Mutation (Pool t_tv0)) (_w : t_tv1)
    (room : _root_.Object.ID) (leaves : List (BoundedNat (2^256))) (encs : List (List (BoundedNat (2^8))))
    (from_reserved : BoundedNat (2^64)) (world : World)
    (h : room_insert.aborts t_tv0 t_tv1 p _w room leaves encs from_reserved world = .NoAbort)
    (hinv : resInv t_tv0 p.val) :
    resInv t_tv0 (room_insert t_tv0 t_tv1 p _w room leaves encs from_reserved world).1.val :=
  room_insert_inv t_tv0 t_tv1 h hinv

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem room_insert_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (_w : t_tv1) (room : _root_.Object.ID) (leaves : (List (BoundedNat (2^256)))) (encs : (List (List (BoundedNat (2^8))))) (from_reserved : BoundedNat (2^64)) (world : World) : essey_v4_pool_specs.Room.room_insert_correct t_tv0 t_tv1 p _w room leaves encs from_reserved world :=
  by
  unfold essey_v4_pool_specs.Room.room_insert_correct
  intro hna
  have h : room_insert.aborts t_tv0 t_tv1 p _w room leaves encs from_reserved world = .NoAbort := by
    revert hna
    cases room_insert.aborts t_tv0 t_tv1 p _w room leaves encs from_reserved world <;> simp
  obtain ⟨hl, _, _, hheld, hpairs, hrp, _, hins, _⟩ := room_insert_noabort t_tv0 t_tv1 h
  have heff := room_insert_effect t_tv0 t_tv1 h
  obtain ⟨hgb, hgf, hgm, hgv, hgr, hgh, hgs, _, _⟩ := getters_of_noTree t_tv0 heff
  have hv : BoundedNat.eq p.val.version (2 : BoundedNat (2^16)) = true := insert_leaves_version t_tv0 _ _ _ _ hins
  have hle : from_reserved.val ≤ (held p.val.room_reserved room).val := (bn_le_iff _ _).mp hheld
  have ha := (room_insert_noabort t_tv0 t_tv1 h).2.1
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Room.room_insert_spec.ensures
  simp only [Bool.and_eq_true, next_index_world]
  obtain ⟨_, hcap⟩ := room_insert_capacity t_tv0 t_tv1 h
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp [room_reserved_eq, hheld, hpairs]
  · simpa [mode] using live_mode t_tv0 p.val hl
  · simpa [version] using hv
  · rw [hgb]; split <;> simp [balance]
  · rw [hgf]; split <;> simp [faucet_balance]
  · rw [hgm]; split <;> simp [mode]
  · rw [hgr]
    cases h0 : BoundedNat.eq from_reserved (0 : BoundedNat (2^64))
    · simp [reserved_pairs, _root_.Integer.from_u64, _root_.Integer.sub, BoundedNat.sub]
      exact Int.ofNat_sub hrp
    · have hz : from_reserved.val = (0 : BoundedNat (2^64)).val := by simpa [BoundedNat.eq] using h0
      have hz' : from_reserved.val = 0 := hz.trans rfl
      simp [reserved_pairs, _root_.Integer.from_u64, _root_.Integer.sub, hz']
  · rw [hgh]
    cases h0 : BoundedNat.eq from_reserved (0 : BoundedNat (2^64))
    · have hz : from_reserved.val ≠ 0 := by
        intro hz
        have h00 : (0 : BoundedNat (2^64)).val = 0 := rfl
        have : BoundedNat.eq from_reserved (0 : BoundedNat (2^64)) = true := by simp [BoundedNat.eq, hz, h00]
        rw [h0] at this
        cases this
      have hc := held_pos_contains p.val.room_reserved room (by omega)
      simp [room_reserved_eq, held_debited_same _ _ _ hc, _root_.Integer.from_u64, _root_.Integer.sub,
        BoundedNat.sub]
      exact Int.ofNat_sub hle
    · have hz : from_reserved.val = (0 : BoundedNat (2^64)).val := by simpa [BoundedNat.eq] using h0
      have hz' : from_reserved.val = 0 := hz.trans rfl
      simp [room_reserved_eq, _root_.Integer.from_u64, _root_.Integer.sub, hz']
  · simp only [_root_.Integer.from_u64, _root_.Integer.add, _root_.Integer.mul, _root_.Integer.sub,
      _root_.Integer.lte, reserved_pairs, heartbeat_reserve,
      decide_eq_true_eq]
    have h2 : (2 : BoundedNat (2^64)).val = 2 := rfl
    simp only [h2]
    show (_ : Int) ≤ _
    omega
  · exact ha
  · rw [room_allowed_eq]
    unfold allowed
    rw [room_insert_allow_list t_tv0 t_tv1 h]
    exact ha

end essey_v4_pool_specs.Room_Proofs
export essey_v4_pool_specs.Room_Proofs (room_insert_correct)

