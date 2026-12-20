-- sui-lean:proof-source v1
import essey_v4_pool_specs.Room
import Proofs.RoomGate

-- sui-lean:obligation-fingerprint v1 name=room_spend_correct sha256=7333d6be9a51b66bc87e0e7ac4ab4890948f4c9b5e37010661840bf2a35d393c
namespace essey_v4_pool_specs.Room_Proofs

open essey_v4_pool.Pool Proofs.RoomGate

/-- R1 for `room_spend` (`pool.move:518-534`): it returns only if `W` is on the allow list, and when the pool is live
for it and `W` is not on the list it aborts with 41_008. -/
theorem room_spend_gate (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1]
    (p : Mutation (Pool t_tv0)) (_w : t_tv1)
    (root n0 n1 : BoundedNat (2^256)) (leaves : List (BoundedNat (2^256)))
    (encs : List (List (BoundedNat (2^8)))) (world : World) :
    (room_spend.aborts t_tv0 t_tv1 p _w root n0 n1 leaves encs world = .NoAbort →
      allowed t_tv0 t_tv1 p.val = true) ∧
    (live.aborts t_tv0 p.val = .NoAbort → allowed t_tv0 t_tv1 p.val = false →
      room_spend.aborts t_tv0 t_tv1 p _w root n0 n1 leaves encs world = .Aborted roomNotAllowed) :=
  ⟨fun h => (room_spend_noabort t_tv0 t_tv1 h).2.1, fun hl ha => room_spend_refuses t_tv0 t_tv1 hl ha⟩

/-- R2 for `room_spend`: a call that returns keeps `reserved_pairs` equal to the sum of the per-room reservations. -/
theorem room_spend_keeps_sum (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1]
    (p : Mutation (Pool t_tv0)) (_w : t_tv1)
    (root n0 n1 : BoundedNat (2^256)) (leaves : List (BoundedNat (2^256)))
    (encs : List (List (BoundedNat (2^8)))) (world : World)
    (h : room_spend.aborts t_tv0 t_tv1 p _w root n0 n1 leaves encs world = .NoAbort)
    (hinv : resInv t_tv0 p.val) :
    resInv t_tv0 (room_spend t_tv0 t_tv1 p _w root n0 n1 leaves encs world).1.val :=
  room_spend_inv t_tv0 t_tv1 h hinv

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem room_spend_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (_w : t_tv1) (root : BoundedNat (2^256)) (n0 : BoundedNat (2^256)) (n1 : BoundedNat (2^256)) (leaves : (List (BoundedNat (2^256)))) (encs : (List (List (BoundedNat (2^8))))) (world : World) : essey_v4_pool_specs.Room.room_spend_correct t_tv0 t_tv1 p _w root n0 n1 leaves encs world :=
  by
  unfold essey_v4_pool_specs.Room.room_spend_correct
  intro hna
  have h : room_spend.aborts t_tv0 t_tv1 p _w root n0 n1 leaves encs world = .NoAbort := by
    revert hna
    cases room_spend.aborts t_tv0 t_tv1 p _w root n0 n1 leaves encs world <;> simp
  obtain ⟨hl, _, hok, _, hms, hins⟩ := room_spend_noabort t_tv0 t_tv1 h
  have heff := room_spend_effect t_tv0 t_tv1 h
  obtain ⟨hgb, hgf, hgm, hgv, hgr, hgh, hgs, _, _⟩ := getters_of_noTree t_tv0 heff
  obtain ⟨hne, hu0, hu1⟩ := mark_spent_checked t_tv0 p root n0 n1 world hms
  have hv := insert_leaves_version t_tv0 _ _ _ _ hins
  rw [mark_spent_val] at hv
  have ha := (room_spend_noabort t_tv0 t_tv1 h).2.1
  refine propext ⟨fun _ => rfl, fun _ => ?_⟩
  unfold essey_v4_pool_specs.Room.room_spend_spec.ensures
  simp only [Bool.and_eq_true, next_index_world]
  have hcap := room_spend_capacity t_tv0 t_tv1 h
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp [hgs, is_spent_spent]
  · simp [hu0, hu1]
  · exact hne
  · simpa [mode] using live_mode t_tv0 p.val hl
  · simpa [version] using hv
  · rw [hgb]
    simp [spent, balance, faucet_balance, mode, reserved_pairs]
  · rw [hgf]
    simp [spent, balance, faucet_balance, mode, reserved_pairs]
  · rw [hgm]
    simp [spent, balance, faucet_balance, mode, reserved_pairs]
  · rw [hgr]
    simp [spent, balance, faucet_balance, mode, reserved_pairs]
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
    rw [room_spend_allow_list t_tv0 t_tv1 h]
    exact ha

end essey_v4_pool_specs.Room_Proofs
export essey_v4_pool_specs.Room_Proofs (room_spend_correct)

