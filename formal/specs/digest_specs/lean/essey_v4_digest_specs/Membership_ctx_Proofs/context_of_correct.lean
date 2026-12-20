-- sui-lean:proof-source v1
import essey_v4_digest_specs.Membership_ctx

-- sui-lean:obligation-fingerprint v1 name=context_of_correct sha256=28f3152c96e612a1857ee1f5021e78cdc3574c4c37d9886ae8a6a8421601c88c
namespace essey_v4_digest_specs.Membership_ctx_Proofs

open essey_v4_digest_specs.Membership_ctx

/-- `DOM_MCTX` has no getter. The constant the deployed builder uses and the literal of the helper are the same
number. -/
theorem mctx_tag : essey_v4_membership.Membership.large_uint_u256_1871440201759651492984 = large_uint_u256_1871440201759651492984 := by
  apply BoundedNat.ext
  rw [essey_v4_membership.Membership.large_uint_u256_1871440201759651492984_val, large_uint_u256_1871440201759651492984_val]

theorem dom_mctx_deployed : (essey_v4_membership.Membership.large_uint_u256_1871440201759651492984).val = essey_v4_digest_specs.Tags.dom_mctx.val := by
  rw [essey_v4_digest_specs.Tags.dom_mctx, essey_v4_membership.Membership.large_uint_u256_1871440201759651492984_val, essey_v4_digest_specs.Tags.large_uint_u256_1871440201759651492984_val]

theorem context_input_eq (domain room_lo room_hi bind_lo bind_hi : BoundedNat (2^256)) :
    context_input domain room_lo room_hi bind_lo bind_hi = [
      essey_v4_membership.Membership.large_uint_u256_1871440201759651492984, domain, room_lo, room_hi, bind_lo, bind_hi] := by
  rw [mctx_tag]
  rfl

/-- The hash input of `membership::context_of`: the tag, the domain, the two halves of the room id's 32 bytes and
the two halves of the binding. -/
theorem context_of_eq (domain : BoundedNat (2^256)) (room : Object.ID) (bind : List (BoundedNat (2^8))) :
    essey_v4_membership.Membership.context_of domain room bind = Poseidon.poseidon_bn254 (context_input domain
        (essey_v4_membership.Membership.halves (Object.id_to_bytes room)).1 (essey_v4_membership.Membership.halves (Object.id_to_bytes room)).2
        (essey_v4_membership.Membership.halves bind).1 (essey_v4_membership.Membership.halves bind).2) := by
  rw [context_input_eq]
  rfl

/-- The 32 bytes of a room id, most significant first: byte `k` from the end is `v / 256^k % 256`. -/
theorem id_bytes_eq (v : Nat) (p : v < 2^256) :
    Object.id_to_bytes ⟨⟨⟨v, p⟩⟩⟩ = [
      ⟨v / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256
      / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 % 256, Nat.mod_lt _ (by
      decide)⟩, ⟨v / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 /
      256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 % 256, Nat.mod_lt _ (by
      decide)⟩, ⟨v / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 /
      256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 % 256, Nat.mod_lt _ (by decide)⟩,
      ⟨v / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256
      / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 % 256, Nat.mod_lt _ (by decide)⟩, ⟨v / 256 / 256 /
      256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 /
      256 / 256 / 256 / 256 / 256 / 256 / 256 % 256, Nat.mod_lt _ (by decide)⟩, ⟨v / 256 / 256 / 256 / 256 / 256 /
      256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 /
      256 / 256 / 256 % 256, Nat.mod_lt _ (by decide)⟩, ⟨v / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 /
      256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 % 256,
      Nat.mod_lt _ (by decide)⟩, ⟨v / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 /
      256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 % 256, Nat.mod_lt _ (by decide)⟩, ⟨v / 256 /
      256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 /
      256 / 256 / 256 / 256 % 256, Nat.mod_lt _ (by decide)⟩, ⟨v / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 /
      256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 % 256, Nat.mod_lt _ (by
      decide)⟩, ⟨v / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 /
      256 / 256 / 256 / 256 / 256 % 256, Nat.mod_lt _ (by decide)⟩, ⟨v / 256 / 256 / 256 / 256 / 256 / 256 / 256 /
      256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 % 256, Nat.mod_lt _ (by decide)⟩,
      ⟨v / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256
      / 256 % 256, Nat.mod_lt _ (by decide)⟩, ⟨v / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 /
      256 / 256 / 256 / 256 / 256 / 256 / 256 % 256, Nat.mod_lt _ (by decide)⟩, ⟨v / 256 / 256 / 256 / 256 / 256 /
      256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 % 256, Nat.mod_lt _ (by decide)⟩, ⟨v /
      256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 % 256,
      Nat.mod_lt _ (by decide)⟩, ⟨v / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 /
      256 / 256 % 256, Nat.mod_lt _ (by decide)⟩, ⟨v / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 /
      256 / 256 / 256 / 256 % 256, Nat.mod_lt _ (by decide)⟩, ⟨v / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 /
      256 / 256 / 256 / 256 / 256 % 256, Nat.mod_lt _ (by decide)⟩, ⟨v / 256 / 256 / 256 / 256 / 256 / 256 / 256 /
      256 / 256 / 256 / 256 / 256 % 256, Nat.mod_lt _ (by decide)⟩, ⟨v / 256 / 256 / 256 / 256 / 256 / 256 / 256 /
      256 / 256 / 256 / 256 % 256, Nat.mod_lt _ (by decide)⟩, ⟨v / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 /
      256 / 256 % 256, Nat.mod_lt _ (by decide)⟩, ⟨v / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 % 256,
      Nat.mod_lt _ (by decide)⟩, ⟨v / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 % 256, Nat.mod_lt _ (by
      decide)⟩, ⟨v / 256 / 256 / 256 / 256 / 256 / 256 / 256 % 256, Nat.mod_lt _ (by decide)⟩, ⟨v / 256 / 256 / 256
      / 256 / 256 / 256 % 256, Nat.mod_lt _ (by decide)⟩, ⟨v / 256 / 256 / 256 / 256 / 256 % 256, Nat.mod_lt _ (by
      decide)⟩, ⟨v / 256 / 256 / 256 / 256 % 256, Nat.mod_lt _ (by decide)⟩, ⟨v / 256 / 256 / 256 % 256, Nat.mod_lt
      _ (by decide)⟩, ⟨v / 256 / 256 % 256, Nat.mod_lt _ (by decide)⟩, ⟨v / 256 % 256, Nat.mod_lt _ (by decide)⟩, ⟨v
      % 256, Nat.mod_lt _ (by decide)⟩] := rfl

theorem digit_step (x y : Nat) (h1 : x % 256 = y % 256) (h2 : x / 256 = y / 256) : x = y := by omega

/-- D3 for the room: two room ids with the same 32 bytes are the same id. This is a fact about the model of
`object::id_to_bytes`, which `context_of` calls as `room.to_bytes()`. -/
theorem room_bytes_inj (r1 r2 : Object.ID) (h : Object.id_to_bytes r1 = Object.id_to_bytes r2) : r1 = r2 := by
  obtain ⟨⟨⟨v1, p1⟩⟩⟩ := r1
  obtain ⟨⟨⟨v2, p2⟩⟩⟩ := r2
  rw [id_bytes_eq, id_bytes_eq] at h
  simp only [List.cons.injEq, BoundedNat.mk.injEq, and_true] at h
  obtain ⟨h31, h30, h29, h28, h27, h26, h25, h24, h23, h22, h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0⟩ := h
  have z1 : v1 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 = 0 := by omega
  have z2 : v2 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 / 256 = 0 := by omega
  have hv : v1 = v2 := by
    apply digit_step _ _ h0
    apply digit_step _ _ h1
    apply digit_step _ _ h2
    apply digit_step _ _ h3
    apply digit_step _ _ h4
    apply digit_step _ _ h5
    apply digit_step _ _ h6
    apply digit_step _ _ h7
    apply digit_step _ _ h8
    apply digit_step _ _ h9
    apply digit_step _ _ h10
    apply digit_step _ _ h11
    apply digit_step _ _ h12
    apply digit_step _ _ h13
    apply digit_step _ _ h14
    apply digit_step _ _ h15
    apply digit_step _ _ h16
    apply digit_step _ _ h17
    apply digit_step _ _ h18
    apply digit_step _ _ h19
    apply digit_step _ _ h20
    apply digit_step _ _ h21
    apply digit_step _ _ h22
    apply digit_step _ _ h23
    apply digit_step _ _ h24
    apply digit_step _ _ h25
    apply digit_step _ _ h26
    apply digit_step _ _ h27
    apply digit_step _ _ h28
    apply digit_step _ _ h29
    apply digit_step _ _ h30
    apply digit_step _ _ h31
    rw [z1, z2]
  subst hv
  rfl

theorem context_of_correct (domain : BoundedNat (2^256)) (room : _root_.Object.ID) (bind : (List (BoundedNat (2^8)))) : essey_v4_digest_specs.Membership_ctx.context_of_correct domain room bind := by
  unfold essey_v4_digest_specs.Membership_ctx.context_of_correct
  intro hna
  have hlen : BoundedNat.eq (MoveVector.length (BoundedNat (2^8)) bind) (32 : BoundedNat (2^64)) = true := by
    cases hc : BoundedNat.eq (MoveVector.length (BoundedNat (2^8)) bind) (32 : BoundedNat (2^64))
    · exfalso
      apply hna
      have hb : essey_v4_membership.Membership.halves.aborts bind =
          Abort.AbortResult.Aborted ({ code := essey_v4_membership.Membership.large_uint_u64_41111 : Abort.AbortCode }) := by
        unfold essey_v4_membership.Membership.halves.aborts
        simp only [hc]
        rfl
      unfold essey_v4_membership.Membership.context_of.aborts
      cases hr : essey_v4_membership.Membership.halves.aborts (Object.id_to_bytes room) <;> simp [hr, hb]
    · rfl
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold context_of_spec.ensures
  rw [context_of_eq]
  dsimp only
  generalize essey_v4_membership.Membership.halves (Object.id_to_bytes room) = room_halves
  generalize essey_v4_membership.Membership.halves bind = bind_halves
  obtain ⟨room_lo, room_hi⟩ := room_halves
  obtain ⟨bind_lo, bind_hi⟩ := bind_halves
  simp only [context_input_eq, Bool.and_eq_true]
  exact ⟨⟨⟨hlen, (bn_eq_iff _ _).mpr rfl⟩, rfl⟩, (bn_eq_iff _ _).mpr dom_mctx_deployed⟩

end essey_v4_digest_specs.Membership_ctx_Proofs
export essey_v4_digest_specs.Membership_ctx_Proofs (context_of_correct)
