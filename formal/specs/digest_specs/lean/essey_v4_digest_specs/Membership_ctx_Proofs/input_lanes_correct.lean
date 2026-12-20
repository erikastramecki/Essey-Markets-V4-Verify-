-- sui-lean:proof-source v1
import essey_v4_digest_specs.Membership_ctx

-- sui-lean:obligation-fingerprint v1 name=input_lanes_correct sha256=c95a2ef68362d2b09a05a14e341f38fbc9c5f687a0aaa3fdd95d857b37180a86
namespace essey_v4_digest_specs.Membership_ctx_Proofs

open essey_v4_digest_specs.Membership_ctx

/-- One word as bytes: what `bcs::to_bytes` gives for a `u256`. -/
noncomputable def word (x : BoundedNat (2^256)) : List (BoundedNat (2^8)) :=
  Bcs.to_bytes (U := TyCode) (BoundedNat (2^256)) x

/-- A word is the 32 little-endian bytes of the number. -/
theorem word_eq (x : BoundedNat (2^256)) : word x = bcsUIntLe 32 x.val := rfl

theorem word_length (x : BoundedNat (2^256)) : (word x).length = 32 := by
  rw [word_eq]
  simp [bcsUIntLe]

/-- The layout of `lanes_words`: tag, ctx, horizon_ms, epoch, issuerAx, issuerAy, nonce. -/
theorem lanes_words_eq (tag context : BoundedNat (2^256)) (horizon_ms epoch : BoundedNat (2^64)) (ax ay nonce : BoundedNat (2^256)) :
    lanes_words tag context horizon_ms epoch ax ay nonce =
      word tag ++ word context ++ word (BoundedNat.convert horizon_ms) ++ word (BoundedNat.convert epoch) ++
        word ax ++ word ay ++ word nonce := rfl

/-- `input_lanes` is the same seven appends as `lanes_words`. -/
theorem input_lanes_eq (tag context : BoundedNat (2^256)) (horizon_ms epoch : BoundedNat (2^64)) (ax ay nonce : BoundedNat (2^256)) :
    essey_v4_membership.Membership.input_lanes tag context horizon_ms epoch ax ay nonce =
      lanes_words tag context horizon_ms epoch ax ay nonce := rfl

theorem input_lanes_correct (tag : BoundedNat (2^256)) (context : BoundedNat (2^256)) (horizon_ms : BoundedNat (2^64)) (epoch : BoundedNat (2^64)) (ax : BoundedNat (2^256)) (ay : BoundedNat (2^256)) (nonce : BoundedNat (2^256)) : essey_v4_digest_specs.Membership_ctx.input_lanes_correct tag context horizon_ms epoch ax ay nonce := by
  unfold essey_v4_digest_specs.Membership_ctx.input_lanes_correct
  intro _
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold input_lanes_spec.ensures
  simp only [input_lanes_eq, lanes_words_eq, Bool.and_eq_true, beq_self_eq_true, true_and]
  apply (bn_eq_iff _ _).mpr
  simp [MoveVector.length]
  rfl

end essey_v4_digest_specs.Membership_ctx_Proofs
export essey_v4_digest_specs.Membership_ctx_Proofs (input_lanes_correct)
