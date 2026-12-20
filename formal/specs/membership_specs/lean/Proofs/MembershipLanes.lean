import essey_v4_membership.Membership
import Proofs.MembershipBase

/-! `input_lanes` (membership.move:320-337) is injective: two calls that give the same bytes were given the same
tag, context, horizon, epoch, issuer point and nonce. So a Groth16 check over the bytes is a check over exactly one
choice of the seven public lanes. -/

namespace Proofs.MembershipLanes

open essey_v4_membership.Membership Proofs.MembershipBase

/-- The number a little-endian byte string stands for. -/
def leVal : List (BoundedNat (2^8)) → Nat
  | [] => 0
  | b :: bs => b.val + 256 * leVal bs

theorem le_length (w v : Nat) : (bcsUIntLe w v).length = w := by
  unfold bcsUIntLe
  rw [List.length_map, List.length_range]

theorem le_succ (w v : Nat) :
    bcsUIntLe (w + 1) v = ⟨v % 2^8, Nat.mod_lt _ (by decide)⟩ :: bcsUIntLe w (v >>> 8) := by
  unfold bcsUIntLe
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  apply BoundedNat.ext
  show (v >>> (8 * (i + 1))) % 2^8 = (v >>> 8 >>> (8 * i)) % 2^8
  rw [← Nat.shiftRight_add, Nat.mul_succ, Nat.add_comm]

/-- The `w` little-endian bytes of `v` stand for `v` modulo `2^(8w)`. -/
theorem le_val : ∀ (w v : Nat), leVal (bcsUIntLe w v) = v % 2^(8 * w) := by
  intro w
  induction w with
  | zero =>
    intro v
    show 0 = v % 2^(8 * 0)
    rw [Nat.mul_zero, Nat.pow_zero, Nat.mod_one]
  | succ w ih =>
    intro v
    rw [le_succ]
    show v % 2^8 + 256 * leVal (bcsUIntLe w (v >>> 8)) = _
    rw [ih, Nat.shiftRight_eq_div_pow, Nat.mul_succ, Nat.add_comm (8 * w) 8, Nat.pow_add, Nat.mod_mul]

/-- The 32-byte serialization of a `u256` determines it. -/
theorem le32_injective (a b : BoundedNat (2^256)) (h : bcsUIntLe 32 a.val = bcsUIntLe 32 b.val) : a = b := by
  apply BoundedNat.ext
  have := congrArg leVal h
  rw [le_val, le_val, Nat.mod_eq_of_lt a.property, Nat.mod_eq_of_lt b.property] at this
  exact this

/-- `bcs::to_bytes` of a `u256` in the generated model: 32 little-endian bytes. -/
theorem to_bytes_u256 (x : BoundedNat (2^256)) :
    _root_.Bcs.to_bytes (U := _root_.TyCode) (BoundedNat (2^256)) x = bcsUIntLe 32 x.val := rfl

theorem widen_injective (a b : BoundedNat (2^64))
    (h : (BoundedNat.convert a : BoundedNat (2^256)) = BoundedNat.convert b) : a = b := by
  apply BoundedNat.ext
  have := congrArg (fun x : BoundedNat (2^256) => x.val) h
  rw [BoundedNat.convert_val_of_bound_le a (by decide), BoundedNat.convert_val_of_bound_le b (by decide)] at this
  exact this

/-- `input_lanes` written out: seven 32-byte little-endian words, in the order of membership.move:329-335. -/
theorem input_lanes_eq (tag context : BoundedNat (2^256)) (horizon epoch : BoundedNat (2^64))
    (ax ay nonce : BoundedNat (2^256)) :
    input_lanes tag context horizon epoch ax ay nonce =
      bcsUIntLe 32 tag.val ++ bcsUIntLe 32 context.val ++
        bcsUIntLe 32 (BoundedNat.convert horizon : BoundedNat (2^256)).val ++
        bcsUIntLe 32 (BoundedNat.convert epoch : BoundedNat (2^256)).val ++
        bcsUIntLe 32 ax.val ++ bcsUIntLe 32 ay.val ++ bcsUIntLe 32 nonce.val := rfl

/-- The lanes are 224 bytes. -/
theorem input_lanes_length (tag context : BoundedNat (2^256)) (horizon epoch : BoundedNat (2^64))
    (ax ay nonce : BoundedNat (2^256)) : (input_lanes tag context horizon epoch ax ay nonce).length = 224 := by
  rw [input_lanes_eq]
  simp only [List.length_append, le_length]

/-- Equal lanes come from equal arguments, for every value of every argument. -/
theorem input_lanes_injective (tag context : BoundedNat (2^256)) (horizon epoch : BoundedNat (2^64))
    (ax ay nonce tag' context' : BoundedNat (2^256)) (horizon' epoch' : BoundedNat (2^64))
    (ax' ay' nonce' : BoundedNat (2^256))
    (h : input_lanes tag context horizon epoch ax ay nonce = input_lanes tag' context' horizon' epoch' ax' ay' nonce') :
    tag = tag' ∧ context = context' ∧ horizon = horizon' ∧ epoch = epoch' ∧ ax = ax' ∧ ay = ay' ∧ nonce = nonce' := by
  rw [input_lanes_eq, input_lanes_eq] at h
  have len : ∀ a b : Nat, (bcsUIntLe 32 a).length = (bcsUIntLe 32 b).length := fun a b => by
    rw [le_length, le_length]
  obtain ⟨h, h7⟩ := List.append_inj' h (len _ _)
  obtain ⟨h, h6⟩ := List.append_inj' h (len _ _)
  obtain ⟨h, h5⟩ := List.append_inj' h (len _ _)
  obtain ⟨h, h4⟩ := List.append_inj' h (len _ _)
  obtain ⟨h, h3⟩ := List.append_inj' h (len _ _)
  obtain ⟨h1, h2⟩ := List.append_inj' h (len _ _)
  exact ⟨le32_injective _ _ h1, le32_injective _ _ h2, widen_injective _ _ (le32_injective _ _ h3),
    widen_injective _ _ (le32_injective _ _ h4), le32_injective _ _ h5, le32_injective _ _ h6,
    le32_injective _ _ h7⟩

end Proofs.MembershipLanes
