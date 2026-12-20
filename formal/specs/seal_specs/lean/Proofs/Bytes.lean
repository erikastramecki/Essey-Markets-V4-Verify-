import essey_v4.Seal_policy

/-! Byte facts the key-id proofs share: what `bcs::to_bytes` is for a `u256` and an `ID` in the generated model, how
long the fixed-width encodings are, and that each determines its value. -/
namespace Proofs.Bytes

/-- `bcs::to_bytes(&x)` for a `u256`: 32 little-endian bytes (`Generated/TyCodeInterp.lean`, arm `.u256`). -/
theorem bcs_u256 (x : BoundedNat (2^256)) :
    _root_.Bcs.to_bytes (U := _root_.TyCode) (BoundedNat (2^256)) x = bcsUIntLe 32 x.val := rfl

/-- `bcs::to_bytes(&id)` for an `ID`: its 32 address bytes, big-endian (arm `.object__ID`). -/
theorem bcs_id (m : _root_.Object.ID) :
    _root_.Bcs.to_bytes (U := _root_.TyCode) _root_.Object.ID m = bcsUIntBe 32 m.bytes.bytes.val := rfl

theorem le_length (w v : Nat) : (bcsUIntLe w v).length = w := by
  simp [bcsUIntLe]

theorem be_length (w v : Nat) : (bcsUIntBe w v).length = w := by
  simp [bcsUIntBe]

theorem be_eq_reverse (w v : Nat) : bcsUIntBe w v = (bcsUIntLe w v).reverse := by
  simp [bcsUIntBe, bcsUIntLe, List.map_reverse]

/-- The number a little-endian byte list writes. -/
def leVal : List (BoundedNat (2^8)) → Nat
  | [] => 0
  | b :: t => b.val + 256 * leVal t

theorem le_succ (w v : Nat) :
    bcsUIntLe (w + 1) v = ⟨v % 2^8, Nat.mod_lt _ (by decide)⟩ :: bcsUIntLe w (v / 256) := by
  unfold bcsUIntLe
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  apply BoundedNat.ext
  show v >>> (8 * (i + 1)) % 2^8 = (v / 256) >>> (8 * i) % 2^8
  rw [show 8 * (i + 1) = 8 + 8 * i by omega, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow v 8]

theorem leVal_le (w : Nat) : ∀ v : Nat, leVal (bcsUIntLe w v) = v % 256 ^ w := by
  induction w with
  | zero => intro v; simp [bcsUIntLe, leVal, Nat.mod_one]
  | succ w ih =>
    intro v
    rw [le_succ, leVal, ih]
    show v % 256 + 256 * (v / 256 % 256 ^ w) = v % 256 ^ (w + 1)
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ w) 256, Nat.mod_mul]

/-- Two values below `256^w` with the same `w` little-endian bytes are equal. -/
theorem le_inj (w a b : Nat) (ha : a < 256 ^ w) (hb : b < 256 ^ w) (h : bcsUIntLe w a = bcsUIntLe w b) : a = b := by
  have h' := congrArg leVal h
  rwa [leVal_le, leVal_le, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'

theorem be_inj (w a b : Nat) (ha : a < 256 ^ w) (hb : b < 256 ^ w) (h : bcsUIntBe w a = bcsUIntBe w b) : a = b := by
  rw [be_eq_reverse, be_eq_reverse] at h
  exact le_inj w a b ha hb (List.reverse_inj.mp h)

theorem u256_bytes_inj (x y : BoundedNat (2^256)) (h : bcsUIntLe 32 x.val = bcsUIntLe 32 y.val) : x = y :=
  BoundedNat.ext (le_inj 32 _ _ x.property y.property h)

theorem id_bytes_inj (m n : _root_.Object.ID)
    (h : bcsUIntBe 32 m.bytes.bytes.val = bcsUIntBe 32 n.bytes.bytes.val) : m = n := by
  have hv := be_inj 32 _ _ m.bytes.bytes.property n.bytes.bytes.property h
  cases m with
  | mk ma =>
    cases n with
    | mk na =>
      cases ma with
      | mk mb =>
        cases na with
        | mk nb =>
          have : mb = nb := BoundedNat.ext hv
          subst this
          rfl

end Proofs.Bytes
