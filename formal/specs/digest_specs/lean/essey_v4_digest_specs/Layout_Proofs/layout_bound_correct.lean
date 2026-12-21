-- sui-lean:proof-source v1
import essey_v4_digest_specs.Layout

-- sui-lean:obligation-fingerprint v1 name=layout_bound_correct sha256=c53a2b43227b0d03c0b9173437447522f8ac1c09586b52299e9927dd017bac5b
namespace essey_v4_digest_specs.Layout_Proofs

open essey_v4_digest_specs.Layout

/-- One public input as bytes: what `bcs::to_bytes` gives for a `u256`. -/
noncomputable def word (x : BoundedNat (2^256)) : List (BoundedNat (2^8)) :=
  Bcs.to_bytes (U := TyCode) (BoundedNat (2^256)) x

/-- A word is the 32 little-endian bytes of the number. -/
theorem word_eq (x : BoundedNat (2^256)) : word x = bcsUIntLe 32 x.val := rfl

theorem word_length (x : BoundedNat (2^256)) : (word x).length = 32 := by
  rw [word_eq]
  simp [bcsUIntLe]

/-- The layout of `eight_words`: the first eight words in order. -/
theorem eight_words_eq (a b c d e f g k : BoundedNat (2^256)) (rest : List (BoundedNat (2^256))) :
    eight_words (a :: b :: c :: d :: e :: f :: g :: k :: rest) =
      word a ++ word b ++ word c ++ word d ++ word e ++ word f ++ word g ++ word k := rfl

/-- The number a little-endian byte string spells. -/
def leVal : List (BoundedNat (2^8)) → Nat
  | [] => 0
  | b :: bs => b.val + 256 * leVal bs

theorem leVal_append_single (xs : List (BoundedNat (2^8))) (b : BoundedNat (2^8)) :
    leVal (xs ++ [b]) = leVal xs + 256 ^ xs.length * b.val := by
  induction xs with
  | nil => simp [leVal]
  | cons x xs ih =>
    show x.val + 256 * leVal (xs ++ [b]) = (x.val + 256 * leVal xs) + 256 ^ (xs.length + 1) * b.val
    have hp : (256 : Nat) ^ (xs.length + 1) = 256 * 256 ^ xs.length := Nat.pow_succ'
    rw [ih, Nat.mul_add, hp, Nat.add_assoc, Nat.mul_assoc]

theorem bcs_length (w v : Nat) : (bcsUIntLe w v).length = w := by
  simp [bcsUIntLe]

theorem bcs_succ (w v : Nat) :
    bcsUIntLe (w + 1) v = bcsUIntLe w v ++ [⟨(v >>> (8 * w)) % (2^8), Nat.mod_lt _ (by decide)⟩] := by
  simp [bcsUIntLe, List.range_succ]

/-- Reading the `w` bytes back gives the number mod `256^w`. -/
theorem leVal_bcs (w v : Nat) : leVal (bcsUIntLe w v) = v % 256 ^ w := by
  induction w with
  | zero => simp [bcsUIntLe, leVal, Nat.mod_one]
  | succ w ih =>
    rw [bcs_succ, leVal_append_single, ih, bcs_length]
    show v % 256 ^ w + 256 ^ w * ((v >>> (8 * w)) % 256) = v % 256 ^ (w + 1)
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul, show (2 : Nat) ^ 8 = 256 from rfl]
    exact Nat.mod_pow_succ.symm

/-- D6: a word determines its number, so the 32 bytes bind the public input. -/
theorem word_inj (x y : BoundedNat (2^256)) (h : word x = word y) : x = y := by
  apply BoundedNat.ext
  have hv := congrArg leVal h
  rw [word_eq, word_eq, leVal_bcs, leVal_bcs] at hv
  have hx : x.val < 256 ^ 32 := x.property
  have hy : y.val < 256 ^ 32 := y.property
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hv
  exact hv

theorem split_word (x y : BoundedNat (2^256)) (p q : List (BoundedNat (2^8)))
    (h : p ++ word x = q ++ word y) : p = q ∧ x = y := by
  have hl : (word x).length = (word y).length := by rw [word_length, word_length]
  obtain ⟨hp, hw⟩ := List.append_inj' h hl
  exact ⟨hp, word_inj x y hw⟩

/-- D6: equal layouts have equal words in all eight places. -/
theorem eight_words_inj (a b c d e f g k : BoundedNat (2^256)) (rest : List (BoundedNat (2^256)))
    (a2 b2 c2 d2 e2 f2 g2 k2 : BoundedNat (2^256)) (rest2 : List (BoundedNat (2^256)))
    (h : eight_words (a :: b :: c :: d :: e :: f :: g :: k :: rest) =
      eight_words (a2 :: b2 :: c2 :: d2 :: e2 :: f2 :: g2 :: k2 :: rest2)) :
    a = a2 ∧ b = b2 ∧ c = c2 ∧ d = d2 ∧ e = e2 ∧ f = f2 ∧ g = g2 ∧ k = k2 := by
  rw [eight_words_eq, eight_words_eq] at h
  obtain ⟨h, hk⟩ := split_word _ _ _ _ h
  obtain ⟨h, hg⟩ := split_word _ _ _ _ h
  obtain ⟨h, hf⟩ := split_word _ _ _ _ h
  obtain ⟨h, he⟩ := split_word _ _ _ _ h
  obtain ⟨h, hd⟩ := split_word _ _ _ _ h
  obtain ⟨h, hc⟩ := split_word _ _ _ _ h
  obtain ⟨h, hb⟩ := split_word _ _ _ _ h
  exact ⟨word_inj _ _ h, hb, hc, hd, he, hf, hg, hk⟩

/-- `eight_words` reads places 0 to 7 only; a missing place reads as the default word. -/
theorem eight_words_places (xs : List (BoundedNat (2^256))) :
    eight_words xs = eight_words [xs.getD 0 default, xs.getD 1 default, xs.getD 2 default, xs.getD 3 default,
      xs.getD 4 default, xs.getD 5 default, xs.getD 6 default, xs.getD 7 default] := rfl

theorem layout_bound_correct (xs : (List (BoundedNat (2^256)))) (ys : (List (BoundedNat (2^256)))) : essey_v4_digest_specs.Layout.layout_bound_correct xs ys := by
  unfold essey_v4_digest_specs.Layout.layout_bound_correct layout_bound_spec.requires
  intro hreq
  have h : eight_words xs = eight_words ys := eq_of_beq (hreq ▸ rfl)
  rw [eight_words_places xs, eight_words_places ys] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := eight_words_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold layout_bound_spec.ensures
  have e0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  have e1 : (1 : BoundedNat (2^64)).val = 1 := rfl
  have e2 : (2 : BoundedNat (2^64)).val = 2 := rfl
  have e3 : (3 : BoundedNat (2^64)).val = 3 := rfl
  have e4 : (4 : BoundedNat (2^64)).val = 4 := rfl
  have e5 : (5 : BoundedNat (2^64)).val = 5 := rfl
  have e6 : (6 : BoundedNat (2^64)).val = 6 := rfl
  have e7 : (7 : BoundedNat (2^64)).val = 7 := rfl
  simp only [MoveVector.borrow, e0, e1, e2, e3, e4, e5, e6, e7, h0, h1, h2, h3, h4, h5, h6, h7]
  simp [BoundedNat.eq]

end essey_v4_digest_specs.Layout_Proofs
export essey_v4_digest_specs.Layout_Proofs (layout_bound_correct)
