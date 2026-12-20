-- sui-lean:proof-source v1
import essey_v4_digest_specs.Membership_ctx

-- sui-lean:obligation-fingerprint v1 name=lanes_bound_correct sha256=f675f40be597933f8a846d6ab319bfcb4ec19a624cec3280f5495f3b70ab25de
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

/-- D6: a word determines its number, so the 32 bytes bind it. -/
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

theorem u64_word_inj (a b : BoundedNat (2^64))
    (h : (BoundedNat.convert a : BoundedNat (2^256)) = BoundedNat.convert b) : a = b := by
  apply BoundedNat.ext
  have ha := BoundedNat.convert_val_of_bound_le (bound_to := 2^256) a (by decide)
  have hb := BoundedNat.convert_val_of_bound_le (bound_to := 2^256) b (by decide)
  rw [← ha, ← hb, h]

/-- D6: equal layouts have equal lanes in all seven places. -/
theorem lanes_words_inj (tag context : BoundedNat (2^256)) (horizon_ms epoch : BoundedNat (2^64)) (ax ay nonce : BoundedNat (2^256))
    (tag2 context2 : BoundedNat (2^256)) (horizon_ms2 epoch2 : BoundedNat (2^64)) (ax2 ay2 nonce2 : BoundedNat (2^256))
    (h : lanes_words tag context horizon_ms epoch ax ay nonce =
      lanes_words tag2 context2 horizon_ms2 epoch2 ax2 ay2 nonce2) :
    tag = tag2 ∧ context = context2 ∧ horizon_ms = horizon_ms2 ∧ epoch = epoch2 ∧ ax = ax2 ∧ ay = ay2 ∧
      nonce = nonce2 := by
  rw [lanes_words_eq, lanes_words_eq] at h
  obtain ⟨h, h7⟩ := split_word _ _ _ _ h
  obtain ⟨h, h6⟩ := split_word _ _ _ _ h
  obtain ⟨h, h5⟩ := split_word _ _ _ _ h
  obtain ⟨h, h4⟩ := split_word _ _ _ _ h
  obtain ⟨h, h3⟩ := split_word _ _ _ _ h
  obtain ⟨h, h2⟩ := split_word _ _ _ _ h
  exact ⟨word_inj _ _ h, h2, u64_word_inj _ _ h3, u64_word_inj _ _ h4, h5, h6, h7⟩

theorem lanes_bound_correct (tag : BoundedNat (2^256)) (context : BoundedNat (2^256)) (horizon_ms : BoundedNat (2^64)) (epoch : BoundedNat (2^64)) (ax : BoundedNat (2^256)) (ay : BoundedNat (2^256)) (nonce : BoundedNat (2^256)) (tag2 : BoundedNat (2^256)) (context2 : BoundedNat (2^256)) (horizon_ms2 : BoundedNat (2^64)) (epoch2 : BoundedNat (2^64)) (ax2 : BoundedNat (2^256)) (ay2 : BoundedNat (2^256)) (nonce2 : BoundedNat (2^256)) : essey_v4_digest_specs.Membership_ctx.lanes_bound_correct tag context horizon_ms epoch ax ay nonce tag2 context2 horizon_ms2 epoch2 ax2 ay2 nonce2 := by
  unfold essey_v4_digest_specs.Membership_ctx.lanes_bound_correct lanes_bound_spec.requires
  intro hreq
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := lanes_words_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_of_beq (hreq ▸ rfl))
  subst h1 h2 h3 h4 h5 h6 h7
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold lanes_bound_spec.ensures
  simp [BoundedNat.eq]

end essey_v4_digest_specs.Membership_ctx_Proofs
export essey_v4_digest_specs.Membership_ctx_Proofs (lanes_bound_correct)
