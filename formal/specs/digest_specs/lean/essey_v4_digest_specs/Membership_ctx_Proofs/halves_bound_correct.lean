-- sui-lean:proof-source v1
import essey_v4_digest_specs.Membership_ctx

-- sui-lean:obligation-fingerprint v1 name=halves_bound_correct sha256=c766124c6ca6b967ee76a6a269a1b678e5f05f6950e890bff571cc7f59a0aee2
namespace essey_v4_digest_specs.Membership_ctx_Proofs

open essey_v4_digest_specs.Membership_ctx

/-- The number a big-endian byte string spells, continuing from `acc`. -/
def beVal (acc : Nat) : List (BoundedNat (2^8)) → Nat
  | [] => acc
  | b :: bs => beVal (acc * 256 + b.val) bs

theorem beVal_ge : ∀ (l : List (BoundedNat (2^8))) (acc : Nat), acc ≤ beVal acc l := by
  intro l
  induction l with
  | nil =>
    intro acc
    exact Nat.le_refl _
  | cons b bs ih =>
    intro acc
    have := ih (acc * 256 + b.val)
    show acc ≤ beVal (acc * 256 + b.val) bs
    omega

theorem beVal_lt : ∀ (l : List (BoundedNat (2^8))) (acc k : Nat), acc < 256 ^ k →
    beVal acc l < 256 ^ (k + l.length) := by
  intro l
  induction l with
  | nil =>
    intro acc k h
    exact h
  | cons b bs ih =>
    intro acc k h
    have hb : b.val < 256 := b.property
    have hp : 256 ^ (k + 1) = 256 ^ k * 256 := Nat.pow_succ _ _
    have hstep : acc * 256 + b.val < 256 ^ (k + 1) := by omega
    have := ih (acc * 256 + b.val) (k + 1) hstep
    show beVal (acc * 256 + b.val) bs < 256 ^ (k + (bs.length + 1))
    rw [show k + (bs.length + 1) = k + 1 + bs.length by omega]
    exact this

/-- Two byte strings of one length that spell the same number are the same string. -/
theorem beVal_inj : ∀ (l1 l2 : List (BoundedNat (2^8))) (a1 a2 : Nat), l1.length = l2.length →
    beVal a1 l1 = beVal a2 l2 → a1 = a2 ∧ l1 = l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 a1 a2 hl h
    cases l2 with
    | nil => exact ⟨h, rfl⟩
    | cons _ _ => simp at hl
  | cons b bs ih =>
    intro l2 a1 a2 hl h
    cases l2 with
    | nil => simp at hl
    | cons c cs =>
      have hl' : bs.length = cs.length := by simpa using hl
      obtain ⟨hacc, htl⟩ := ih cs (a1 * 256 + b.val) (a2 * 256 + c.val) hl' h
      have hb : b.val < 256 := b.property
      have hc : c.val < 256 := c.property
      have hbc : b = c := BoundedNat.ext (by omega)
      exact ⟨by omega, by rw [hbc, htl]⟩

/-- The loop of `be16` reads `mid` big-endian onto `acc`. `mid` runs from the loop counter to `from + 16`, `pre`
is what the loop has passed and `post` is never read. -/
theorem be16_loop (from_ : BoundedNat (2^64)) (hfrom : from_.val + 16 < 2^64) :
    ∀ (mid pre post : List (BoundedNat (2^8))) (acc : BoundedNat (2^256)) (i : BoundedNat (2^64)),
      i.val = pre.length → pre.length + mid.length = from_.val + 16 → beVal acc.val mid < 2^256 →
      (essey_v4_membership.Membership.be16.while_0 acc i (pre ++ mid ++ post) from_).val = beVal acc.val mid := by
  have hend : (BoundedNat.add from_ (16 : BoundedNat (2^64))).val = from_.val + 16 := by
    show (from_.val + 16) % 2^64 = from_.val + 16
    exact Nat.mod_eq_of_lt hfrom
  intro mid
  induction mid with
  | nil =>
    intro pre post acc i hi hlen _
    have hlt : BoundedNat.lt i (BoundedNat.add from_ (16 : BoundedNat (2^64))) = false := by
      apply (bn_lt_eq_false_iff _ _).mpr
      simp at hlen
      omega
    rw [essey_v4_membership.Membership.be16.while_0]
    simp only [hlt, essey_v4_membership.Membership.be16.while_0.after, Bool.false_eq_true, ↓reduceIte]
    rfl
  | cons b bs ih =>
    intro pre post acc i hi hlen hfit
    have hlt : BoundedNat.lt i (BoundedNat.add from_ (16 : BoundedNat (2^64))) = true := by
      apply (bn_lt_iff _ _).mpr
      simp at hlen
      omega
    have hbv : b.val < 256 := b.property
    have hge := beVal_ge bs (acc.val * 256 + b.val)
    have hfit' : beVal (acc.val * 256 + b.val) bs < 2^256 := hfit
    have hborrow : MoveVector.borrow (BoundedNat (2^8)) (pre ++ b :: bs ++ post) i = b := by
      show (pre ++ b :: bs ++ post).getD i.val default = b
      rw [hi]
      simp
    have hacc : (BoundedNat.add (acc <<< (8 : BoundedNat (2^8))) (BoundedNat.convert b : BoundedNat (2^256))).val =
        acc.val * 256 + b.val := by
      have hc : (BoundedNat.convert b : BoundedNat (2^256)).val = b.val :=
        BoundedNat.convert_val_of_bound_le b (by decide)
      have hs : (acc <<< (8 : BoundedNat (2^8))).val = (acc.val * 256) % 2^256 := by
        rw [BoundedNat.shiftLeft_bounded_val]
        show (acc.val <<< 8) % 2^256 = (acc.val * 256) % 2^256
        rw [Nat.shiftLeft_eq]
      show ((acc <<< (8 : BoundedNat (2^8))).val + (BoundedNat.convert b : BoundedNat (2^256)).val) % 2^256 = acc.val * 256 + b.val
      rw [hs, hc, Nat.mod_eq_of_lt (a := acc.val * 256) (by omega), Nat.mod_eq_of_lt (by omega)]
    have hnext : (BoundedNat.add i (1 : BoundedNat (2^64))).val = (pre ++ [b]).length := by
      show (i.val + 1) % 2^64 = (pre ++ [b]).length
      simp at hlen
      rw [hi, Nat.mod_eq_of_lt (by omega)]
      simp
    have hsplit : pre ++ b :: bs ++ post = (pre ++ [b]) ++ bs ++ post := by simp
    have hlen' : (pre ++ [b]).length + bs.length = from_.val + 16 := by
      simp at hlen
      simp
      omega
    rw [essey_v4_membership.Membership.be16.while_0]
    simp only [hlt, hborrow, ↓reduceIte]
    rw [hsplit, ih (pre ++ [b]) post _ _ hnext hlen' (by rw [hacc]; exact hfit'), hacc]
    rfl

/-- `be16` at `from` is the big-endian number of the 16 bytes that start there. -/
theorem be16_val (pre mid post : List (BoundedNat (2^8))) (from_ : BoundedNat (2^64)) (hfrom : from_.val = pre.length)
    (hmid : mid.length = 16) (hfit : pre.length + 16 < 2^64) :
    (essey_v4_membership.Membership.be16 (pre ++ mid ++ post) from_).val = beVal 0 mid := by
  have h256 : beVal 0 mid < 2^256 := by
    have := beVal_lt mid 0 0 (by decide)
    rw [hmid] at this
    exact Nat.lt_of_lt_of_le this (by decide)
  exact be16_loop from_ (by omega) mid pre post (0 : BoundedNat (2^256)) from_ hfrom (by omega) h256

/-- `halves` of bytes whose length reads as 32: the low half is bytes 16 to 31 and the high half bytes 0 to 15,
both big-endian. -/
theorem halves_val (p q r : List (BoundedNat (2^8))) (hp : p.length = 16) (hq : q.length = 16)
    (hlen : BoundedNat.eq (MoveVector.length (BoundedNat (2^8)) (p ++ q ++ r)) (32 : BoundedNat (2^64)) = true) :
    (essey_v4_membership.Membership.halves (p ++ q ++ r)).1.val = beVal 0 q ∧ (essey_v4_membership.Membership.halves (p ++ q ++ r)).2.val = beVal 0 p := by
  have hh : essey_v4_membership.Membership.halves (p ++ q ++ r) =
      (essey_v4_membership.Membership.be16 (p ++ q ++ r) (16 : BoundedNat (2^64)), essey_v4_membership.Membership.be16 (p ++ q ++ r) (0 : BoundedNat (2^64))) := by
    unfold essey_v4_membership.Membership.halves
    simp only [hlen, ↓reduceIte]
  rw [hh]
  refine ⟨be16_val p q r (16 : BoundedNat (2^64)) (by rw [hp]; rfl) hq (by rw [hp]; decide), ?_⟩
  have := be16_val [] p (q ++ r) (0 : BoundedNat (2^64)) rfl hp (by decide)
  rw [show p ++ q ++ r = [] ++ p ++ (q ++ r) by simp]
  exact this

theorem halves_bound_correct (a : (List (BoundedNat (2^8)))) (b : (List (BoundedNat (2^8)))) : essey_v4_digest_specs.Membership_ctx.halves_bound_correct a b := by
  unfold essey_v4_digest_specs.Membership_ctx.halves_bound_correct
  intro hreq _
  have hreq' : halves_bound_spec.requires a b := hreq ▸ rfl
  have hq : (if BoundedNat.eq (MoveVector.length (BoundedNat (2^8)) a) (32 : BoundedNat (2^64)) = true
      then BoundedNat.eq (MoveVector.length (BoundedNat (2^8)) b) (32 : BoundedNat (2^64)) else false) = true := hreq'
  have hla : BoundedNat.eq (MoveVector.length (BoundedNat (2^8)) a) (32 : BoundedNat (2^64)) = true := by
    cases hc : BoundedNat.eq (MoveVector.length (BoundedNat (2^8)) a) (32 : BoundedNat (2^64))
    · rw [hc] at hq
      simp at hq
    · rfl
  have hlb : BoundedNat.eq (MoveVector.length (BoundedNat (2^8)) b) (32 : BoundedNat (2^64)) = true := by
    rw [hla] at hq
    exact hq
  have hga : 32 ≤ a.length := by
    have h1 : a.length % 2^64 = 32 := (bn_eq_iff _ _).mp hla
    have := Nat.mod_le a.length (2^64)
    omega
  have hgb : 32 ≤ b.length := by
    have h1 : b.length % 2^64 = 32 := (bn_eq_iff _ _).mp hlb
    have := Nat.mod_le b.length (2^64)
    omega
  clear hreq hreq' hq
  rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, _ | ⟨a12, _ | ⟨a13, _ | ⟨a14, _ | ⟨a15, _ | ⟨a16, _ | ⟨a17, _ | ⟨a18, _ | ⟨a19, _ | ⟨a20, _ | ⟨a21, _ | ⟨a22, _ | ⟨a23, _ | ⟨a24, _ | ⟨a25, _ | ⟨a26, _ | ⟨a27, _ | ⟨a28, _ | ⟨a29, _ | ⟨a30, _ | ⟨a31, ra⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hga; done)
  rcases b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15, _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23, _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31, rb⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hgb; done)
  have hav : (essey_v4_membership.Membership.halves (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: a16 :: a17 :: a18 :: a19 :: a20 :: a21 :: a22 :: a23 :: a24 :: a25 :: a26 :: a27 :: a28 :: a29 :: a30 :: a31 :: ra)).1.val = beVal 0 [a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31] ∧
      (essey_v4_membership.Membership.halves (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: a16 :: a17 :: a18 :: a19 :: a20 :: a21 :: a22 :: a23 :: a24 :: a25 :: a26 :: a27 :: a28 :: a29 :: a30 :: a31 :: ra)).2.val = beVal 0 [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15] :=
    halves_val [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15] [a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31] ra rfl rfl hla
  have hbv : (essey_v4_membership.Membership.halves (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 :: b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: rb)).1.val = beVal 0 [b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] ∧
      (essey_v4_membership.Membership.halves (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 :: b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: rb)).2.val = beVal 0 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] :=
    halves_val [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] [b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] rb rfl rfl hlb
  apply propext
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  unfold halves_bound_spec.ensures
  generalize essey_v4_membership.Membership.halves (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: a16 :: a17 :: a18 :: a19 :: a20 :: a21 :: a22 :: a23 :: a24 :: a25 :: a26 :: a27 :: a28 :: a29 :: a30 :: a31 :: ra) = pa at hav ⊢
  generalize essey_v4_membership.Membership.halves (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 :: b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: rb) = pb at hbv ⊢
  obtain ⟨a_lo, a_hi⟩ := pa
  obtain ⟨b_lo, b_hi⟩ := pb
  obtain ⟨ha_lo, ha_hi⟩ := hav
  obtain ⟨hb_lo, hb_hi⟩ := hbv
  simp only at ha_lo ha_hi hb_lo hb_hi
  cases c1 : BoundedNat.neq a_lo b_lo
  case true => simp [c1]
  cases c2 : BoundedNat.neq a_hi b_hi
  case true => simp [c1, c2]
  have e_lo : a_lo.val = b_lo.val := (bn_neq_eq_false_iff _ _).mp c1
  have e_hi : a_hi.val = b_hi.val := (bn_neq_eq_false_iff _ _).mp c2
  rw [ha_lo, hb_lo] at e_lo
  rw [ha_hi, hb_hi] at e_hi
  obtain ⟨_, hl⟩ := beVal_inj _ _ 0 0 (by rfl) e_lo
  obtain ⟨_, hh⟩ := beVal_inj _ _ 0 0 (by rfl) e_hi
  simp only [List.cons.injEq, and_true] at hl hh
  obtain ⟨g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31⟩ := hl
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15⟩ := hh
  subst g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29 g30 g31
  have e0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  have e1 : (1 : BoundedNat (2^64)).val = 1 := rfl
  have e2 : (2 : BoundedNat (2^64)).val = 2 := rfl
  have e3 : (3 : BoundedNat (2^64)).val = 3 := rfl
  have e4 : (4 : BoundedNat (2^64)).val = 4 := rfl
  have e5 : (5 : BoundedNat (2^64)).val = 5 := rfl
  have e6 : (6 : BoundedNat (2^64)).val = 6 := rfl
  have e7 : (7 : BoundedNat (2^64)).val = 7 := rfl
  have e8 : (8 : BoundedNat (2^64)).val = 8 := rfl
  have e9 : (9 : BoundedNat (2^64)).val = 9 := rfl
  have e10 : (10 : BoundedNat (2^64)).val = 10 := rfl
  have e11 : (11 : BoundedNat (2^64)).val = 11 := rfl
  have e12 : (12 : BoundedNat (2^64)).val = 12 := rfl
  have e13 : (13 : BoundedNat (2^64)).val = 13 := rfl
  have e14 : (14 : BoundedNat (2^64)).val = 14 := rfl
  have e15 : (15 : BoundedNat (2^64)).val = 15 := rfl
  have e16 : (16 : BoundedNat (2^64)).val = 16 := rfl
  have e17 : (17 : BoundedNat (2^64)).val = 17 := rfl
  have e18 : (18 : BoundedNat (2^64)).val = 18 := rfl
  have e19 : (19 : BoundedNat (2^64)).val = 19 := rfl
  have e20 : (20 : BoundedNat (2^64)).val = 20 := rfl
  have e21 : (21 : BoundedNat (2^64)).val = 21 := rfl
  have e22 : (22 : BoundedNat (2^64)).val = 22 := rfl
  have e23 : (23 : BoundedNat (2^64)).val = 23 := rfl
  have e24 : (24 : BoundedNat (2^64)).val = 24 := rfl
  have e25 : (25 : BoundedNat (2^64)).val = 25 := rfl
  have e26 : (26 : BoundedNat (2^64)).val = 26 := rfl
  have e27 : (27 : BoundedNat (2^64)).val = 27 := rfl
  have e28 : (28 : BoundedNat (2^64)).val = 28 := rfl
  have e29 : (29 : BoundedNat (2^64)).val = 29 := rfl
  have e30 : (30 : BoundedNat (2^64)).val = 30 := rfl
  have e31 : (31 : BoundedNat (2^64)).val = 31 := rfl
  simp only [c1, c2, same_32, MoveVector.borrow, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31]
  simp [BoundedNat.eq]

end essey_v4_digest_specs.Membership_ctx_Proofs
export essey_v4_digest_specs.Membership_ctx_Proofs (halves_bound_correct)
