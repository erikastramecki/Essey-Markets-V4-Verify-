import Proofs.GlueField

/-! The range templates the cuts rest on, over `Fp`: circomlib 2.0.5 `Num2Bits(n)`
(`bitify.circom:25-39`), `LessThan(n)` (`comparators.circom:89-99`) and Essey's `DivRem(nb)`
(`circuits/v3/lib/divrem.circom:12-59`). GLUE.md §3 width note and §9.5, ARG-GLUE-2-SIX.md §2 L0 row `Num2Bits`. -/
namespace Proofs.GlueBits

open Proofs.GlueField

def bitsVal (c : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => bitsVal c n + (c n).toNat * 2 ^ n

/-- `lc1`, the sum `Σ out[i]·2^i` the template pins to `in` (`bitify.circom:31-38`). -/
def sumF (b : Nat → Fp) : Nat → Fp
  | 0 => 0
  | n + 1 => sumF b n + b n * ofN (2 ^ n)

def Num2BitsC (n : Nat) (x : Fp) (b : Nat → Fp) : Prop :=
  (∀ i, i < n → b i * (b i - 1) = 0) ∧ sumF b n = x

theorem bitsVal_lt (c : Nat → Bool) : ∀ n, bitsVal c n < 2 ^ n
  | 0 => by simp [bitsVal]
  | n + 1 => by
    have := bitsVal_lt c n
    have : (c n).toNat ≤ 1 := by cases c n <;> simp
    have : (c n).toNat * 2 ^ n ≤ 2 ^ n := by
      calc _ ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ ‹_›
        _ = _ := Nat.one_mul _
    simp only [bitsVal, Nat.pow_succ]; omega

theorem bitsVal_inj (c c' : Nat → Bool) : ∀ n, bitsVal c n = bitsVal c' n → ∀ i, i < n → c i = c' i
  | 0 => fun _ i hi => absurd hi (Nat.not_lt_zero _)
  | n + 1 => fun h i hi => by
    simp only [bitsVal] at h
    have l := bitsVal_lt c n
    have l' := bitsVal_lt c' n
    have top : c n = c' n := by
      cases hc : c n <;> cases hc' : c' n <;>
        simp only [hc, hc', Bool.toNat_true, Bool.toNat_false, Nat.one_mul, Nat.zero_mul, Nat.add_zero] at h <;>
        first | rfl | omega
    rw [top] at h
    by_cases hin : i = n
    · subst hin; exact top
    · exact bitsVal_inj c c' n (by omega) i (by omega)

theorem bool_of_pin (hf : Fermat) {v : Fp} (h : v * (v - 1) = 0) : v = 0 ∨ v = 1 := by
  by_cases hv : v = 0
  · exact .inl hv
  · exact .inr (by have := cancel hf hv (h.trans (by grind) : v * (v - 1) = v * 0); grind)

theorem one_ne_zero' : (1 : Fp) ≠ 0 := by decide

def bitsOf (b : Nat → Fp) (i : Nat) : Bool := if b i = 0 then false else true

theorem bitsOf_cast (hf : Fermat) {b : Nat → Fp} {i : Nat} (h : b i * (b i - 1) = 0) : b i = ofN (bitsOf b i).toNat := by
  unfold bitsOf
  rcases bool_of_pin hf h with h0 | h1
  · rw [if_pos h0, h0]; rfl
  · rw [if_neg (by rw [h1]; exact one_ne_zero'), h1]; rfl

theorem sumF_cast (hf : Fermat) {n : Nat} {b : Nat → Fp} (h : ∀ i, i < n → b i * (b i - 1) = 0) :
    sumF b n = ofN (bitsVal (bitsOf b) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumF, bitsVal]
    rw [ih (fun i hi => h i (by omega)), ofN_add, ofN_mul, ← bitsOf_cast hf (h n (by omega))]

/-- A `Num2Bits(n)` input is the cast of a natural number below `2^n`, given by its bits. -/
theorem num2bits_sound (hf : Fermat) {n : Nat} {x : Fp} {b : Nat → Fp} (h : Num2BitsC n x b) :
    x = ofN (bitsVal (bitsOf b) n) ∧ ∀ i, i < n → b i = ofN (bitsOf b i).toNat :=
  ⟨h.2 ▸ sumF_cast hf h.1, fun i hi => bitsOf_cast hf (h.1 i hi)⟩

theorem num2bits_nat (hf : Fermat) {n : Nat} {x : Fp} {b : Nat → Fp} (h : Num2BitsC n x b) : ∃ X : Nat, X < 2 ^ n ∧ x = ofN X :=
  ⟨_, bitsVal_lt _ n, (num2bits_sound hf h).1⟩

theorem pow_lt_bn254 {n : Nat} (hn : n ≤ 253) : 2 ^ n < bn254 :=
  Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hn) (by decide)

/-- L0 row `Num2Bits(n)`: for `n ≤ 253` the bits are a function of the input (`2^253 < p`). -/
theorem num2bits_det (hf : Fermat) {n : Nat} (hn : n ≤ 253) {x : Fp} {b b' : Nat → Fp} (h : Num2BitsC n x b)
    (h' : Num2BitsC n x b') : ∀ i, i < n → b i = b' i := by
  have ⟨hx, hb⟩ := num2bits_sound hf h
  have ⟨hx', hb'⟩ := num2bits_sound hf h'
  have hp := pow_lt_bn254 hn
  have heq := (ofN_eq_iff (Nat.lt_trans (bitsVal_lt _ n) hp) (Nat.lt_trans (bitsVal_lt _ n) hp)).mp
    (hx.symm.trans hx')
  intro i hi
  rw [hb i hi, hb' i hi, bitsVal_inj _ _ n heq i hi]

/-- `comparators.circom:93-98`: `Num2Bits(n+1)` of `in[0] + 2^n - in[1]`, `out = 1 - bit n`. -/
def LessThanC (n : Nat) (a b out : Fp) (bits : Nat → Fp) : Prop :=
  Num2BitsC (n + 1) (a + ofN (2 ^ n) - b) bits ∧ out = 1 - bits n

theorem lessThan_det (hf : Fermat) {n : Nat} (hn : n + 1 ≤ 253) {a b out out' : Fp} {bits bits' : Nat → Fp}
    (h : LessThanC n a b out bits) (h' : LessThanC n a b out' bits') : out = out' := by
  rw [h.2, h'.2, num2bits_det hf hn h.1 h'.1 n (by omega)]

theorem top_bit (c : Nat → Bool) (n : Nat) : c n = true ↔ 2 ^ n ≤ bitsVal c (n + 1) := by
  have := bitsVal_lt c n
  simp only [bitsVal]
  cases c n <;> simp <;> omega

/-- For `a, b < 2^n` (both ranged), `out = 1` exactly when `a < b`. -/
theorem lessThan_sound (hf : Fermat) {n : Nat} (hn : n + 1 ≤ 253) {a b : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    {out : Fp} {bits : Nat → Fp} (h : LessThanC n (ofN a) (ofN b) out bits) (h1 : out = 1) : a < b := by
  have ⟨hx, hbits⟩ := num2bits_sound hf h.1
  have hp := pow_lt_bn254 hn
  have hp' : 2 ^ n < bn254 := Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega)) (Nat.le_of_lt hp)
  have hcast : ofN a + ofN (2 ^ n) - ofN b = ofN (a + 2 ^ n - b) := by
    have : a + 2 ^ n - b + b = a + 2 ^ n := by omega
    have e := congrArg ofN this
    simp only [ofN_add] at e
    grind
  rw [hcast] at hx
  have hN : a + 2 ^ n - b = bitsVal (bitsOf bits) (n + 1) :=
    (ofN_eq_iff (by rw [Nat.pow_succ] at hp; omega) (Nat.lt_trans (bitsVal_lt _ _) hp)).mp hx
  have hbit : bits n = 0 := by rw [h.2] at h1; grind
  have hfalse : bitsOf bits n = false := by unfold bitsOf; rw [if_pos hbit]
  have hle : ¬ 2 ^ n ≤ bitsVal (bitsOf bits) (n + 1) := fun hle => by
    have := (top_bit _ n).mpr hle
    rw [hfalse] at this
    exact Bool.false_ne_true this
  omega

structure DivRemW where
  nzInv : Fp
  nzOut : Fp
  bq : Nat → Fp
  br : Nat → Fp
  bd : Nat → Fp
  ltOut : Fp
  ltBits : Nat → Fp

/-- `divrem.circom:20-35` (the `nb = 64` branch; `nb = 80` and `96` repeat it at their width, :36-58). -/
def DivRemC (nb : Nat) (num den q r : Fp) (w : DivRemW) : Prop :=
  (w.nzOut = -den * w.nzInv + 1 ∧ den * w.nzOut = 0) ∧ w.nzOut = 0 ∧
  num = q * den + r ∧
  Num2BitsC nb q w.bq ∧ Num2BitsC nb r w.br ∧ Num2BitsC nb den w.bd ∧
  LessThanC nb r den w.ltOut w.ltBits ∧ w.ltOut = 1

/-- **DivRem uniqueness** (GLUE.md §9.5, R3): for `nb ≤ 96` two witnesses with the same `num` and `den` have the same
`q` and `r`, and they are the natural quotient and remainder (`q·den + r < 2^192 < p`, divrem.circom:7-9). -/
theorem divrem_unique (hf : Fermat) {nb : Nat} (hnb : nb ≤ 96) {num den q r q' r' : Fp} {w w' : DivRemW}
    (h : DivRemC nb num den q r w) (h' : DivRemC nb num den q' r' w') : q = q' ∧ r = r' := by
  obtain ⟨-, -, hnum, hq, hr, hd, hlt, hlt1⟩ := h
  obtain ⟨-, -, hnum', hq', hr', hd', hlt', hlt1'⟩ := h'
  obtain ⟨Q, lQ, rfl⟩ := num2bits_nat hf hq
  obtain ⟨R, lR, rfl⟩ := num2bits_nat hf hr
  obtain ⟨D, lD, rfl⟩ := num2bits_nat hf hd
  obtain ⟨Q', lQ', rfl⟩ := num2bits_nat hf hq'
  obtain ⟨R', lR', rfl⟩ := num2bits_nat hf hr'
  obtain ⟨D', lD', hDD⟩ := num2bits_nat hf hd'
  have p96 : 2 ^ nb ≤ 2 ^ 96 := Nat.pow_le_pow_right (by decide) hnb
  have pb : (2 : Nat) ^ 96 < bn254 := by decide
  have : D = D' := (ofN_eq_iff (by omega) (by omega)).mp hDD
  subst this
  have rD := lessThan_sound hf (by omega) lR lD hlt hlt1
  have rD' := lessThan_sound hf (by omega) lR' lD hlt' hlt1'
  have m1 : Q * D < 2 ^ 96 * 2 ^ 96 := Nat.mul_lt_mul'' (by omega) (by omega)
  have m2 : Q' * D < 2 ^ 96 * 2 ^ 96 := Nat.mul_lt_mul'' (by omega) (by omega)
  have big : (2 : Nat) ^ 96 * 2 ^ 96 + 2 ^ 96 < bn254 := by decide
  have hN : Q * D + R = Q' * D + R' := by
    apply (ofN_eq_iff (by omega) (by omega)).mp
    rw [ofN_add, ofN_mul, ofN_add, ofN_mul, ← hnum, ← hnum']
  have hD0 : 0 < D := by omega
  have key : ∀ {a b : Nat}, b < D → a = (a * D + b) / D := fun hb => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD0, Nat.div_eq_of_lt hb, Nat.zero_add]
  have hQQ : Q = Q' := (key (a := Q) rD).trans (hN ▸ (key (a := Q') rD').symm)
  subst hQQ
  have hRR : R = R' := by omega
  subst hRR
  exact ⟨rfl, rfl⟩

end Proofs.GlueBits
