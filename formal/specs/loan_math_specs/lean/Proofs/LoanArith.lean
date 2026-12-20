/-! A7: a reference model of the loan arithmetic the V4 circuit proves, independent of the circuit and of the SDK.

Each `structure` below is one circom template read line by line: every `Num2Bits(n)` is a bound `x < 2^n`, every
comparator a comparison of its ranged operands, and every `===` an equation in the BN254 scalar field (`FEq`). Each
`def` beside it is the arithmetic on natural numbers the template is meant to compute. The `_sound` theorems prove
that a satisfying assignment has exactly the reference outputs, which includes that no product or sum wraps in the
field; the `_complete` theorems prove that every in-range input has a satisfying assignment. For the seizure block
"in range" includes a seize target under 2^64: a larger target has no assignment (`seizure_priced_needs_target`).

Templates: `Interest` (`circuits/v3/lib/interest.circom:20-92`), `DivRem` (`circuits/v3/lib/divrem.circom:12-59`),
`FeeFlat`, arithmetic part (`circuits/v3/lib/fee_flat.circom:37-72`), `ValueAt`, `CollFor`, `OverLine`, `Min184`
(`circuits/v3/lib/value.circom:44-126`, `:135-219`, `:224-254`, `:259-272`), `DeadlineEarly`, `RateSumLe`
(`circuits/v4/lib/health_parts.circom:54-73`, `:76-95`), and the seizure block of
`circuits/v4/loan_action/loan_action.circom:702-730`. Nothing here imports the generated Move model. -/
namespace Proofs.LoanArith

set_option maxRecDepth 4096

/-- The BN254 scalar field modulus. -/
def fieldP : Nat := 21888242871839275222246405745257275088548364400416034343698204186575808495617

/-- `a === b` between two field expressions, each written as the natural number its expression tree evaluates to
before reduction. -/
def FEq (a b : Nat) : Prop := a % fieldP = b % fieldP

/-- An equation in the field is an equation of natural numbers when neither side reaches the modulus. -/
theorem feq_exact {a b : Nat} (h : FEq a b) (ha : a < fieldP) (hb : b < fieldP) : a = b := by
  unfold FEq at h
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact h

theorem feq_refl (a : Nat) : FEq a a := rfl

theorem div_mod_unique {num den q r : Nat} (h : num = q * den + r) (hr : r < den) :
    q = num / den ∧ r = num % den := by
  subst h
  have hd : 0 < den := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt hr]
    rfl
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

theorem pow10_pos (e : Nat) : 0 < 10 ^ e := Nat.pow_pos (by decide)

theorem pow10_le {a b : Nat} (h : a ≤ b) : 10 ^ a ≤ 10 ^ b := Nat.pow_le_pow_right (by decide) h

/-! ## DivRem -/

/-- `DivRem(nb)` (`divrem.circom:12-59`): `num === q·den + r` with `den ≠ 0`, the three of `q`, `r`, `den` in `nb`
bits and `r < den`. `nb` is 64, 80 or 96 (`:13`). -/
structure DivRem (nb num den q r : Nat) : Prop where
  nz : den ≠ 0
  eq : FEq num (q * den + r)
  qB : q < 2 ^ nb
  rB : r < 2 ^ nb
  dB : den < 2 ^ nb
  lt : r < den

theorem divrem_no_wrap {nb den q r : Nat} (hnb : nb ≤ 96) (hq : q < 2 ^ nb) (hr : r < 2 ^ nb) (hd : den < 2 ^ nb) :
    q * den + r < fieldP := by
  have hp : 2 ^ nb ≤ 2 ^ 96 := Nat.pow_le_pow_right (by decide) hnb
  have h1 : q * den ≤ 2 ^ 96 * 2 ^ 96 := Nat.mul_le_mul (by omega) (by omega)
  have c : 2 ^ 96 * 2 ^ 96 + 2 ^ 96 < fieldP := by decide
  omega

/-- A satisfied `DivRem` is the division with remainder on natural numbers, when its numerator does not wrap. -/
theorem DivRem.exact {nb num den q r : Nat} (h : DivRem nb num den q r) (hnb : nb ≤ 96) (hnum : num < fieldP) :
    q = num / den ∧ r = num % den :=
  div_mod_unique (feq_exact h.eq hnum (divrem_no_wrap hnb h.qB h.rB h.dB)) h.lt

/-- Every division whose quotient, remainder and divisor fit `nb` bits satisfies `DivRem`. -/
theorem DivRem.of_div {nb num den : Nat} (hd0 : den ≠ 0) (hd : den < 2 ^ nb) (hq : num / den < 2 ^ nb) :
    DivRem nb num den (num / den) (num % den) where
  nz := hd0
  eq := by
    have : num = num / den * den + num % den := by
      rw [Nat.mul_comm]
      exact (Nat.div_add_mod num den).symm
    unfold FEq
    rw [← this]
  qB := hq
  rB := Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hd0)) hd
  dB := hd
  lt := Nat.mod_lt _ (Nat.pos_of_ne_zero hd0)

/-! ## Interest (`interest.circom`) -/

/-- Whole seconds of a term in milliseconds (`interest.circom:9`). -/
def termS (term_ms : Nat) : Nat := term_ms / 1000

/-- `ceil(principal · rate_bps · term_s / (10000 · 31536000))` (`interest.circom:8`). -/
def interest (principal rate_bps term_ms : Nat) : Nat :=
  (principal * rate_bps * termS term_ms + 315360000000 - 1) / 315360000000

/-- `owed = principal + interest` (`interest.circom:8`). -/
def owed (principal rate_bps term_ms : Nat) : Nat := principal + interest principal rate_bps term_ms

/-- `Interest()` (`interest.circom:20-92`). Lines: `pb` :31-32, `rb` :34-35, `rle` :36-42, `tb` :44-45, `maxT`
:46-52, `termSBits` :61-62, `d1` :54-68 (its three ranges are :55-60), `term_s_eq` :69, `d2` :71-87, `owed_eq` :89,
`ob` :90-91. -/
structure Interest (principal rate_bps term_ms q_term r_term q_intr r_intr owedOut term_s : Nat) : Prop where
  pb : principal < 2 ^ 64
  rb : rate_bps < 2 ^ 14
  rle : rate_bps ≤ 10000
  tb : term_ms < 2 ^ 64
  maxT : term_ms ≤ 7776000000
  termSBits : q_term < 2 ^ 23
  d1 : DivRem 64 term_ms 1000 q_term r_term
  term_s_eq : term_s = q_term
  d2 : DivRem 96 (principal * rate_bps * term_s + 315360000000 - 1) 315360000000 q_intr r_intr
  owed_eq : FEq owedOut (principal + q_intr)
  ob : owedOut < 2 ^ 64

/-- No overflow in the field: the interest numerator of in-range inputs stays under the modulus. -/
theorem interest_no_wrap {principal rate_bps term_s : Nat} (hp : principal < 2 ^ 64) (hr : rate_bps < 2 ^ 14)
    (ht : term_s < 2 ^ 23) : principal * rate_bps * term_s + 315360000000 - 1 < fieldP := by
  have h1 : principal * rate_bps ≤ 2 ^ 64 * 2 ^ 14 := Nat.mul_le_mul (by omega) (by omega)
  have h2 : principal * rate_bps * term_s ≤ 2 ^ 64 * 2 ^ 14 * 2 ^ 23 := Nat.mul_le_mul h1 (by omega)
  have c : 2 ^ 64 * 2 ^ 14 * 2 ^ 23 + 315360000000 < fieldP := by decide
  omega

/-- Soundness: a satisfied `Interest` outputs the reference term and debt, and nothing else. -/
theorem interest_sound {principal rate_bps term_ms q_term r_term q_intr r_intr owedOut term_s : Nat}
    (h : Interest principal rate_bps term_ms q_term r_term q_intr r_intr owedOut term_s) :
    term_s = termS term_ms ∧ q_intr = interest principal rate_bps term_ms ∧
      owedOut = owed principal rate_bps term_ms := by
  have hP : (2 : Nat) ^ 64 < fieldP := by decide
  have hts : term_s = term_ms / 1000 := by
    rw [h.term_s_eq]
    exact (h.d1.exact (by decide) (Nat.lt_trans h.tb hP)).1
  have hq := (h.d2.exact (Nat.le_refl 96)
    (interest_no_wrap h.pb h.rb (by rw [h.term_s_eq]; exact h.termSBits))).1
  have hqi : q_intr = interest principal rate_bps term_ms := by
    rw [hq, hts]
    rfl
  refine ⟨hts, hqi, ?_⟩
  have hqb := h.d2.qB
  have c : 2 ^ 64 + 2 ^ 96 < fieldP := by decide
  have ho := feq_exact h.owed_eq (Nat.lt_trans h.ob hP) (by have := h.pb; omega)
  rw [ho, hqi]
  rfl

/-- Completeness: every principal under 2^64 with a rate of at most 10000 bps and a term of at most 90 days has a
satisfying assignment, provided the debt fits 64 bits (`interest.circom:10-11`). -/
theorem interest_complete {principal rate_bps term_ms : Nat} (hp : principal < 2 ^ 64) (hr : rate_bps ≤ 10000)
    (ht : term_ms ≤ 7776000000) (ho : owed principal rate_bps term_ms < 2 ^ 64) :
    Interest principal rate_bps term_ms (term_ms / 1000) (term_ms % 1000)
      ((principal * rate_bps * (term_ms / 1000) + 315360000000 - 1) / 315360000000)
      ((principal * rate_bps * (term_ms / 1000) + 315360000000 - 1) % 315360000000)
      (owed principal rate_bps term_ms) (term_ms / 1000) where
  pb := hp
  rb := by omega
  rle := hr
  tb := by omega
  maxT := ht
  termSBits := by omega
  d1 := DivRem.of_div (by decide) (by decide) (by omega)
  term_s_eq := rfl
  d2 := DivRem.of_div (by decide) (by decide) (by
    have : interest principal rate_bps term_ms < 2 ^ 64 := by
      unfold owed at ho
      omega
    unfold interest termS at this
    omega)
  owed_eq := feq_refl _
  ob := ho

/-- The debt is never under the principal. -/
theorem owed_ge (principal rate_bps term_ms : Nat) : principal ≤ owed principal rate_bps term_ms :=
  Nat.le_add_right _ _

/-- The interest is the ceiling: the least `i` with `i · 315360000000 ≥ principal · rate_bps · term_s`. -/
theorem interest_ceil (principal rate_bps term_ms : Nat) :
    principal * rate_bps * termS term_ms ≤ interest principal rate_bps term_ms * 315360000000 ∧
      interest principal rate_bps term_ms * 315360000000 < principal * rate_bps * termS term_ms + 315360000000 := by
  unfold interest
  have h := Nat.div_add_mod (principal * rate_bps * termS term_ms + 315360000000 - 1) 315360000000
  have h2 := Nat.mod_lt (principal * rate_bps * termS term_ms + 315360000000 - 1)
    (show 0 < 315360000000 by decide)
  omega

/-- The interest is monotone in the principal, the rate and the term. -/
theorem interest_mono {p p' r r' t t' : Nat} (hp : p ≤ p') (hr : r ≤ r') (ht : t ≤ t') :
    interest p r t ≤ interest p' r' t' := by
  unfold interest termS
  have h1 : p * r * (t / 1000) ≤ p' * r' * (t' / 1000) :=
    Nat.mul_le_mul (Nat.mul_le_mul hp hr) (Nat.div_le_div_right ht)
  exact Nat.div_le_div_right (by omega)

/-- The debt is monotone in the principal, the rate and the term. -/
theorem owed_mono {p p' r r' t t' : Nat} (hp : p ≤ p') (hr : r ≤ r') (ht : t ≤ t') : owed p r t ≤ owed p' r' t' :=
  Nat.add_le_add hp (interest_mono hp hr ht)

/-- A zero rate, or a term under one second, owes exactly the principal. -/
theorem owed_no_interest (principal rate_bps term_ms : Nat) (h : rate_bps = 0 ∨ term_ms < 1000) :
    owed principal rate_bps term_ms = principal := by
  unfold owed interest termS
  rcases h with h | h
  · rw [h]
    simp
  · rw [Nat.div_eq_of_lt h]
    simp

/-! ## Flat fee (`fee_flat.circom`) -/

/-- `fee = on · (fee_bps == 0 ? 0 : fee_min)` (`fee_flat.circom:10`). -/
def flatFee (on fee_bps fee_min : Nat) : Nat := if on = 1 ∧ fee_bps ≠ 0 then fee_min else 0

/-- `live = on · (1 − IsZero(fee_bps))` (`fee_flat.circom:58-60`) for a Boolean `on`. -/
def feeLive (on fee_bps : Nat) : Nat := if on = 1 ∧ fee_bps ≠ 0 then 1 else 0

/-- The arithmetic part of `FeeFlat()` (`fee_flat.circom:37-72`). Lines: `onBool` :37, `baseR` :41-42, `minR`
:43-44, `maxR` :45-46, `bpsLe` :47-55 against `MAX_FEE_BPS() = 1000` (`domains.circom:211-213`), `liveEq` :57-60,
`fee_eq` :61, `feeScaledR` :63 and :65-66, `rateCapR` :64 and :67-68, `feeCap` :69-72. `feeCanon`: a signal is a
field element. -/
structure FeeFlat (on base fee_bps fee_min fee_max fee : Nat) : Prop where
  onBool : on = 0 ∨ on = 1
  baseR : base < 2 ^ 64
  minR : fee_min < 2 ^ 64
  maxR : fee_max < 2 ^ 64
  bpsLe : fee_bps ≤ 1000
  liveEq : FEq (feeLive on fee_bps * fee_max) (feeLive on fee_bps * fee_min)
  feeCanon : fee < fieldP
  fee_eq : FEq fee (feeLive on fee_bps * fee_min)
  feeScaledR : fee * 10000 % fieldP < 2 ^ 78
  rateCapR : base * 1000 % fieldP < 2 ^ 78
  feeCap : fee * 10000 % fieldP ≤ base * 1000 % fieldP

theorem feeLive_le (on fee_bps : Nat) : feeLive on fee_bps ≤ 1 := by
  unfold feeLive
  split <;> omega

/-- Soundness: the fee is the flat fee; a live fee needs `fee_min = fee_max`; and the fee is at most the cap
`base · MAX_FEE_BPS / 10000`, a tenth of the base. -/
theorem feeFlat_sound {on base fee_bps fee_min fee_max fee : Nat} (h : FeeFlat on base fee_bps fee_min fee_max fee) :
    fee = flatFee on fee_bps fee_min ∧ (on = 1 → fee_bps ≠ 0 → fee_max = fee_min) ∧
      fee * 10000 ≤ base * 1000 ∧ fee * 10 ≤ base := by
  have hP : (2 : Nat) ^ 64 < fieldP := by decide
  have hl := feeLive_le on fee_bps
  have hmin := h.minR
  have hmax := h.maxR
  have hb := h.baseR
  have e1 : feeLive on fee_bps * fee_min ≤ 1 * fee_min := Nat.mul_le_mul_right _ hl
  have e2 : feeLive on fee_bps * fee_max ≤ 1 * fee_max := Nat.mul_le_mul_right _ hl
  have hfee : fee = feeLive on fee_bps * fee_min := feq_exact h.fee_eq h.feeCanon (by omega)
  have hfl : fee = flatFee on fee_bps fee_min := by
    rw [hfee]
    unfold feeLive flatFee
    split <;> simp
  have hfb : fee < 2 ^ 64 := by omega
  have n1 : fee * 10000 < fieldP :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hfb)) (by decide)
  have n2 : base * 1000 < fieldP :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hb)) (by decide)
  have hcap : fee * 10000 ≤ base * 1000 := by
    have := h.feeCap
    rw [Nat.mod_eq_of_lt n1, Nat.mod_eq_of_lt n2] at this
    exact this
  refine ⟨hfl, ?_, hcap, by omega⟩
  intro ho hb0
  have hlive : feeLive on fee_bps = 1 := by
    unfold feeLive
    rw [if_pos ⟨ho, hb0⟩]
  have := feq_exact h.liveEq (by omega) (by omega)
  rw [hlive] at this
  omega

/-- Completeness: a Boolean `on`, 64-bit amounts, a rate of at most 1000 bps, `fee_min = fee_max` when live and a
base of at least ten flat fees satisfy `FeeFlat`. -/
theorem feeFlat_complete {on base fee_bps fee_min fee_max : Nat} (ho : on = 0 ∨ on = 1) (hb : base < 2 ^ 64)
    (hmin : fee_min < 2 ^ 64) (hmax : fee_max < 2 ^ 64) (hbps : fee_bps ≤ 1000)
    (hlive : on = 1 → fee_bps ≠ 0 → fee_max = fee_min) (hcap : flatFee on fee_bps fee_min * 10 ≤ base) :
    FeeFlat on base fee_bps fee_min fee_max (flatFee on fee_bps fee_min) := by
  have hP : (2 : Nat) ^ 64 < fieldP := by decide
  have hfl : flatFee on fee_bps fee_min ≤ fee_min := by
    unfold flatFee
    split <;> omega
  have hfe : flatFee on fee_bps fee_min = feeLive on fee_bps * fee_min := by
    unfold feeLive flatFee
    split <;> simp
  have n1 : flatFee on fee_bps fee_min * 10000 < fieldP :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_of_le_of_lt hfl hmin))) (by decide)
  have n2 : base * 1000 < fieldP :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hb)) (by decide)
  exact {
    onBool := ho
    baseR := hb
    minR := hmin
    maxR := hmax
    bpsLe := hbps
    liveEq := by
      by_cases hc : on = 1 ∧ fee_bps ≠ 0
      · rw [hlive hc.1 hc.2]
        exact feq_refl _
      · unfold feeLive
        rw [if_neg hc]
        simp
        exact feq_refl _
    feeCanon := by omega
    fee_eq := by rw [hfe]; exact feq_refl _
    feeScaledR := by rw [Nat.mod_eq_of_lt n1]; omega
    rateCapR := by rw [Nat.mod_eq_of_lt n2]; omega
    feeCap := by rw [Nat.mod_eq_of_lt n1, Nat.mod_eq_of_lt n2]; omega }

/-- The fee never exceeds the cap, whatever the configuration: `fee ≤ base · MAX_FEE_BPS / 10000`. -/
theorem fee_le_cap {on base fee_bps fee_min fee_max fee : Nat} (h : FeeFlat on base fee_bps fee_min fee_max fee) :
    fee ≤ base * 1000 / 10000 := by
  have := (feeFlat_sound h).2.2.1
  omega

/-! ## Collateral value (`value.circom`, `ValueAt`) -/

/-- `floor(amount · price · 10^l_dec / 10^(c_dec + expo))` (`value.circom:36`). -/
def valueAt (amount price c_dec l_dec expo : Nat) : Nat :=
  amount * price * 10 ^ l_dec / 10 ^ (c_dec + expo)

/-- `ValueAt()` (`value.circom:44-126`), with `Pow10` (`:8-31`) read as the power it selects. Lines: `leC`, `leL`,
`leE` :54-74 (their 5-bit ranges included), `amtB` :98-99, `pxB` :100-101, `qB` :105-106, `qDownB` :107-109 on the
arm `c_dec + expo > l_dec` (`up` is :89-91), `denUpB` :111-113 on the other arm, `rB` :115-116, `denB` :117-118,
`rLt` :119-122, `eq` :102-103 and :124, `v_eq` :125. The sum bound `c_dec + expo ≤ 36` (:76-85) follows from `leC`
and `leE`. -/
structure ValueAt (amount price c_dec l_dec expo q r v : Nat) : Prop where
  leC : c_dec ≤ 18
  leL : l_dec ≤ 18
  leE : expo ≤ 18
  amtB : amount < 2 ^ 64
  pxB : price < 2 ^ 64
  qB : q < 2 ^ 188
  qDownB : (if c_dec + expo ≤ l_dec then 0 else q) < 2 ^ 128
  denUpB : (if c_dec + expo ≤ l_dec then 10 ^ (c_dec + expo) else 0) < 2 ^ 60
  rB : r < 2 ^ 120
  denB : 10 ^ (c_dec + expo) < 2 ^ 120
  rLt : r < 10 ^ (c_dec + expo)
  eq : FEq (amount * price * 10 ^ l_dec) (q * 10 ^ (c_dec + expo) + r)
  v_eq : v = q

/-- No overflow in the field: the value numerator of 64-bit amounts and prices is under 2^188. -/
theorem value_num_lt {amount price l_dec : Nat} (ha : amount < 2 ^ 64) (hp : price < 2 ^ 64) (hl : l_dec ≤ 18) :
    amount * price * 10 ^ l_dec < 2 ^ 188 := by
  have h1 : amount * price ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : amount * price * 10 ^ l_dec ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) * 10 ^ 18 :=
    Nat.mul_le_mul h1 (pow10_le hl)
  have c : (2 ^ 64 - 1) * (2 ^ 64 - 1) * 10 ^ 18 < 2 ^ 188 := by decide
  exact Nat.lt_of_le_of_lt h2 c

theorem value_rhs_lt {c_dec l_dec expo q r : Nat} (hq : q < 2 ^ 188)
    (hqd : (if c_dec + expo ≤ l_dec then 0 else q) < 2 ^ 128)
    (hdu : (if c_dec + expo ≤ l_dec then 10 ^ (c_dec + expo) else 0) < 2 ^ 60) (hr : r < 2 ^ 120)
    (hd : 10 ^ (c_dec + expo) < 2 ^ 120) : q * 10 ^ (c_dec + expo) + r < fieldP := by
  by_cases hup : c_dec + expo ≤ l_dec
  · rw [if_pos hup] at hdu
    have h1 : q * 10 ^ (c_dec + expo) ≤ 2 ^ 188 * 2 ^ 60 := Nat.mul_le_mul (by omega) (by omega)
    have c : 2 ^ 188 * 2 ^ 60 + 2 ^ 120 < fieldP := by decide
    omega
  · rw [if_neg hup] at hqd
    have h1 : q * 10 ^ (c_dec + expo) ≤ 2 ^ 128 * 2 ^ 120 := Nat.mul_le_mul (by omega) (by omega)
    have c : 2 ^ 128 * 2 ^ 120 + 2 ^ 120 < fieldP := by decide
    omega

/-- Soundness: a satisfied `ValueAt` outputs the reference value, with the remainder of that one division. -/
theorem valueAt_sound {amount price c_dec l_dec expo q r v : Nat} (h : ValueAt amount price c_dec l_dec expo q r v) :
    v = valueAt amount price c_dec l_dec expo ∧ r = amount * price * 10 ^ l_dec % 10 ^ (c_dec + expo) := by
  have c : (2 : Nat) ^ 188 < fieldP := by decide
  have hn := value_num_lt h.amtB h.pxB h.leL
  have he := feq_exact h.eq (Nat.lt_trans hn c) (value_rhs_lt h.qB h.qDownB h.denUpB h.rB h.denB)
  obtain ⟨hq, hr⟩ := div_mod_unique he h.rLt
  exact ⟨by rw [h.v_eq, hq]; rfl, hr⟩

/-- Completeness: every 64-bit amount and price with decimals and exponent of at most 18 has a satisfying
assignment. -/
theorem valueAt_complete {amount price c_dec l_dec expo : Nat} (ha : amount < 2 ^ 64) (hp : price < 2 ^ 64)
    (hc : c_dec ≤ 18) (hl : l_dec ≤ 18) (he : expo ≤ 18) :
    ValueAt amount price c_dec l_dec expo (valueAt amount price c_dec l_dec expo)
      (amount * price * 10 ^ l_dec % 10 ^ (c_dec + expo)) (valueAt amount price c_dec l_dec expo) := by
  have hn := value_num_lt ha hp hl
  have hpos := pow10_pos (c_dec + expo)
  have hd36 : 10 ^ (c_dec + expo) ≤ 10 ^ 36 := pow10_le (by omega)
  have c36 : 10 ^ 36 < 2 ^ 120 := by decide
  have hq : valueAt amount price c_dec l_dec expo < 2 ^ 188 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn
  exact {
    leC := hc
    leL := hl
    leE := he
    amtB := ha
    pxB := hp
    qB := hq
    qDownB := by
      by_cases hup : c_dec + expo ≤ l_dec
      · rw [if_pos hup]
        decide
      · rw [if_neg hup]
        unfold valueAt
        apply (Nat.div_lt_iff_lt_mul hpos).mpr
        have h1 : amount * price ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
        have h2 : amount * price * 10 ^ l_dec ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) * 10 ^ l_dec :=
          Nat.mul_le_mul_right _ h1
        have h3 : (2 ^ 64 - 1) * (2 ^ 64 - 1) * 10 ^ l_dec < 2 ^ 128 * 10 ^ l_dec :=
          Nat.mul_lt_mul_of_pos_right (by decide) (pow10_pos l_dec)
        have h4 : 2 ^ 128 * 10 ^ l_dec ≤ 2 ^ 128 * 10 ^ (c_dec + expo) :=
          Nat.mul_le_mul_left _ (pow10_le (by omega))
        omega
    denUpB := by
      by_cases hup : c_dec + expo ≤ l_dec
      · rw [if_pos hup]
        have : 10 ^ (c_dec + expo) ≤ 10 ^ 18 := pow10_le (by omega)
        have c18 : 10 ^ 18 < 2 ^ 60 := by decide
        omega
      · rw [if_neg hup]
        decide
    rB := by
      have := Nat.mod_lt (amount * price * 10 ^ l_dec) hpos
      omega
    denB := by omega
    rLt := Nat.mod_lt _ hpos
    eq := by
      have : amount * price * 10 ^ l_dec =
          valueAt amount price c_dec l_dec expo * 10 ^ (c_dec + expo)
            + amount * price * 10 ^ l_dec % 10 ^ (c_dec + expo) := by
        unfold valueAt
        rw [Nat.mul_comm (amount * price * 10 ^ l_dec / 10 ^ (c_dec + expo))]
        exact (Nat.div_add_mod _ _).symm
      unfold FEq
      rw [← this]
    v_eq := rfl }

/-- The value of 64-bit inputs is under 2^188 (`value.circom:38`). -/
theorem valueAt_lt {amount price c_dec l_dec expo : Nat} (ha : amount < 2 ^ 64) (hp : price < 2 ^ 64)
    (hl : l_dec ≤ 18) : valueAt amount price c_dec l_dec expo < 2 ^ 188 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (value_num_lt ha hp hl)

/-- The value is monotone in the amount and in the price. -/
theorem valueAt_mono {a a' p p' : Nat} (c_dec l_dec expo : Nat) (ha : a ≤ a') (hp : p ≤ p') :
    valueAt a p c_dec l_dec expo ≤ valueAt a' p' c_dec l_dec expo :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hp))

/-! ## Collateral for a value (`value.circom`, `CollFor`) -/

/-- The numerator shift: `c_dec + expo − l_dec` on the arm `l_dec ≤ c_dec + expo`, else 0 (`value.circom:183`). -/
def upShift (c_dec l_dec expo : Nat) : Nat := if l_dec ≤ c_dec + expo then c_dec + expo - l_dec else 0

/-- The denominator shift: `l_dec − (c_dec + expo)` on the other arm, else 0 (`value.circom:184`). -/
def downShift (c_dec l_dec expo : Nat) : Nat := if l_dec ≤ c_dec + expo then 0 else l_dec - (c_dec + expo)

/-- `floor(value · 10^upShift / (price · 10^downShift))` (`value.circom:128`, `:206-207`, `:217`). -/
def collFor (value price c_dec l_dec expo : Nat) : Nat :=
  value * 10 ^ upShift c_dec l_dec expo / (price * 10 ^ downShift c_dec l_dec expo)

/-- `CollFor()` (`value.circom:135-219`). Lines: `leC`, `leL`, `leE` :145-165, `valB` :195-196, `pxB` :197-198, `qB`
:200-201, `qDownB` :202-204 on the arm `l_dec > c_dec + expo` (`scale` is :180-182), `rB` :208-209, `denB`
:210-211, `rLt` :212-215, `eq` :206-207 and :217, `out_eq` :218. The shift ranges (:185-188) follow from the
decimals. -/
structure CollFor (value price c_dec l_dec expo q r out : Nat) : Prop where
  leC : c_dec ≤ 18
  leL : l_dec ≤ 18
  leE : expo ≤ 18
  valB : value < 2 ^ 64
  pxB : price < 2 ^ 64
  qB : q < 2 ^ 184
  qDownB : (if l_dec ≤ c_dec + expo then 0 else q) < 2 ^ 64
  rB : r < 2 ^ 124
  denB : price * 10 ^ downShift c_dec l_dec expo < 2 ^ 124
  rLt : r < price * 10 ^ downShift c_dec l_dec expo
  eq : FEq (value * 10 ^ upShift c_dec l_dec expo) (q * (price * 10 ^ downShift c_dec l_dec expo) + r)
  out_eq : out = q

theorem upShift_le {c_dec l_dec expo : Nat} (hc : c_dec ≤ 18) (he : expo ≤ 18) : upShift c_dec l_dec expo ≤ 36 := by
  unfold upShift
  split <;> omega

theorem downShift_le {c_dec l_dec expo : Nat} (hl : l_dec ≤ 18) : downShift c_dec l_dec expo ≤ 18 := by
  unfold downShift
  split <;> omega

/-- No overflow in the field: the seize numerator of a 64-bit value is under 2^184. -/
theorem coll_num_lt {value c_dec l_dec expo : Nat} (hv : value < 2 ^ 64) (hc : c_dec ≤ 18) (he : expo ≤ 18) :
    value * 10 ^ upShift c_dec l_dec expo < 2 ^ 184 := by
  have h1 : value * 10 ^ upShift c_dec l_dec expo ≤ (2 ^ 64 - 1) * 10 ^ 36 :=
    Nat.mul_le_mul (by omega) (pow10_le (upShift_le hc he))
  have c : (2 ^ 64 - 1) * 10 ^ 36 < 2 ^ 184 := by decide
  exact Nat.lt_of_le_of_lt h1 c

/-- Soundness: a satisfied `CollFor` outputs the reference quotient. -/
theorem collFor_sound {value price c_dec l_dec expo q r out : Nat}
    (h : CollFor value price c_dec l_dec expo q r out) :
    out = collFor value price c_dec l_dec expo ∧
      r = value * 10 ^ upShift c_dec l_dec expo % (price * 10 ^ downShift c_dec l_dec expo) := by
  have c : (2 : Nat) ^ 184 < fieldP := by decide
  have hn := coll_num_lt (l_dec := l_dec) h.valB h.leC h.leE
  have hrhs : q * (price * 10 ^ downShift c_dec l_dec expo) + r < fieldP := by
    have hr := h.rB
    by_cases hs : l_dec ≤ c_dec + expo
    · have hd : price * 10 ^ downShift c_dec l_dec expo = price := by
        unfold downShift
        rw [if_pos hs]
        simp
      rw [hd]
      have h1 : q * price ≤ 2 ^ 184 * 2 ^ 64 := Nat.mul_le_mul (by have := h.qB; omega) (by have := h.pxB; omega)
      have c2 : 2 ^ 184 * 2 ^ 64 + 2 ^ 124 < fieldP := by decide
      omega
    · have hq := h.qDownB
      rw [if_neg hs] at hq
      have h1 : q * (price * 10 ^ downShift c_dec l_dec expo) ≤ 2 ^ 64 * 2 ^ 124 :=
        Nat.mul_le_mul (by omega) (by have := h.denB; omega)
      have c2 : 2 ^ 64 * 2 ^ 124 + 2 ^ 124 < fieldP := by decide
      omega
  have he := feq_exact h.eq (Nat.lt_trans hn c) hrhs
  obtain ⟨hq, hr⟩ := div_mod_unique he h.rLt
  exact ⟨by rw [h.out_eq, hq]; rfl, hr⟩

/-- Completeness: every 64-bit value and non-zero 64-bit price with decimals and exponent of at most 18 has a
satisfying assignment. A zero price has none (`rLt`). -/
theorem collFor_complete {value price c_dec l_dec expo : Nat} (hv : value < 2 ^ 64) (hp : price < 2 ^ 64)
    (hp0 : price ≠ 0) (hc : c_dec ≤ 18) (hl : l_dec ≤ 18) (he : expo ≤ 18) :
    CollFor value price c_dec l_dec expo (collFor value price c_dec l_dec expo)
      (value * 10 ^ upShift c_dec l_dec expo % (price * 10 ^ downShift c_dec l_dec expo))
      (collFor value price c_dec l_dec expo) := by
  have hn := coll_num_lt (l_dec := l_dec) hv hc he
  have hdpos : 0 < price * 10 ^ downShift c_dec l_dec expo :=
    Nat.mul_pos (Nat.pos_of_ne_zero hp0) (pow10_pos _)
  have hden : price * 10 ^ downShift c_dec l_dec expo < 2 ^ 124 := by
    have h1 : price * 10 ^ downShift c_dec l_dec expo ≤ (2 ^ 64 - 1) * 10 ^ 18 :=
      Nat.mul_le_mul (by omega) (pow10_le (downShift_le hl))
    have c : (2 ^ 64 - 1) * 10 ^ 18 < 2 ^ 124 := by decide
    exact Nat.lt_of_le_of_lt h1 c
  exact {
    leC := hc
    leL := hl
    leE := he
    valB := hv
    pxB := hp
    qB := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn
    qDownB := by
      by_cases hs : l_dec ≤ c_dec + expo
      · rw [if_pos hs]
        decide
      · rw [if_neg hs]
        have hu : upShift c_dec l_dec expo = 0 := by
          unfold upShift
          rw [if_neg hs]
        unfold collFor
        rw [hu]
        simp
        exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv
    rB := by
      have := Nat.mod_lt (value * 10 ^ upShift c_dec l_dec expo) hdpos
      omega
    denB := hden
    rLt := Nat.mod_lt _ hdpos
    eq := by
      have : value * 10 ^ upShift c_dec l_dec expo =
          collFor value price c_dec l_dec expo * (price * 10 ^ downShift c_dec l_dec expo)
            + value * 10 ^ upShift c_dec l_dec expo % (price * 10 ^ downShift c_dec l_dec expo) := by
        unfold collFor
        rw [Nat.mul_comm (value * 10 ^ upShift c_dec l_dec expo / (price * 10 ^ downShift c_dec l_dec expo))]
        exact (Nat.div_add_mod _ _).symm
      unfold FEq
      rw [← this]
    out_eq := rfl }

/-- The two-arm quotient is the single ratio of the Move reference (`move/v3/market/sources/market.move:186-190`):
`floor(value · 10^(c_dec + expo) / (price · 10^l_dec))`. -/
theorem collFor_ratio (value price c_dec l_dec expo : Nat) :
    collFor value price c_dec l_dec expo = value * 10 ^ (c_dec + expo) / (price * 10 ^ l_dec) := by
  unfold collFor upShift downShift
  by_cases hs : l_dec ≤ c_dec + expo
  · rw [if_pos hs, if_pos hs]
    have hsplit : 10 ^ (c_dec + expo) = 10 ^ (c_dec + expo - l_dec) * 10 ^ l_dec := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hsplit, ← Nat.mul_assoc, Nat.mul_div_mul_right _ _ (pow10_pos l_dec)]
    simp
  · rw [if_neg hs, if_neg hs]
    have hsplit : 10 ^ l_dec = 10 ^ (l_dec - (c_dec + expo)) * 10 ^ (c_dec + expo) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hsplit, ← Nat.mul_assoc, Nat.mul_div_mul_right _ _ (pow10_pos (c_dec + expo))]
    simp

/-! ## Liquidation line (`value.circom`, `OverLine`, `Min184`) -/

/-- `owed · 10000 > v · liq_bps` (`value.circom:221`). -/
def overLine (v owedV liq_bps : Nat) : Bool := decide (v * liq_bps < owedV * 10000)

/-- `OverLine()` (`value.circom:224-254`). Lines: `vB` :230-231, `owedB` :232-233, `bpsLe` :234-242, `leftB`
:244 and :246-247, `rightB` :245 and :248-249, `out` :250-253 (`GreaterThan(202)` on the two ranged products). -/
structure OverLine (v owedV liq_bps over : Nat) : Prop where
  vB : v < 2 ^ 188
  owedB : owedV < 2 ^ 64
  bpsLe : liq_bps ≤ 10000
  leftB : owedV * 10000 % fieldP < 2 ^ 202
  rightB : v * liq_bps % fieldP < 2 ^ 202
  out : over = if v * liq_bps % fieldP < owedV * 10000 % fieldP then 1 else 0

/-- No overflow in the field: both sides of the line are under 2^202. -/
theorem overLine_no_wrap {v owedV liq_bps : Nat} (hv : v < 2 ^ 188) (ho : owedV < 2 ^ 64) (hb : liq_bps ≤ 10000) :
    owedV * 10000 < 2 ^ 202 ∧ v * liq_bps < 2 ^ 202 := by
  have h1 : v * liq_bps ≤ 2 ^ 188 * 10000 := Nat.mul_le_mul (Nat.le_of_lt hv) hb
  constructor
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt ho)) (by decide)
  · exact Nat.lt_of_le_of_lt h1 (by decide)

/-- Soundness: the output bit is the comparison on natural numbers. -/
theorem overLine_sound {v owedV liq_bps over : Nat} (h : OverLine v owedV liq_bps over) :
    over = if overLine v owedV liq_bps then 1 else 0 := by
  obtain ⟨h1, h2⟩ := overLine_no_wrap h.vB h.owedB h.bpsLe
  have c : (2 : Nat) ^ 202 < fieldP := by decide
  have e := h.out
  rw [Nat.mod_eq_of_lt (Nat.lt_trans h1 c), Nat.mod_eq_of_lt (Nat.lt_trans h2 c)] at e
  rw [e]
  unfold overLine
  by_cases hc : v * liq_bps < owedV * 10000
  · simp [hc]
  · simp [hc]

/-- Completeness: every value under 2^188, 64-bit debt and line of at most 10000 bps satisfies `OverLine`. -/
theorem overLine_complete {v owedV liq_bps : Nat} (hv : v < 2 ^ 188) (ho : owedV < 2 ^ 64) (hb : liq_bps ≤ 10000) :
    OverLine v owedV liq_bps (if overLine v owedV liq_bps then 1 else 0) := by
  obtain ⟨h1, h2⟩ := overLine_no_wrap hv ho hb
  have c : (2 : Nat) ^ 202 < fieldP := by decide
  exact {
    vB := hv
    owedB := ho
    bpsLe := hb
    leftB := by rw [Nat.mod_eq_of_lt (Nat.lt_trans h1 c)]; exact h1
    rightB := by rw [Nat.mod_eq_of_lt (Nat.lt_trans h2 c)]; exact h2
    out := by
      rw [Nat.mod_eq_of_lt (Nat.lt_trans h1 c), Nat.mod_eq_of_lt (Nat.lt_trans h2 c)]
      unfold overLine
      by_cases hc : v * liq_bps < owedV * 10000
      · simp [hc]
      · simp [hc] }

/-- More collateral value never puts a loan over the line. -/
theorem overLine_antitone_value {v v' owedV liq_bps : Nat} (h : v ≤ v') (ho : overLine v' owedV liq_bps = true) :
    overLine v owedV liq_bps = true := by
  unfold overLine at ho ⊢
  have h1 : v * liq_bps ≤ v' * liq_bps := Nat.mul_le_mul_right _ h
  have h2 : v' * liq_bps < owedV * 10000 := of_decide_eq_true ho
  exact decide_eq_true (Nat.lt_of_le_of_lt h1 h2)

/-- More debt never takes a loan back under the line. -/
theorem overLine_monotone_owed {v owedV owedV' liq_bps : Nat} (h : owedV ≤ owedV')
    (ho : overLine v owedV liq_bps = true) : overLine v owedV' liq_bps = true := by
  unfold overLine at ho ⊢
  have h2 : v * liq_bps < owedV * 10000 := of_decide_eq_true ho
  exact decide_eq_true (Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ h))

/-- `Min184()` (`value.circom:259-272`): `out = lt · (a − b) + b` for `a`, `b` under 2^184 is the minimum. -/
def min184 (a b : Nat) : Nat := if a < b then a else b

theorem min184_eq (a b : Nat) : min184 a b = min a b := by
  unfold min184
  split <;> omega

/-! ## Deadline and rate sum (`health_parts.circom`) -/

/-- `DeadlineEarly()` (`health_parts.circom:54-73`): `early = time_s < maturity_s + 300`, both 64-bit. -/
def deadlineEarly (time_s maturity_s : Nat) : Bool := decide (time_s < maturity_s + 300)

/-- `RateSumLe()` (`health_parts.circom:76-95`): `ok = (a + b ≤ cap)` for 14-bit rates. -/
def rateSumLe (a b cap : Nat) : Bool := decide (a + b ≤ cap)

/-! ## Seizure (`loan_action.circom:702-731`) -/

/-- The debt plus the liquidation bonus, in loan units: `floor(owed · (10000 + bonus_bps) / 10000)`
(`loan_action.circom:702-708`). -/
def seizeTarget (owedV bonus_bps : Nat) : Nat := owedV * (10000 + bonus_bps) / 10000

/-- A priced seizure: the target in collateral at `price`, capped at the collateral (`loan_action.circom:709-722`). -/
def seizePriced (owedV bonus_bps price collAmt c_dec l_dec expo : Nat) : Nat :=
  min184 (collFor (seizeTarget owedV bonus_bps) price c_dec l_dec expo) collAmt

/-- The keeper's share of a seizure: `floor(seize · keeper_bps / 10000)` (`loan_action.circom:725-730`). -/
def keeperFee (seize keeper_bps : Nat) : Nat := seize * keeper_bps / 10000

/-- The three collateral outputs of a seizing action (`loan_action.circom:748`, `:754`, `:758`): the lender's note
`seize − keeper fee`, the borrower's surplus `collAmt − seize`, the keeper's note. -/
def seizeSplit (collAmt seize keeper_bps : Nat) : Nat × Nat × Nat :=
  (seize - keeperFee seize keeper_bps, collAmt - seize, keeperFee seize keeper_bps)

/-- The seizure block (`loan_action.circom:702-730`) for a seizing action. `priced` is `sLIQ + sDEF` (`:253`), `fault`
is `sFAULT`. Lines: `divT` :702-708, `coll` :709-717 at the price `priced · (pUpSpot − 1) + 1`,
`capB` :718-720 (`Min184` ranges its second input; the first is `coll.qB`), `seize_eq` :722-723, `divK` :725-730. -/
structure Seizure (priced fault : Bool) (owedV bonus_bps keeper_bps price collAmt c_dec l_dec expo q_target r_target
    q_seize r_seize q_kf r_kf seize : Nat) : Prop where
  divT : DivRem 80 ((if priced then owedV else 0) * (10000 + bonus_bps)) 10000 q_target r_target
  coll : CollFor q_target (if priced then price else 1) c_dec l_dec expo q_seize r_seize q_seize
  capB : collAmt < 2 ^ 184
  seize_eq : seize = (if priced then min184 q_seize collAmt else 0) + (if fault then collAmt else 0)
  divK : DivRem 64 (seize * keeper_bps) 10000 q_kf r_kf

/-- Soundness of a priced seizure (LIQUIDATE, DEFAULT): the seized amount is the capped target and the keeper's
share is its floor fraction. The debt is 64-bit (`loan_action.circom:673` into `value.circom:232-233`), the
collateral is 64-bit (`loan_action.circom:646` into `value.circom:98-99`) and the two rates are at most 10000 bps
(`loan_action.circom:313-322`). -/
theorem seizure_priced_sound {owedV bonus_bps keeper_bps price collAmt c_dec l_dec expo q_target r_target q_seize
    r_seize q_kf r_kf seize : Nat}
    (h : Seizure true false owedV bonus_bps keeper_bps price collAmt c_dec l_dec expo q_target r_target q_seize
      r_seize q_kf r_kf seize)
    (ho : owedV < 2 ^ 64) (hb : bonus_bps ≤ 10000) (hk : keeper_bps ≤ 10000) (hc : collAmt < 2 ^ 64) :
    q_target = seizeTarget owedV bonus_bps ∧
      seize = seizePriced owedV bonus_bps price collAmt c_dec l_dec expo ∧
      q_kf = keeperFee seize keeper_bps := by
  have hT : owedV * (10000 + bonus_bps) < fieldP := by
    have h1 : owedV * (10000 + bonus_bps) ≤ 2 ^ 64 * 20000 := Nat.mul_le_mul (by omega) (by omega)
    exact Nat.lt_of_le_of_lt h1 (by decide)
  have hqt : q_target = seizeTarget owedV bonus_bps := (h.divT.exact (by decide) hT).1
  have hqs : q_seize = collFor q_target price c_dec l_dec expo := (collFor_sound h.coll).1
  have hs : seize = seizePriced owedV bonus_bps price collAmt c_dec l_dec expo := by
    have := h.seize_eq
    simp at this
    rw [this, hqs, hqt]
    rfl
  have hle : seize ≤ collAmt := by
    rw [hs]
    unfold seizePriced
    rw [min184_eq]
    exact Nat.min_le_right _ _
  have hK : seize * keeper_bps < fieldP := by
    have h1 : seize * keeper_bps ≤ 2 ^ 64 * 10000 := Nat.mul_le_mul (by omega) hk
    exact Nat.lt_of_le_of_lt h1 (by decide)
  exact ⟨hqt, hs, (h.divK.exact (by decide) hK).1⟩

/-- Soundness of FAULT: the whole collateral is seized at no price. -/
theorem seizure_fault_sound {owedV bonus_bps keeper_bps price collAmt c_dec l_dec expo q_target r_target q_seize
    r_seize q_kf r_kf seize : Nat}
    (h : Seizure false true owedV bonus_bps keeper_bps price collAmt c_dec l_dec expo q_target r_target q_seize
      r_seize q_kf r_kf seize)
    (hk : keeper_bps ≤ 10000) (hc : collAmt < 2 ^ 64) :
    seize = collAmt ∧ q_kf = keeperFee collAmt keeper_bps := by
  have hs : seize = collAmt := by
    have := h.seize_eq
    simp at this
    exact this
  have hK : seize * keeper_bps < fieldP := by
    have h1 : seize * keeper_bps ≤ 2 ^ 64 * 10000 := Nat.mul_le_mul (by omega) hk
    exact Nat.lt_of_le_of_lt h1 (by decide)
  have hq := (h.divK.exact (by decide) hK).1
  rw [hs] at hq
  exact ⟨hs, hq⟩

/-- A priced seizure never takes more than the collateral. -/
theorem seizePriced_le (owedV bonus_bps price collAmt c_dec l_dec expo : Nat) :
    seizePriced owedV bonus_bps price collAmt c_dec l_dec expo ≤ collAmt := by
  unfold seizePriced
  rw [min184_eq]
  exact Nat.min_le_right _ _

/-- The keeper's share is at most the seizure for a rate of at most 10000 bps. -/
theorem keeperFee_le (seize keeper_bps : Nat) (hk : keeper_bps ≤ 10000) : keeperFee seize keeper_bps ≤ seize := by
  unfold keeperFee
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_comm 10000]
  exact Nat.mul_le_mul_left _ hk

/-- The three outputs of a seizure add up to the collateral: nothing is created and nothing is lost. -/
theorem seizeSplit_conserves (collAmt seize keeper_bps : Nat) (hs : seize ≤ collAmt) (hk : keeper_bps ≤ 10000) :
    (seizeSplit collAmt seize keeper_bps).1 + (seizeSplit collAmt seize keeper_bps).2.1
      + (seizeSplit collAmt seize keeper_bps).2.2 = collAmt := by
  have := keeperFee_le seize keeper_bps hk
  unfold seizeSplit
  simp only
  omega

/-- The seize target is monotone in the debt and in the bonus, and never under the debt. -/
theorem seizeTarget_ge (owedV bonus_bps : Nat) : owedV ≤ seizeTarget owedV bonus_bps := by
  unfold seizeTarget
  apply (Nat.le_div_iff_mul_le (by decide)).mpr
  exact Nat.mul_le_mul_left _ (by omega)

theorem seizeTarget_mono {o o' b b' : Nat} (ho : o ≤ o') (hb : b ≤ b') : seizeTarget o b ≤ seizeTarget o' b' :=
  Nat.div_le_div_right (Nat.mul_le_mul ho (by omega))

/-- A priced seizure has an assignment only if its target fits 64 bits: `CollFor` ranges its value input
(`value.circom:195-196`). With a 64-bit debt and a bonus of at most 10000 bps the target can exceed 2^64, so a
LIQUIDATE or DEFAULT of a debt whose target is 2^64 or more cannot be proven. -/
theorem seizure_priced_needs_target {owedV bonus_bps keeper_bps price collAmt c_dec l_dec expo q_target r_target
    q_seize r_seize q_kf r_kf seize : Nat}
    (h : Seizure true false owedV bonus_bps keeper_bps price collAmt c_dec l_dec expo q_target r_target q_seize
      r_seize q_kf r_kf seize)
    (ho : owedV < 2 ^ 64) (hb : bonus_bps ≤ 10000) : seizeTarget owedV bonus_bps < 2 ^ 64 := by
  have hT : owedV * (10000 + bonus_bps) < fieldP := by
    have h1 : owedV * (10000 + bonus_bps) ≤ 2 ^ 64 * 20000 := Nat.mul_le_mul (by omega) (by omega)
    exact Nat.lt_of_le_of_lt h1 (by decide)
  have hqt : q_target = seizeTarget owedV bonus_bps := (h.divT.exact (by decide) hT).1
  rw [← hqt]
  exact h.coll.valB

/-- Completeness of a priced seizure: a seize target under 2^64, a non-zero 64-bit price, 64-bit collateral, a
keeper rate of at most 10000 bps and decimals and exponent of at most 18 have a satisfying assignment. -/
theorem seizure_priced_complete {owedV bonus_bps keeper_bps price collAmt c_dec l_dec expo : Nat}
    (ht : seizeTarget owedV bonus_bps < 2 ^ 64) (hk : keeper_bps ≤ 10000) (hp : price < 2 ^ 64) (hp0 : price ≠ 0)
    (hcoll : collAmt < 2 ^ 64) (hc : c_dec ≤ 18) (hl : l_dec ≤ 18) (he : expo ≤ 18) :
    Seizure true false owedV bonus_bps keeper_bps price collAmt c_dec l_dec expo
      (owedV * (10000 + bonus_bps) / 10000) (owedV * (10000 + bonus_bps) % 10000)
      (collFor (owedV * (10000 + bonus_bps) / 10000) price c_dec l_dec expo)
      ((owedV * (10000 + bonus_bps) / 10000) * 10 ^ upShift c_dec l_dec expo
        % (price * 10 ^ downShift c_dec l_dec expo))
      (seizePriced owedV bonus_bps price collAmt c_dec l_dec expo * keeper_bps / 10000)
      (seizePriced owedV bonus_bps price collAmt c_dec l_dec expo * keeper_bps % 10000)
      (seizePriced owedV bonus_bps price collAmt c_dec l_dec expo) := by
  have ht' : owedV * (10000 + bonus_bps) / 10000 < 2 ^ 64 := ht
  have hs := seizePriced_le owedV bonus_bps price collAmt c_dec l_dec expo
  have hkf := keeperFee_le (seizePriced owedV bonus_bps price collAmt c_dec l_dec expo) keeper_bps hk
  unfold keeperFee at hkf
  exact {
    divT := by
      show DivRem 80 (owedV * (10000 + bonus_bps)) 10000 _ _
      exact DivRem.of_div (by decide) (by decide) (by omega)
    coll := by
      show CollFor _ price c_dec l_dec expo _ _ _
      exact collFor_complete ht' hp hp0 hc hl he
    capB := by omega
    seize_eq := by simp [seizePriced, seizeTarget]
    divK := DivRem.of_div (by decide) (by decide) (by omega) }

/-- Completeness of FAULT: 64-bit collateral, a keeper rate of at most 10000 bps and decimals and exponent of at
most 18 have a satisfying assignment, whatever the debt and the price. -/
theorem seizure_fault_complete {owedV bonus_bps keeper_bps price collAmt c_dec l_dec expo : Nat}
    (hk : keeper_bps ≤ 10000) (hcoll : collAmt < 2 ^ 64) (hc : c_dec ≤ 18) (hl : l_dec ≤ 18) (he : expo ≤ 18) :
    Seizure false true owedV bonus_bps keeper_bps price collAmt c_dec l_dec expo
      (0 * (10000 + bonus_bps) / 10000) (0 * (10000 + bonus_bps) % 10000)
      (collFor (0 * (10000 + bonus_bps) / 10000) 1 c_dec l_dec expo)
      ((0 * (10000 + bonus_bps) / 10000) * 10 ^ upShift c_dec l_dec expo % (1 * 10 ^ downShift c_dec l_dec expo))
      (collAmt * keeper_bps / 10000) (collAmt * keeper_bps % 10000) collAmt := by
  have hkf := keeperFee_le collAmt keeper_bps hk
  unfold keeperFee at hkf
  exact {
    divT := by
      show DivRem 80 (0 * (10000 + bonus_bps)) 10000 _ _
      exact DivRem.of_div (by decide) (by decide) (by simp)
    coll := by
      show CollFor _ 1 c_dec l_dec expo _ _ _
      exact collFor_complete (by simp) (by decide) (by decide) hc hl he
    capB := by omega
    seize_eq := by simp
    divK := DivRem.of_div (by decide) (by decide) (by omega) }

end Proofs.LoanArith
