import Proofs.GlueField

/-! The Montgomery side of the curve chain (formal/circuits/ARG-GLUE-2-SIX.md §2 L0 rows 4-7, §3.3): circomlib 2.0.5
`MontgomeryDouble` (`montgomery.circom:122-142`), `IsZero` (`comparators.circom:24-34`), and Essey's
`MontgomeryAddSafe`, `Mux2Safe`, `BitMulSafe` and the `bits[]` chain of `SegmentMulSafe` (EMS =
`circuits/v3/lib/escalarmul_safe.circom`, lines 10-42, 44-51, 53-79, 92-109). Montgomery `A = 168698`, `B = 1`
(EMS:17-18 from `a`, `d`; `A_B_of_a_d`). -/
namespace Proofs.GlueMont

open Proofs.GlueField

theorem A_B_of_a_d : (2 * (168700 + 168696) : Fp) = 168698 * (168700 - 168696) ∧
    (4 : Fp) = 1 * (168700 - 168696) := by
  constructor <;> grind

structure DblW where
  x12 : Fp
  lam : Fp
  o0 : Fp
  o1 : Fp

/-- `montgomery.circom:135-141`. -/
def DblC (u v : Fp) (w : DblW) : Prop :=
  w.x12 = u * u ∧
  w.lam * (2 * 1 * v) = 3 * w.x12 + 2 * 168698 * u + 1 ∧
  w.o0 = 1 * w.lam * w.lam - 168698 - 2 * u ∧
  w.o1 = w.lam * (u - w.o0) - v

/-- L0 row `MontgomeryDouble`: `v ≠ 0` fixes `λ` (`2·B ≠ 0`). -/
theorem dbl_det (hf : Fermat) {u v : Fp} (hv : v ≠ 0) {w w' : DblW} (h : DblC u v w) (h' : DblC u v w') :
    w = w' := by
  obtain ⟨hx, hl, h0, h1⟩ := h
  obtain ⟨hx', hl', h0', h1'⟩ := h'
  have h2 : (2 * 1 * v : Fp) ≠ 0 := by
    intro h
    exact hv (cancel hf (c := 2) (by decide) (by grind))
  have hlam : w.lam = w'.lam := cancel hf h2 (by grind)
  cases w; cases w'; simp only at *; subst hx hx' hlam h0 h0' h1 h1'; rfl

/-- `comparators.circom:30-33`; `inv` is the `<--` hint, `out` is fixed in every case. -/
def IsZeroC (x inv out : Fp) : Prop := out = -x * inv + 1 ∧ x * out = 0

theorem isZero_zero {inv out : Fp} (h : IsZeroC 0 inv out) : out = 1 := by
  obtain ⟨h1, -⟩ := h; grind

theorem isZero_ne (hf : Fermat) {x inv out : Fp} (hx : x ≠ 0) (h : IsZeroC x inv out) : out = 0 :=
  cancel hf hx (h.2.trans (by grind))

structure AddW where
  dx : Fp
  dy : Fp
  sxInv : Fp
  sx : Fp
  syInv : Fp
  sy : Fp
  lam : Fp
  addX : Fp
  addY : Fp
  dbl : DblW
  o0 : Fp
  o1 : Fp

/-- EMS:20-41. -/
def AddC (u1 v1 u2 v2 : Fp) (w : AddW) : Prop :=
  w.dx = u2 - u1 ∧
  w.dy = v2 - v1 ∧
  IsZeroC w.dx w.sxInv w.sx ∧
  IsZeroC w.dy w.syInv w.sy ∧
  w.sx * (1 - w.sy) = 0 ∧
  w.lam * w.dx = w.dy ∧
  w.sx * w.lam = 0 ∧
  w.addX = 1 * w.lam * w.lam - 168698 - u1 - u2 ∧
  w.addY = w.lam * (u1 - w.addX) - v1 ∧
  DblC u1 v1 w.dbl ∧
  w.o0 = w.addX + w.sx * (w.dbl.o0 - w.addX) ∧
  w.o1 = w.addY + w.sx * (w.dbl.o1 - w.addY)

/-- L0 row `MontgomeryAddSafe.lamda`: unique for every input (EMS:30-31). -/
theorem add_lam_det (hf : Fermat) {u1 v1 u2 v2 : Fp} {w w' : AddW} (h : AddC u1 v1 u2 v2 w) (h' : AddC u1 v1 u2 v2 w') :
    w.lam = w'.lam := by
  obtain ⟨hdx, hdy, hz, -, -, hl, hs, -⟩ := h
  obtain ⟨hdx', hdy', hz', -, -, hl', hs', -⟩ := h'
  by_cases h0 : u2 - u1 = 0
  · rw [hdx, h0] at hz; rw [hdx', h0] at hz'
    rw [isZero_zero hz] at hs; rw [isZero_zero hz'] at hs'
    grind
  · rw [hdx] at hl hz; rw [hdx'] at hl' hz'
    exact cancel hf h0 (by grind)

/-- With `u1 ≠ u2` the output is the chord sum, whatever the inner double does (EMS:40-41, `sameX = 0`). -/
theorem add_out (hf : Fermat) {u1 v1 u2 v2 : Fp} (hu : u1 ≠ u2) {w : AddW} (h : AddC u1 v1 u2 v2 w) :
    w.lam * (u2 - u1) = v2 - v1 ∧ w.o0 = 1 * w.lam * w.lam - 168698 - u1 - u2 ∧
      w.o1 = w.lam * (u1 - w.o0) - v1 := by
  obtain ⟨hdx, hdy, hz, -, -, hl, -, hX, hY, -, h0, h1⟩ := h
  have hd : u2 - u1 ≠ 0 := fun e => hu (by grind)
  rw [hdx] at hz
  rw [isZero_ne hf hd hz] at h0 h1
  refine ⟨by rw [← hdx, hl, hdy], by rw [h0, hX]; grind, by rw [h1, h0, hY]; grind⟩

structure BitW where
  dbl : DblW
  add : AddW
  m0 : Fp
  m1 : Fp

/-- EMS:60-78 with `Mux2Safe` (EMS:49-50): doubler on `dblIn`, adder of the doubled point and `addIn`, selector. -/
def BitC (sel du dv au av : Fp) (w : BitW) : Prop :=
  DblC du dv w.dbl ∧
  AddC w.dbl.o0 w.dbl.o1 au av w.add ∧
  w.m0 = (w.add.o0 - au) * sel + au ∧
  w.m1 = (w.add.o1 - av) * sel + av

/-- The points `k·M` of the subgroup `L`, in Montgomery coordinates, for a base `M = e2m(Q)`, `Q ∈ L \ {O}`. The
fields are the curve facts ARG-GLUE-2-SIX.md §2 uses and does not derive from the constraints: `k·M` depends on `k`
mod `l`, `v ≠ 0` away from `O` (no 2-torsion in `L`), equal `u` only for `k1 ≡ ±k2`, and the tangent and chord
formulas of `montgomery.circom` compute `2k·M` and `(k1+k2)·M`. They are hypotheses of every theorem below. -/
structure MontModel where
  pt : Nat → Fp × Fp
  v_ne : ∀ k, k % subOrder ≠ 0 → (pt k).2 ≠ 0
  u_eq : ∀ k1 k2, k1 % subOrder ≠ 0 → k2 % subOrder ≠ 0 → (pt k1).1 = (pt k2).1 →
    k1 % subOrder = k2 % subOrder ∨ (k1 + k2) % subOrder = 0
  dbl : ∀ k (w : DblW), k % subOrder ≠ 0 → DblC (pt k).1 (pt k).2 w → (w.o0, w.o1) = pt (2 * k)
  add : ∀ k1 k2 (lam : Fp), k1 % subOrder ≠ 0 → k2 % subOrder ≠ 0 → (pt k1).1 ≠ (pt k2).1 →
    lam * ((pt k2).1 - (pt k1).1) = (pt k2).2 - (pt k1).2 →
    (1 * lam * lam - 168698 - (pt k1).1 - (pt k2).1,
      lam * ((pt k1).1 - (1 * lam * lam - 168698 - (pt k1).1 - (pt k2).1)) - (pt k1).2) = pt (k1 + k2)

theorem subOrder_odd : subOrder % 2 = 1 := by decide

theorem odd_dvd_two_mul {m : Nat} (h : (2 * m) % subOrder = 0) : m % subOrder = 0 := by
  have hl := subOrder_odd
  generalize subOrder = l at *
  have ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h
  have hc2 : c % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one c with h0 | h1
    · exact h0
    · exfalso
      have : (l * c) % 2 = 1 := by rw [Nat.mul_mod, hl, h1]
      omega
  exact Nat.mod_eq_zero_of_dvd ⟨c / 2, by rw [← Nat.mul_div_assoc _ (Nat.dvd_of_mod_eq_zero hc2)]; omega⟩

theorem odd_dvd_pow_mul (t : Nat) {m : Nat} (h : (2 ^ t * m) % subOrder = 0) : m % subOrder = 0 := by
  induction t generalizing m with
  | zero => simpa using h
  | succ t ih => exact ih (odd_dvd_two_mul (by rw [Nat.pow_succ, Nat.mul_comm (2 ^ t) 2, Nat.mul_assoc] at h; exact h))

theorem lt148 : 2 ^ 148 < subOrder := by decide

theorem not_mod_zero {x : Nat} (h0 : 0 < x) (hx : x < subOrder) : x % subOrder ≠ 0 := by
  rw [Nat.mod_eq_of_lt hx]; omega

/-- `c·x ≢ c·y`, `c·x ≢ -c·y` and `c·x ≢ 0` for `0 < y < x < 2^148` and `c` a power of two (the bound of
ARG-GLUE-2-SIX.md §3.3 step 2, the gap3 model). -/
theorem no_collision (t : Nat) {x y : Nat} (hy : 0 < y) (hxy : y < x) (hx : x + y < 2 ^ 148) :
    (2 ^ t * x) % subOrder ≠ 0 ∧ (2 ^ t * y) % subOrder ≠ 0 ∧
      (2 ^ t * x) % subOrder ≠ (2 ^ t * y) % subOrder ∧ (2 ^ t * x + 2 ^ t * y) % subOrder ≠ 0 := by
  have hl := lt148
  refine ⟨fun h => not_mod_zero (by omega) (by omega) (odd_dvd_pow_mul t h),
    fun h => not_mod_zero hy (by omega) (odd_dvd_pow_mul t h), fun h => ?_, fun h => ?_⟩
  · have hsub := Nat.sub_mod_eq_zero_of_mod_eq h
    rw [← Nat.mul_sub] at hsub
    exact not_mod_zero (by omega) (by omega) (odd_dvd_pow_mul t hsub)
  · rw [← Nat.mul_add] at h
    exact not_mod_zero (by omega) (by omega) (odd_dvd_pow_mul t h)

/-- The accumulator of `bits[i]`: `1 + Σ_{1 ≤ j ≤ i} e_j 2^j` (EMS:93-96 start at `M`, then each step adds `2^(j)·M`
when `e[j] = 1`). -/
def acc (e : Nat → Bool) : Nat → Nat
  | 0 => 1
  | i + 1 => acc e i + (e (i + 1)).toNat * 2 ^ (i + 1)

theorem acc_bounds (e : Nat → Bool) (i : Nat) : 0 < acc e i ∧ acc e i < 2 ^ (i + 1) := by
  induction i with
  | zero => simp [acc]
  | succ i ih =>
    simp only [acc]
    have : (e (i + 1)).toNat ≤ 1 := by cases e (i + 1) <;> simp
    have h2 : (e (i + 1)).toNat * 2 ^ (i + 1) ≤ 2 ^ (i + 1) := by
      calc _ ≤ 1 * 2 ^ (i + 1) := Nat.mul_le_mul_right _ this
        _ = _ := Nat.one_mul _
    rw [Nat.pow_succ 2 (i + 1)]; omega

/-- One `BitMulSafe` (`bits[i]`) on inputs `2^i·c·M` and `acc_i·c·M` outputs `2^(i+1)·c·M` and `acc_{i+1}·c·M`, for
`i + 2 ≤ 148` and `c` a power of two. -/
theorem bit_step (hf : Fermat) (G : MontModel) (t i : Nat) (hi : i + 2 ≤ 148) (e : Nat → Bool) {w : BitW}
    (h : BitC (ofN (e (i + 1)).toNat) (G.pt (2 ^ t * 2 ^ i)).1 (G.pt (2 ^ t * 2 ^ i)).2
      (G.pt (2 ^ t * acc e i)).1 (G.pt (2 ^ t * acc e i)).2 w) :
    (w.dbl.o0, w.dbl.o1) = G.pt (2 ^ t * 2 ^ (i + 1)) ∧ (w.m0, w.m1) = G.pt (2 ^ t * acc e (i + 1)) := by
  obtain ⟨hd, ha, hm0, hm1⟩ := h
  have ⟨ha0, ha1⟩ := acc_bounds e i
  have hp : 2 ^ (i + 1) + 2 ^ (i + 1) ≤ 2 ^ 148 := by
    rw [← Nat.two_mul, ← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) hi
  have hk : (2 ^ t * 2 ^ i) % subOrder ≠ 0 := by
    have := (no_collision t (x := 2 ^ (i + 1)) (y := 2 ^ i) (Nat.two_pow_pos i)
      (Nat.pow_lt_pow_right (by decide) (by omega)) (by rw [Nat.pow_succ]; omega)).2.1
    exact this
  have hdbl := G.dbl _ _ hk hd
  have hdd : 2 * (2 ^ t * 2 ^ i) = 2 ^ t * 2 ^ (i + 1) := by rw [Nat.pow_succ]; grind
  rw [hdd] at hdbl
  refine ⟨hdbl, ?_⟩
  have ⟨hx0, hy0, hne, hsum⟩ := no_collision t (x := 2 ^ (i + 1)) (y := acc e i) ha0 (by omega) (by omega)
  rw [show w.dbl.o0 = (G.pt (2 ^ t * 2 ^ (i + 1))).1 by rw [← hdbl],
    show w.dbl.o1 = (G.pt (2 ^ t * 2 ^ (i + 1))).2 by rw [← hdbl]] at ha
  have hu : (G.pt (2 ^ t * 2 ^ (i + 1))).1 ≠ (G.pt (2 ^ t * acc e i)).1 := by
    intro hu
    rcases G.u_eq _ _ hx0 hy0 hu with h1 | h1
    · exact hne h1
    · exact hsum (by rw [← h1])
  obtain ⟨hl, ho0, ho1⟩ := add_out hf hu ha
  have hadd : (w.add.o0, w.add.o1) = G.pt (2 ^ t * (2 ^ (i + 1) + acc e i)) := by
    rw [ho1, ho0, Nat.mul_add]; exact G.add _ _ w.add.lam hx0 hy0 hu hl
  simp only [acc]
  cases hb : e (i + 1) <;> rw [hb] at hm0 hm1
  · simp only [Bool.toNat_false, Nat.zero_mul, Nat.add_zero, ofN_zero] at hm0 hm1 ⊢
    apply Prod.ext <;> simp only [hm0, hm1] <;> grind
  · simp only [Bool.toNat_true, Nat.one_mul, ofN_one] at hm0 hm1 ⊢
    rw [Nat.add_comm (acc e i), ← hadd]
    apply Prod.ext <;> simp only [hm0, hm1] <;> grind

/-- The `bits[]` chain of `SegmentMulSafe(n)` (EMS:92-106): `ws i` is `bits[i]`, its `sel` is `e[i+1]`, `bits[0]`
reads `M = e2m(p)` twice, `bits[i+1]` reads `bits[i]`'s two outputs. -/
def ChainC (n : Nat) (e : Nat → Bool) (m : Fp × Fp) (ws : Nat → BitW) : Prop :=
  BitC (ofN (e 1).toNat) m.1 m.2 m.1 m.2 (ws 0) ∧
  ∀ i, i + 1 < n - 1 → BitC (ofN (e (i + 2)).toNat) (ws i).dbl.o0 (ws i).dbl.o1 (ws i).m0 (ws i).m1 (ws (i + 1))

/-- **bit_mul_safe** (ARG-GLUE-2-SIX.md §3.3 steps 1-3, the chain part of `segmul148`/`segmul105`). For a segment of
`n ≤ 148` bits on a base `2^t·M` with `M ∈ L \ {O}`, every satisfying assignment of the chain has `bits[i]` output
`2^(i+1)` and `acc_{i+1}` times the base; so the chain's outputs, and `dbl = bits[n-2].dblOut` (EMS:108-109), are a
function of the bits. Segment 0 is `t = 0, n = 148`; segment 1 is `t = 148, n = 105` (base `2^148·Pub`, EMS:157-165),
so the exponents of `Pub` reach 252, past `log2 l`, and still never collide. -/
theorem bit_mul_safe (hf : Fermat) (G : MontModel) (t n : Nat) (hn : n ≤ 148) (e : Nat → Bool) {ws : Nat → BitW}
    (h : ChainC n e (G.pt (2 ^ t * 1)) ws) :
    ∀ i, i + 1 < n → ((ws i).dbl.o0, (ws i).dbl.o1) = G.pt (2 ^ t * 2 ^ (i + 1)) ∧
      ((ws i).m0, (ws i).m1) = G.pt (2 ^ t * acc e (i + 1)) := by
  intro i hi
  induction i with
  | zero =>
    have h0 := h.1
    have := bit_step hf G t 0 (by omega) e (w := ws 0) (by simpa [acc] using h0)
    simpa using this
  | succ i ih =>
    have ⟨hd, ha⟩ := ih (by omega)
    have hs := h.2 i (by omega)
    rw [show (ws i).dbl.o0 = (G.pt (2 ^ t * 2 ^ (i + 1))).1 by rw [← hd],
      show (ws i).dbl.o1 = (G.pt (2 ^ t * 2 ^ (i + 1))).2 by rw [← hd],
      show (ws i).m0 = (G.pt (2 ^ t * acc e (i + 1))).1 by rw [← ha],
      show (ws i).m1 = (G.pt (2 ^ t * acc e (i + 1))).2 by rw [← ha]] at hs
    exact bit_step hf G t (i + 1) (by omega) e hs

/-- Det of the chain, the form the composition needs: two assignments on the same base and bits agree on every
`bits[i]` output. -/
theorem bit_mul_det (hf : Fermat) (G : MontModel) (t n : Nat) (hn : n ≤ 148) (e : Nat → Bool) {ws ws' : Nat → BitW}
    (h : ChainC n e (G.pt (2 ^ t * 1)) ws) (h' : ChainC n e (G.pt (2 ^ t * 1)) ws') (i : Nat) (hi : i + 1 < n) :
    (ws i).dbl.o0 = (ws' i).dbl.o0 ∧ (ws i).dbl.o1 = (ws' i).dbl.o1 ∧ (ws i).m0 = (ws' i).m0 ∧
      (ws i).m1 = (ws' i).m1 := by
  have ⟨a, b⟩ := bit_mul_safe hf G t n hn e h i hi
  have ⟨a', b'⟩ := bit_mul_safe hf G t n hn e h' i hi
  rw [← a'] at a; rw [← b'] at b
  simp only [Prod.mk.injEq] at a b
  exact ⟨a.1, a.2, b.1, b.2⟩

end Proofs.GlueMont
