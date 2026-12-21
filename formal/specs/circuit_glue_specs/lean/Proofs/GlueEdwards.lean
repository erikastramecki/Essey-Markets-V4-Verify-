import Proofs.GlueField

/-! Baby Jubjub in twisted Edwards form, `a = 168700`, `d = 168696` (circomlib 2.0.5 `babyjub.circom:37-38`), and the
`BabyAdd` piece (`babyjub.circom:24-50`): ARG-GLUE-2-SIX.md §2 L0 row 1 and L2. The completeness of the addition law,
which that packet cites from BBJLP 2008 Thm 3.3 without re-deriving it, is `add_denoms_ne_zero` here. -/
namespace Proofs.GlueEdwards

open Proofs.GlueField

def OnCurve (x y : Fp) : Prop := 168700 * x * x + y * y = 1 + 168696 * x * x * y * y

/-- BBJLP 2008 Thm 3.3: if `s² = a`, `d` is not a square and both points are on the curve, `d·x1·x2·y1·y2 ≠ ±1`. -/
theorem complete_of (hf : Fermat) (s : Fp) (hs : s * s = 168700) (hd : ∀ t : Fp, t * t ≠ 168696)
    {x1 y1 x2 y2 e : Fp} (he : e * e = 1) (h1 : OnCurve x1 y1) (hc2 : OnCurve x2 y2)
    (hdt : 168696 * x1 * x2 * y1 * y2 = e) : False := by
  unfold OnCurve at h1 hc2
  have hx1 : x1 ≠ 0 := by intro h; subst h; grind
  have hy1 : y1 ≠ 0 := by intro h; subst h; grind
  have hy2 : y2 ≠ 0 := by intro h; subst h; grind
  have key : ∀ {c : Fp}, c * c = 1 → (s * x1 + c * e * y1) * (s * x1 + c * e * y1) =
      168696 * (x1 * y1) * (x1 * y1) * ((s * x2 + c * y2) * (s * x2 + c * y2)) := by
    intro c hc
    have l1 : (s * x1 + c * e * y1) * (s * x1 + c * e * y1) =
        (168700 * x1 * x1 + y1 * y1) + 2 * c * s * x1 * y1 * e := by
      have : (s * x1 + c * e * y1) * (s * x1 + c * e * y1) =
          (s * s) * x1 * x1 + (c * c) * (e * e) * y1 * y1 + 2 * c * s * x1 * y1 * e := by grind
      rw [this, hs, hc, he]; grind
    have r1 : 168696 * (x1 * y1) * (x1 * y1) * ((s * x2 + c * y2) * (s * x2 + c * y2)) =
        168696 * (x1 * y1) * (x1 * y1) * (168700 * x2 * x2 + y2 * y2) +
          2 * c * s * x1 * y1 * (168696 * x1 * x2 * y1 * y2) := by
      have : 168696 * (x1 * y1) * (x1 * y1) * ((s * x2 + c * y2) * (s * x2 + c * y2)) =
          168696 * (x1 * y1) * (x1 * y1) * ((s * s) * x2 * x2 + (c * c) * y2 * y2) +
            2 * c * s * x1 * y1 * (168696 * x1 * x2 * y1 * y2) := by grind
      rw [this, hs, hc]; grind
    have r2 : 168696 * (x1 * y1) * (x1 * y1) * (168700 * x2 * x2 + y2 * y2) =
        168696 * x1 * x1 * y1 * y1 + (168696 * x1 * x2 * y1 * y2) * (168696 * x1 * x2 * y1 * y2) := by
      rw [hc2]; grind
    rw [l1, r1, r2, hdt, he, h1]
    grind
  have hplus := key (c := 1) (by grind)
  have hminus := key (c := -1) (by grind)
  have sq : ∀ {n m : Fp}, x1 * y1 * m ≠ 0 → n * n = 168696 * (x1 * y1) * (x1 * y1) * (m * m) →
      n * inv (x1 * y1 * m) * (n * inv (x1 * y1 * m)) = 168696 := fun hD h => by
    have := mul_inv hf hD
    grind
  by_cases hp : s * x2 + y2 = 0
  · by_cases hm : s * x2 - y2 = 0
    · exact hy2 (cancel hf (c := 2) (by decide) (by grind))
    · exact hd _ (sq (m := s * x2 + -1 * y2) (mul_ne_zero hf (mul_ne_zero hf hx1 hy1) (by grind)) hminus)
  · exact hd _ (sq (m := s * x2 + 1 * y2) (mul_ne_zero hf (mul_ne_zero hf hx1 hy1) (by grind)) hplus)

theorem add_denoms_ne_zero (hf : Fermat) {x1 y1 x2 y2 : Fp} (h1 : OnCurve x1 y1) (h2 : OnCurve x2 y2) :
    1 + 168696 * (x1 * y2 * (y1 * x2)) ≠ 0 ∧ 1 - 168696 * (x1 * y2 * (y1 * x2)) ≠ 0 := by
  have hs := sqrtA_sq
  constructor
  · intro h
    exact complete_of hf _ hs (d_nonsquare hf) (e := -1) (by grind) h1 h2 (by grind)
  · intro h
    exact complete_of hf _ hs (d_nonsquare hf) (e := 1) (by grind) h1 h2 (by grind)

/-- The signals of one `BabyAdd` instance besides its inputs. -/
structure BabyAddW where
  beta : Fp
  gamma : Fp
  delta : Fp
  tau : Fp
  xout : Fp
  yout : Fp

/-- `babyjub.circom:40-49`: four `<==` lines and the two pins of the `<--` hints. -/
def BabyAddC (x1 y1 x2 y2 : Fp) (w : BabyAddW) : Prop :=
  w.beta = x1 * y2 ∧
  w.gamma = y1 * x2 ∧
  w.delta = (-168700 * x1 + y1) * (x2 + y2) ∧
  w.tau = w.beta * w.gamma ∧
  (1 + 168696 * w.tau) * w.xout = w.beta + w.gamma ∧
  (1 - 168696 * w.tau) * w.yout = w.delta + 168700 * w.beta - w.gamma

/-- ARG-GLUE-2-SIX.md §2 L0 row 1 with L2: on two curve points every signal of `BabyAdd` is a function of its inputs
(DetS, so Det). -/
theorem baby_add_safe (hf : Fermat) {x1 y1 x2 y2 : Fp} (h1 : OnCurve x1 y1) (h2 : OnCurve x2 y2)
    {w w' : BabyAddW} (hw : BabyAddC x1 y1 x2 y2 w) (hw' : BabyAddC x1 y1 x2 y2 w') : w = w' := by
  obtain ⟨hb, hg, hdl, ht, hx, hy⟩ := hw
  obtain ⟨hb', hg', hdl', ht', hx', hy'⟩ := hw'
  obtain ⟨hn1, hn2⟩ := add_denoms_ne_zero hf h1 h2
  cases w; cases w'
  simp only at *
  subst hb hg hdl ht hb' hg' hdl' ht'
  rw [cancel hf hn1 (hx.trans hx'.symm), cancel hf hn2 (hy.trans hy'.symm)]

/-- A witness exists on any two curve points: the denominators of the hints at `babyjub.circom:45, 48` are not 0. -/
theorem baby_add_total (hf : Fermat) {x1 y1 x2 y2 : Fp} (h1 : OnCurve x1 y1) (h2 : OnCurve x2 y2) :
    ∃ w : BabyAddW, BabyAddC x1 y1 x2 y2 w := by
  obtain ⟨hn1, hn2⟩ := add_denoms_ne_zero hf h1 h2
  refine ⟨⟨x1 * y2, y1 * x2, (-168700 * x1 + y1) * (x2 + y2), x1 * y2 * (y1 * x2),
    (x1 * y2 + y1 * x2) * inv (1 + 168696 * (x1 * y2 * (y1 * x2))),
    ((-168700 * x1 + y1) * (x2 + y2) + 168700 * (x1 * y2) - y1 * x2) * inv (1 - 168696 * (x1 * y2 * (y1 * x2)))⟩,
    rfl, rfl, rfl, rfl, ?_, ?_⟩
  · have := mul_inv hf hn1; simp only; grind
  · have := mul_inv hf hn2; simp only; grind

end Proofs.GlueEdwards
