/-! The BN254 scalar field as the curve pieces use it (formal/circuits/ARG-GLUE-2-SIX.md §0, §2 L2): `Fp = Fin bn254`,
arithmetic mod `bn254`.

`Fp` is a field exactly when `bn254` is prime. That primality is not proved in this package (no Mathlib in the
toolchain, TOOLCHAIN.md), so it enters as `Fermat`, Fermat's little theorem in `Fp`, a hypothesis of every theorem
that needs an inverse or cancels a factor. `inv`, `cancel` and `d_nonsquare` are derived from it here. -/
namespace Proofs.GlueField

def bn254 : Nat := 21888242871839275222246405745257275088548364400416034343698204186575808495617

instance : NeZero bn254 := ⟨by decide⟩

abbrev Fp := Fin bn254

/-- `l`, the order of the Baby Jubjub subgroup `L` (ARG-GLUE-2-SIX.md §0). -/
def subOrder : Nat := 2736030358979909402780800718157159386076813972158567259200215660948447373041

def ofN (x : Nat) : Fp := Fin.ofNat bn254 x

def fpow (t : Fp) : Nat → Fp
  | 0 => 1
  | e + 1 => fpow t e * t

def Fermat : Prop := ∀ t : Fp, t ≠ 0 → fpow t (bn254 - 1) = 1

def inv (t : Fp) : Fp := fpow t (bn254 - 2)

theorem mul_inv (hf : Fermat) {t : Fp} (ht : t ≠ 0) : t * inv t = 1 := by
  have h := hf t ht
  rw [show bn254 - 1 = (bn254 - 2) + 1 by decide, fpow] at h
  unfold inv; rw [← h]; exact Fin.mul_comm _ _

theorem cancel (hf : Fermat) {c u v : Fp} (hc : c ≠ 0) (h : c * u = c * v) : u = v := by
  have := mul_inv hf hc
  grind

theorem mul_ne_zero (hf : Fermat) {u v : Fp} (hu : u ≠ 0) (hv : v ≠ 0) : u * v ≠ 0 := by
  intro h
  exact hv (cancel hf hu (by rw [h]; grind))

/-- `b ^ e * acc mod m` by square and multiply, with `fuel` bits of `e`. -/
def powModAux : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc, _ => acc
  | fuel + 1, b, e, acc, m =>
    if e = 0 then acc else powModAux fuel (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc) m

theorem mul_mod_congr {a a' b b' m : Nat} (ha : a % m = a' % m) (hb : b % m = b' % m) :
    a * b % m = a' * b' % m := by
  rw [Nat.mul_mod, ha, hb, ← Nat.mul_mod]

theorem powModAux_mod (m : Nat) : ∀ fuel b e acc, e < 2 ^ fuel →
    powModAux fuel b e acc m % m = acc * b ^ e % m := by
  intro fuel
  induction fuel with
  | zero => intro b e acc h; simp at h; subst h; simp [powModAux]
  | succ f ih =>
    intro b e acc h
    unfold powModAux
    by_cases he : e = 0
    · subst he; simp
    · rw [if_neg he, ih _ _ _ (by rw [Nat.pow_succ] at h; omega)]
      have hsplit : b ^ e = b ^ (e % 2) * (b * b) ^ (e / 2) := by
        rw [← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
      have hacc : (if e % 2 = 1 then acc * b % m else acc) % m = acc * b ^ (e % 2) % m := by
        rcases Nat.mod_two_eq_zero_or_one e with h2 | h2
        · rw [h2]; simp
        · rw [h2]; simp
      rw [mul_mod_congr hacc (Nat.pow_mod (b * b) (e / 2) m).symm, hsplit, Nat.mul_assoc]

theorem ofN_val (x : Nat) : (ofN x).val = x % bn254 := rfl

theorem ofN_eq_iff {x y : Nat} (hx : x < bn254) (hy : y < bn254) : ofN x = ofN y ↔ x = y := by
  rw [Fin.ext_iff, ofN_val, ofN_val, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem ofN_add (x y : Nat) : ofN (x + y) = ofN x + ofN y := by
  apply Fin.ext; rw [Fin.val_add, ofN_val, ofN_val, ofN_val, Nat.add_mod]

theorem ofN_mul (x y : Nat) : ofN (x * y) = ofN x * ofN y := by
  apply Fin.ext; rw [Fin.val_mul, ofN_val, ofN_val, ofN_val, Nat.mul_mod]

theorem ofN_zero : ofN 0 = 0 := rfl

theorem ofN_one : ofN 1 = 1 := rfl

theorem fpow_ofN (x e : Nat) : fpow (ofN x) e = ofN (x ^ e) := by
  induction e with
  | zero => rfl
  | succ e ih => rw [fpow, ih, ← ofN_mul, Nat.pow_succ]

theorem fpow_two_mul (t : Fp) (k : Nat) : fpow t (2 * k) = fpow (t * t) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, fpow, fpow, ih, fpow]; grind

theorem fpow_ofN_mod (x e : Nat) (he : e < 2 ^ 256) : fpow (ofN x) e = ofN (powModAux 256 x e 1 bn254) := by
  rw [fpow_ofN]
  apply Fin.ext
  rw [ofN_val, ofN_val, powModAux_mod bn254 256 x e 1 he, Nat.one_mul]

theorem euler_d : powModAux 256 168696 ((bn254 - 1) / 2) 1 bn254 = bn254 - 1 := by decide +kernel

/-- Euler's criterion for `d = 168696` (ARG-GLUE-2-SIX.md §2 L2, there MEASURED by `six-check/facts.py`). -/
theorem d_nonsquare (hf : Fermat) (t : Fp) : t * t ≠ 168696 := by
  intro h
  have ht : t ≠ 0 := by
    intro h0
    rw [h0] at h
    exact absurd h (by decide)
  have h1 := hf t ht
  rw [show bn254 - 1 = 2 * ((bn254 - 1) / 2) by decide, fpow_two_mul, h,
    show (168696 : Fp) = ofN 168696 from rfl, fpow_ofN_mod _ _ (by decide), euler_d] at h1
  exact absurd h1 (by decide)

/-- `√a` for `a = 168700`: the Edwards law needs `a` square (BBJLP 2008 Thm 3.3). -/
def sqrtA : Nat := 7214280148105020021932206872019688659210616427216992810330019057549499971851

theorem sqrtA_sq : ofN sqrtA * ofN sqrtA = 168700 := by decide +kernel

end Proofs.GlueField
