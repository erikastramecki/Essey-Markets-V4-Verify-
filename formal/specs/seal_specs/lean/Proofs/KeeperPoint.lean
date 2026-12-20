import essey_v4.Keeper_key

/-! F8, the keeper point of `keeper_key.move:6-7`. The Move module only stores the two coordinates; that they name a
point of the prime-order subgroup of Baby Jubjub (`keeper_key.move:1`) is checked here by evaluation over the
generated constants. -/
namespace Proofs.KeeperPoint

open essey_v4.Keeper_key

/-- The BN254 scalar field modulus, the base field of Baby Jubjub. -/
def p : Nat := 21888242871839275222246405745257275088548364400416034343698204186575808495617

/-- Baby Jubjub in twisted Edwards form: `a x² + y² = 1 + d x² y²` over `p`. -/
def a : Nat := 168700
def d : Nat := 168696

/-- The order of Baby Jubjub's large subgroup (the curve has `8 * l` points). -/
def l : Nat := 2736030358979909402780800718157159386076813972158567259200215660948447373041

def kx : Nat := 3115195194581566608546051051654435620638611577651266936392135122833281923383
def ky : Nat := 18916649078241821902995120848256834946114800886901507603478391788132963576857

def onCurve (x y : Nat) : Bool :=
  (a * x * x + y * y) % p == (1 + d * (x * x % p) * (y * y % p)) % p

/-- A point in projective twisted Edwards coordinates `(X : Y : Z)`, affine `(X/Z, Y/Z)`. -/
structure Pt where
  x : Nat
  y : Nat
  z : Nat

def zero : Pt := ⟨0, 1, 1⟩

/-- The unified projective addition law (add-2008-bbjlp); complete on Baby Jubjub, where `a` is a square and `d` is
not. -/
def add (u v : Pt) : Pt :=
  let A := u.z * v.z % p
  let B := A * A % p
  let C := u.x * v.x % p
  let D := u.y * v.y % p
  let E := d * C % p * D % p
  let F := (B + p - E) % p
  let G := (B + E) % p
  let H := ((u.x + u.y) * (v.x + v.y) + 2 * p - C - D) % p
  ⟨A * F % p * H % p, A * G % p * ((D + p * a - a * C % p) % p) % p, F * G % p⟩

/-- `k · v` by double-and-add over the bits of `k`, most significant first; `fuel` bounds the bit count. -/
def mul : Nat → Nat → Pt → Pt
  | 0, _, _ => zero
  | fuel + 1, k, v =>
    if k = 0 then zero
    else
      let h := mul fuel (k / 2) v
      let h2 := add h h
      if k % 2 = 1 then add h2 v else h2

/-- A projective point is the neutral element `(0, 1)`. -/
def isZero (u : Pt) : Bool := u.x % p == 0 && u.y % p == u.z % p && u.z % p != 0

theorem keeper_x_val :
    large_uint_u256_3115195194581566608546051051654435620638611577651266936392135122833281923383.val = kx :=
  large_uint_u256_3115195194581566608546051051654435620638611577651266936392135122833281923383_val

theorem keeper_y_val :
    large_uint_u256_18916649078241821902995120848256834946114800886901507603478391788132963576857.val = ky :=
  large_uint_u256_18916649078241821902995120848256834946114800886901507603478391788132963576857_val

/-- `KEEPER_X` is not 0, so `keeper_key::is_set` holds and `point` takes its returning branch. -/
theorem is_set_true : is_set = true := by
  unfold is_set
  rw [bn_neq_iff, keeper_x_val]
  decide

/-- `keeper_key::point` returns the pinned pair and does not abort. -/
theorem point_eq :
    point = (large_uint_u256_3115195194581566608546051051654435620638611577651266936392135122833281923383,
      large_uint_u256_18916649078241821902995120848256834946114800886901507603478391788132963576857) := by
  unfold point
  simp only [is_set_true, if_true]

theorem point_no_abort : point.aborts = .NoAbort := by
  unfold point.aborts
  simp [is_set_true]

/-- Both coordinates are field elements. -/
theorem keeper_in_field : kx < p ∧ ky < p := by decide

/-- The keeper point satisfies the curve equation. -/
theorem keeper_on_curve : onCurve kx ky = true := by decide

/-- It is not the neutral element `(0, 1)`. -/
theorem keeper_not_zero : ¬ (kx = 0 ∧ ky = 1) := by decide

set_option maxRecDepth 100000 in
/-- `l · K` is the neutral element. Given that `l` is prime (a fact about the curve, not proved in this file),
`keeper_not_zero` makes the order of `K` exactly `l`. -/
theorem keeper_order : isZero (mul 256 l ⟨kx, ky, 1⟩) = true := by decide

set_option maxRecDepth 100000 in
/-- `8 · K` is not the neutral element: `K` is not a point of small order. -/
theorem keeper_not_small : isZero (mul 256 8 ⟨kx, ky, 1⟩) = false := by decide

end Proofs.KeeperPoint
