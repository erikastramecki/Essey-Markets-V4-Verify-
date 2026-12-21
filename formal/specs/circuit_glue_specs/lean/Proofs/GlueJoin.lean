import Proofs.GlueEdwards
import Proofs.GlueMont
import Proofs.GluePrime

/-! P1-3 follow-up (3): the `EscalarMulSafe` join (`circuits/v3/lib/escalarmul_safe.circom`, EMS). `SegmentMulSafe(n)`
(EMS:80-128) is `Edwards2Montgomery`, the `bits[]` chain, `Montgomery2Edwards`, a `BabyAdd` of `-p` and `Mux2Safe`;
`EscalarMulSafe(253)` (EMS:131-183) joins segment 0 (148 bits) and segment 1 (105 bits) through a `MontgomeryDouble`,
a `Montgomery2Edwards` and a `BabyAdd`. On an input point of `L` both outputs are a function of the bits.

The Edwards side of the curve facts is `EdModel`, a premise like `MontModel`: the Edwards points `k·P`, on the curve,
each the `Montgomery2Edwards` image of `k·M` and with `k·M` as its `Edwards2Montgomery` image (with the denominators of
both maps not 0), and `BabyAdd` keeping curve points on the curve. -/
namespace Proofs.GlueJoin

open Proofs.GlueField Proofs.GlueEdwards Proofs.GlueMont

/-- circomlib 2.0.5 `montgomery.circom:30-40`; `u`, `v` are the `<--` hints. -/
def E2MC (x y u v : Fp) : Prop := u * (1 - y) = 1 + y ∧ v * x = u

/-- `montgomery.circom:49-58`; `x`, `y` are the `<--` hints. -/
def M2EC (u v x y : Fp) : Prop := x * v = u ∧ y * (u + 1) = u - 1

structure EdModel (G : MontModel) where
  ed : Nat → Fp × Fp
  curve : ∀ k, OnCurve (ed k).1 (ed k).2
  e2m : ∀ k, k % subOrder ≠ 0 → (ed k).1 ≠ 0 ∧ (ed k).2 ≠ 1 ∧ E2MC (ed k).1 (ed k).2 (G.pt k).1 (G.pt k).2
  m2e : ∀ k, k % subOrder ≠ 0 → (G.pt k).1 + 1 ≠ 0 ∧ M2EC (G.pt k).1 (G.pt k).2 (ed k).1 (ed k).2
  add_curve : ∀ {x1 y1 x2 y2 : Fp} {w : BabyAddW}, OnCurve x1 y1 → OnCurve x2 y2 → BabyAddC x1 y1 x2 y2 w →
    OnCurve w.xout w.yout

theorem e2m_det (hf : Fermat) {x y u v u' v' : Fp} (hx : x ≠ 0) (hy : y ≠ 1) (h : E2MC x y u v)
    (h' : E2MC x y u' v') : u = u' ∧ v = v' := by
  have hy1 : 1 - y ≠ 0 := fun e => hy (by grind)
  have hu : u = u' := cancel hf hy1 (by grind [E2MC])
  exact ⟨hu, cancel hf hx (by rw [Fin.mul_comm x v, Fin.mul_comm x v', h.2, h'.2, hu])⟩

theorem m2e_det (hf : Fermat) {u v x y x' y' : Fp} (hv : v ≠ 0) (hu : u + 1 ≠ 0) (h : M2EC u v x y)
    (h' : M2EC u v x' y') : x = x' ∧ y = y' :=
  ⟨cancel hf hv (by grind [M2EC]), cancel hf hu (by grind [M2EC])⟩

theorem neg_curve {x y : Fp} (h : OnCurve x y) : OnCurve (-x) y := by
  unfold OnCurve at *; grind

theorem pow_ne (t : Nat) : (2 ^ t) % subOrder ≠ 0 := fun h =>
  not_mod_zero (x := 1) (by decide) (by decide) (odd_dvd_pow_mul t (by simpa using h))

/-- The signals of one `SegmentMulSafe(n)` besides its inputs: `e2m.out`, `bits[]`, `m2e.out`, `eadder`, `out`. -/
structure SegW where
  m : Fp × Fp
  ws : Nat → BitW
  ed : Fp × Fp
  add : BabyAddW
  out : Fp × Fp

/-- EMS:80-128: `e2m` on `p` (:87-89), the chain (:91-106), `m2e` of `bits[n-2].addOut` (:111-113), `eadder` of that
and `-p` (:115-119), `lastSel` on `e[0]` choosing the `m2e` point at 1 and the sum at 0 (:121-128). -/
def SegC (n : Nat) (e : Nat → Bool) (px py : Fp) (w : SegW) : Prop :=
  E2MC px py w.m.1 w.m.2 ∧ ChainC n e w.m w.ws ∧
  M2EC (w.ws (n - 2)).m0 (w.ws (n - 2)).m1 w.ed.1 w.ed.2 ∧
  BabyAddC w.ed.1 w.ed.2 (-px) py w.add ∧
  w.out.1 = (w.ed.1 - w.add.xout) * ofN (e 0).toNat + w.add.xout ∧
  w.out.2 = (w.ed.2 - w.add.yout) * ofN (e 0).toNat + w.add.yout

/-- One segment on `2^t·P`: the chain ends at `acc` times the base, `m2e` gives its Edwards point, `eadder` is
unique on two curve points; so `out` is a function of the bits and is a curve point, and `dbl` is `2^(t+n-1)·M`. -/
theorem seg_det (hf : Fermat) (G : MontModel) (E : EdModel G) (t n : Nat) (hn2 : 2 ≤ n) (hn : n ≤ 148)
    (e : Nat → Bool) {w w' : SegW} (h : SegC n e (E.ed (2 ^ t * 1)).1 (E.ed (2 ^ t * 1)).2 w)
    (h' : SegC n e (E.ed (2 ^ t * 1)).1 (E.ed (2 ^ t * 1)).2 w') :
    w.out = w'.out ∧ OnCurve w.out.1 w.out.2 ∧
      ((w.ws (n - 2)).dbl.o0, (w.ws (n - 2)).dbl.o1) = G.pt (2 ^ t * 2 ^ (n - 1)) := by
  have hk0 : (2 ^ t * 1) % subOrder ≠ 0 := by simpa using pow_ne t
  obtain ⟨hx, hy, hb⟩ := E.e2m _ hk0
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h'
  have hm : w.m = G.pt (2 ^ t * 1) := Prod.ext (e2m_det hf hx hy a1 hb).1 (e2m_det hf hx hy a1 hb).2
  have hm' : w'.m = G.pt (2 ^ t * 1) := Prod.ext (e2m_det hf hx hy b1 hb).1 (e2m_det hf hx hy b1 hb).2
  rw [hm] at a2
  rw [hm'] at b2
  have hc := bit_mul_safe hf G t n hn e a2 (n - 2) (by omega)
  have hc' := bit_mul_safe hf G t n hn e b2 (n - 2) (by omega)
  have hidx : n - 2 + 1 = n - 1 := by omega
  rw [hidx] at hc hc'
  have ⟨ha0, ha1⟩ := acc_bounds e (n - 1)
  have hK : (2 ^ t * acc e (n - 1)) % subOrder ≠ 0 := fun h0 =>
    not_mod_zero ha0 (Nat.lt_of_lt_of_le ha1 (Nat.le_of_lt (Nat.lt_of_le_of_lt
      (Nat.pow_le_pow_right (by decide) (by omega)) lt148))) (odd_dvd_pow_mul t h0)
  obtain ⟨hu1, hme⟩ := E.m2e _ hK
  have hv := G.v_ne _ hK
  rw [show (w.ws (n - 2)).m0 = (G.pt (2 ^ t * acc e (n - 1))).1 from congrArg Prod.fst hc.2,
    show (w.ws (n - 2)).m1 = (G.pt (2 ^ t * acc e (n - 1))).2 from congrArg Prod.snd hc.2] at a3
  rw [show (w'.ws (n - 2)).m0 = (G.pt (2 ^ t * acc e (n - 1))).1 from congrArg Prod.fst hc'.2,
    show (w'.ws (n - 2)).m1 = (G.pt (2 ^ t * acc e (n - 1))).2 from congrArg Prod.snd hc'.2] at b3
  have hed : w.ed = E.ed (2 ^ t * acc e (n - 1)) :=
    Prod.ext (m2e_det hf hv hu1 a3 hme).1 (m2e_det hf hv hu1 a3 hme).2
  have hed' : w'.ed = E.ed (2 ^ t * acc e (n - 1)) :=
    Prod.ext (m2e_det hf hv hu1 b3 hme).1 (m2e_det hf hv hu1 b3 hme).2
  rw [hed] at a4 a5 a6
  rw [hed'] at b4 b5 b6
  have hcur := E.curve (2 ^ t * acc e (n - 1))
  have hneg := neg_curve (E.curve (2 ^ t * 1))
  have hadd : w.add = w'.add := baby_add_safe hf hcur hneg a4 b4
  refine ⟨Prod.ext (by rw [a5, b5, hadd]) (by rw [a6, b6, hadd]), ?_, hc.1⟩
  have hac := E.add_curve hcur hneg a4
  cases he0 : e 0 <;> rw [he0] at a5 a6
  · simp only [Bool.toNat_false, ofN_zero] at a5 a6
    rw [a5, a6]; grind
  · simp only [Bool.toNat_true, ofN_one] at a5 a6
    rw [a5, a6]
    have : ((E.ed (2 ^ t * acc e (n - 1))).1 - w.add.xout) * 1 + w.add.xout = (E.ed (2 ^ t * acc e (n - 1))).1 ∧
        ((E.ed (2 ^ t * acc e (n - 1))).2 - w.add.yout) * 1 + w.add.yout = (E.ed (2 ^ t * acc e (n - 1))).2 :=
      ⟨by grind, by grind⟩
    rw [this.1, this.2]
    exact hcur

/-- The base point `B8` `EscalarMulSafe` substitutes for an input with `p[0] = 0` (EMS:150-151). -/
def b8x : Fp := ofN 5299619240641551281634865583518297030282874472190772894086521144482721001553

def b8y : Fp := ofN 16950150798460657717958625567821834550301663161624707787222815936182638968203

structure JoinW where
  zinv : Fp
  z : Fp
  s0 : SegW
  dbl : DblW
  m2e : Fp × Fp
  s1 : SegW
  add : BabyAddW
  out : Fp × Fp

/-- EMS:131-183 at `n = 253` (two segments, `nlastsegment = 105`): `zeropoint` (:142-143), segment 0 on `p` or `B8`
(:150-151), `doublers[0]` on its `dbl` (:157-158), `m2e[0]` into segment 1's `p` (:159-162), `adders[0]` of the two
segment outputs (:164-165, :170-171), and the output (:178-181). -/
def JoinC (e : Nat → Bool) (px py : Fp) (w : JoinW) : Prop :=
  IsZeroC px w.zinv w.z ∧
  SegC 148 e (px + (b8x - px) * w.z) (py + (b8y - py) * w.z) w.s0 ∧
  DblC (w.s0.ws 146).dbl.o0 (w.s0.ws 146).dbl.o1 w.dbl ∧
  M2EC w.dbl.o0 w.dbl.o1 w.m2e.1 w.m2e.2 ∧
  SegC 105 (fun i => e (148 + i)) w.m2e.1 w.m2e.2 w.s1 ∧
  BabyAddC w.s0.out.1 w.s0.out.2 w.s1.out.1 w.s1.out.2 w.add ∧
  w.out.1 = w.add.xout * (1 - w.z) ∧ w.out.2 = w.add.yout + (1 - w.add.yout) * w.z

/-- **escmul_join_det**: on an input point `P` of `L` (`E.ed 1`), two assignments of `EscalarMulSafe(253)` with the
same bits have the same output. Premises: `Fermat` (discharged by `GluePrime.fermat_bn254`), `MontModel`, `EdModel`. -/
theorem escmul_join_det (hf : Fermat) (G : MontModel) (E : EdModel G) (e : Nat → Bool) {w w' : JoinW}
    (h : JoinC e (E.ed 1).1 (E.ed 1).2 w) (h' : JoinC e (E.ed 1).1 (E.ed 1).2 w') : w.out = w'.out := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h'
  obtain ⟨hx, -, -⟩ := E.e2m 1 (by decide)
  have hz := isZero_ne hf hx a1
  have hz' := isZero_ne hf hx b1
  rw [hz] at a2 a7 a8
  rw [hz'] at b2 b7 b8
  have hp : ∀ u v : Fp, u + (v - u) * 0 = u := fun _ _ => by grind
  rw [hp, hp] at a2 b2
  have a2' : SegC 148 e (E.ed (2 ^ 0 * 1)).1 (E.ed (2 ^ 0 * 1)).2 w.s0 := a2
  have b2' : SegC 148 e (E.ed (2 ^ 0 * 1)).1 (E.ed (2 ^ 0 * 1)).2 w'.s0 := b2
  have ⟨s0e, s0c, s0d⟩ := seg_det hf G E 0 148 (by decide) (by decide) e a2' b2'
  obtain ⟨-, -, s0d'⟩ := seg_det hf G E 0 148 (by decide) (by decide) e b2' a2'
  have hk : (2 ^ 0 * 2 ^ (148 - 1)) % subOrder ≠ 0 := by simpa using pow_ne 147
  have a3' : DblC (G.pt (2 ^ 0 * 2 ^ (148 - 1))).1 (G.pt (2 ^ 0 * 2 ^ (148 - 1))).2 w.dbl := by
    have e0 : (w.s0.ws 146).dbl.o0 = (G.pt (2 ^ 0 * 2 ^ (148 - 1))).1 := congrArg Prod.fst s0d
    have e1 : (w.s0.ws 146).dbl.o1 = (G.pt (2 ^ 0 * 2 ^ (148 - 1))).2 := congrArg Prod.snd s0d
    rw [← e0, ← e1]; exact a3
  have b3' : DblC (G.pt (2 ^ 0 * 2 ^ (148 - 1))).1 (G.pt (2 ^ 0 * 2 ^ (148 - 1))).2 w'.dbl := by
    have e0 : (w'.s0.ws 146).dbl.o0 = (G.pt (2 ^ 0 * 2 ^ (148 - 1))).1 := congrArg Prod.fst s0d'
    have e1 : (w'.s0.ws 146).dbl.o1 = (G.pt (2 ^ 0 * 2 ^ (148 - 1))).2 := congrArg Prod.snd s0d'
    rw [← e0, ← e1]; exact b3
  have hdbl := G.dbl _ w.dbl hk a3'
  have hdbl' := G.dbl _ w'.dbl hk b3'
  have h2 : 2 * (2 ^ 0 * 2 ^ (148 - 1)) = 2 ^ 148 * 1 := by decide
  rw [h2] at hdbl hdbl'
  have hk2 : (2 ^ 148 * 1) % subOrder ≠ 0 := by simpa using pow_ne 148
  obtain ⟨hu1, hme⟩ := E.m2e _ hk2
  have hv := G.v_ne _ hk2
  rw [show w.dbl.o0 = (G.pt (2 ^ 148 * 1)).1 from congrArg Prod.fst hdbl,
    show w.dbl.o1 = (G.pt (2 ^ 148 * 1)).2 from congrArg Prod.snd hdbl] at a4
  rw [show w'.dbl.o0 = (G.pt (2 ^ 148 * 1)).1 from congrArg Prod.fst hdbl',
    show w'.dbl.o1 = (G.pt (2 ^ 148 * 1)).2 from congrArg Prod.snd hdbl'] at b4
  have hm : w.m2e = E.ed (2 ^ 148 * 1) := Prod.ext (m2e_det hf hv hu1 a4 hme).1 (m2e_det hf hv hu1 a4 hme).2
  have hm' : w'.m2e = E.ed (2 ^ 148 * 1) := Prod.ext (m2e_det hf hv hu1 b4 hme).1 (m2e_det hf hv hu1 b4 hme).2
  rw [hm] at a5
  rw [hm'] at b5
  obtain ⟨s1e, s1c, -⟩ := seg_det hf G E 148 105 (by decide) (by decide) (fun i => e (148 + i)) a5 b5
  rw [← s0e, ← s1e] at b6
  have hadd := baby_add_safe hf s0c s1c a6 b6
  exact Prod.ext (by rw [a7, b7, hadd]) (by rw [a8, b8, hadd])

/-- `escmul_join_det` with `Fermat` discharged: `MontModel` and `EdModel` remain. -/
theorem escmul_join_det_closed (G : MontModel) (E : EdModel G) (e : Nat → Bool) {w w' : JoinW}
    (h : JoinC e (E.ed 1).1 (E.ed 1).2 w) (h' : JoinC e (E.ed 1).1 (E.ed 1).2 w') : w.out = w'.out :=
  escmul_join_det Proofs.GluePrime.fermat_bn254 G E e h h'

end Proofs.GlueJoin
