import Proofs.GlueField

/-! A Pratt certificate for `bn254`, checked in core Lean: Lucas's test (`lucas`) proven here, and a certificate tree
whose arithmetic the kernel evaluates (`decide +kernel` on `check`). It discharges `GlueField.Fermat`
(`fermat_bn254`). The tree is printed by `formal/circuits/pratt-cert.py`. -/
namespace Proofs.GluePrime

open Proofs.GlueField

def IsPrime (n : Nat) : Prop := 2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

def prodF : List (Nat × Nat) → Nat
  | [] => 1
  | (q, e) :: r => q ^ e * prodF r

def AllPrime : List (Nat × Nat) → Prop
  | [] => True
  | qe :: r => IsPrime qe.1 ∧ AllPrime r

theorem AllPrime.mem : ∀ {fs : List (Nat × Nat)}, AllPrime fs → ∀ qe ∈ fs, IsPrime qe.1
  | [], _, _, h => absurd h (List.not_mem_nil)
  | _ :: _, ⟨h1, h2⟩, qe, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact h1
    · exact AllPrime.mem h2 qe h

def powModAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, n => 1 % n
  | f + 1, a, e, n =>
    if e = 0 then 1 % n else
      if e % 2 = 0 then powModAux f a (e / 2) n * powModAux f a (e / 2) n % n
      else powModAux f a (e / 2) n * powModAux f a (e / 2) n % n * (a % n) % n

theorem powModAux_eq : ∀ (f a e n : Nat), e < 2 ^ f → powModAux f a e n = a ^ e % n
  | 0, a, e, n, h => by
    have : e = 0 := by simp at h; omega
    subst this
    simp [powModAux]
  | f + 1, a, e, n, h => by
    unfold powModAux
    by_cases e0 : e = 0
    · subst e0; simp
    · have ih := powModAux_eq f a (e / 2) n (by rw [Nat.pow_succ] at h; omega)
      have he : a ^ e = a ^ (e / 2) * a ^ (e / 2) * a ^ (e % 2) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        congr 1
        omega
      simp only [e0, if_false, ih]
      split
      · rename_i h2
        rw [he, h2, Nat.pow_zero, Nat.mul_one, Nat.mul_mod (a ^ (e / 2))]
      · rename_i h2
        have h1 : e % 2 = 1 := by omega
        rw [he, h1, Nat.pow_one, Nat.mul_mod (a ^ (e / 2) * a ^ (e / 2)) a, Nat.mul_mod (a ^ (e / 2))]

def powMod (a e n : Nat) : Nat := powModAux 256 a e n

/-- What `decide +kernel` evaluates: Lucas's conditions on `n`, generator `a` and the factorization `fs` of `n - 1`. -/
def check (n a : Nat) (fs : List (Nat × Nat)) : Bool :=
  2 ≤ n && n < 2 ^ 256 && prodF fs == n - 1 && powMod a (n - 1) n == 1 &&
    fs.all (fun qe => 0 < qe.1 && powMod a ((n - 1) / qe.1) n != 1)

theorem one_mod {n : Nat} (hn : 2 ≤ n) : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)

theorem pow_gcd_one {a n : Nat} (hn : 2 ≤ n) (k m : Nat) : a ^ k % n = 1 → a ^ m % n = 1 →
    a ^ (Nat.gcd k m) % n = 1 := by
  induction k, m using Nat.gcd.induction with
  | H0 m => intro _ hm; simpa using hm
  | H1 k m _ ih =>
    intro hk hm
    rw [Nat.gcd_rec]
    refine ih ?_ hk
    have e : a ^ m = a ^ (m % k) * (a ^ k) ^ (m / k) := by
      rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mod_add_div]
    rw [e, Nat.mul_mod, Nat.pow_mod (a ^ k), hk, Nat.one_pow, one_mod hn, Nat.mul_one, Nat.mod_mod] at hm
    exact hm

theorem cover : ∀ (fs : List (Nat × Nat)) (m : Nat), (∀ qe ∈ fs, IsPrime qe.1) → m ∣ prodF fs → 1 < m →
    ∃ qe ∈ fs, qe.1 ∣ m
  | [], m, _, h, h1 => by simp [prodF] at h; omega
  | (q, e) :: r, m, hp, h, h1 => by
    by_cases hq : q ∣ m
    · exact ⟨(q, e), by simp, hq⟩
    · have hc : Nat.Coprime m q := by
        rcases (hp (q, e) (by simp)).2 (Nat.gcd m q) (Nat.gcd_dvd_right m q) with hg | hg
        · exact hg
        · have hg' : Nat.gcd m q = q := hg
          exact absurd (hg' ▸ Nat.gcd_dvd_left m q) hq
      have hr := (Nat.Coprime.pow_right e hc).dvd_of_dvd_mul_left h
      obtain ⟨qe, hm, hd⟩ := cover r m (fun x hx => hp x (by simp [hx])) hr h1
      exact ⟨qe, by simp [hm], hd⟩

theorem inj_le : ∀ (M K : Nat) (f : Nat → Nat), (∀ i j, i < K → j < K → f i = f j → i = j) →
    (∀ i, i < K → f i < M) → K ≤ M
  | 0, K, f, _, hr => by
    cases K with
    | zero => exact Nat.le_refl _
    | succ K => exact absurd (hr 0 (by omega)) (by omega)
  | M + 1, K, f, hi, hr => by
    by_cases hex : ∃ i0, i0 < K ∧ f i0 = M
    · obtain ⟨i0, hi0, hf0⟩ := hex
      let g := fun i => f (if i < i0 then i else i + 1)
      have hg := inj_le M (K - 1) g
        (fun i j hik hjk he => by
          have := hi _ _ (by split <;> omega) (by split <;> omega) he
          split at this <;> split at this <;> omega)
        (fun i hik => by
          have hlt := hr (if i < i0 then i else i + 1) (by split <;> omega)
          have hne : f (if i < i0 then i else i + 1) ≠ M := fun he => by
            have := hi _ _ (by split <;> omega) hi0 (he.trans hf0.symm)
            split at this <;> omega
          show f (if i < i0 then i else i + 1) < M
          omega)
      omega
    · have := inj_le M K f hi (fun i hik => by
        have := hr i hik
        have hne : f i ≠ M := fun he => hex ⟨i, hik, he⟩
        omega)
      omega

theorem hit (N : Nat) (f : Nat → Nat) (hi : ∀ i j, i < N → j < N → f i = f j → i = j)
    (hr : ∀ i, i < N → 1 ≤ f i ∧ f i ≤ N) (y : Nat) (hy1 : 1 ≤ y) (hyN : y ≤ N) : ∃ i, i < N ∧ f i = y := by
  refine Classical.byContradiction fun hne => ?_
  have hmiss : ∀ i, i < N → f i ≠ y := fun i hi he => hne ⟨i, hi, he⟩
  have := inj_le (N - 1) N (fun i => if f i < y then f i - 1 else f i - 2)
    (fun i j hiN hjN he => by
      have h1 := hr i hiN
      have h2 := hr j hjN
      have h3 := hmiss i hiN
      have h4 := hmiss j hjN
      apply hi i j hiN hjN
      split at he <;> split at he <;> omega)
    (fun i hiN => by
      have h1 := hr i hiN
      have h3 := hmiss i hiN
      split <;> omega)
  omega

section lucas
variable {n a : Nat} {fs : List (Nat × Nat)} (hn : 2 ≤ n) (hprod : prodF fs = n - 1)
  (hfs : ∀ qe ∈ fs, IsPrime qe.1) (ha : a ^ (n - 1) % n = 1) (hq : ∀ qe ∈ fs, a ^ ((n - 1) / qe.1) % n ≠ 1)
include hn hprod hfs ha hq

theorem no_small_order : ∀ k, 0 < k → k < n - 1 → a ^ k % n ≠ 1 := by
  intro k hk0 hk h
  have hd := pow_gcd_one hn k (n - 1) h ha
  generalize hdd : Nat.gcd k (n - 1) = d at hd
  have hdk : d ≤ k := hdd ▸ Nat.le_of_dvd hk0 (Nat.gcd_dvd_left _ _)
  obtain ⟨m, hm⟩ : d ∣ n - 1 := hdd ▸ Nat.gcd_dvd_right k (n - 1)
  have hm1 : 1 < m := by
    rcases m with _ | _ | m
    · rw [Nat.mul_zero] at hm; omega
    · rw [Nat.mul_one] at hm; omega
    · omega
  obtain ⟨qe, hmem, r, hr⟩ := cover fs m hfs ⟨d, by rw [hprod, hm, Nat.mul_comm]⟩ hm1
  have hq0 : 0 < qe.1 := by have := (hfs qe hmem).1; omega
  have hdiv : (n - 1) / qe.1 = d * r := by
    rw [hm, hr, ← Nat.mul_assoc, Nat.mul_comm d qe.1, Nat.mul_assoc, Nat.mul_div_cancel_left _ hq0]
  apply hq qe hmem
  rw [hdiv, Nat.pow_mul, Nat.pow_mod, hd, Nat.one_pow, one_mod hn]

omit hprod hfs hq in
theorem pow_inv (i : Nat) (hi : i ≤ n - 1) : a ^ i % n * (a ^ (n - 1 - i) % n) % n = 1 := by
  rw [← Nat.mul_mod, ← Nat.pow_add, show i + (n - 1 - i) = n - 1 by omega, ha]

omit hprod hfs hq in
theorem pow_ne_zero' (i : Nat) (hi : i ≤ n - 1) : a ^ i % n ≠ 0 := fun h => by
  have := pow_inv hn ha i hi
  rw [h, Nat.zero_mul, Nat.zero_mod] at this
  cases this

theorem pow_distinct (i j : Nat) (hij : i < j) (hj : j < n - 1) : a ^ i % n ≠ a ^ j % n := fun he => by
  apply no_small_order hn hprod hfs ha hq (i + (n - 1 - j)) (by omega) (by omega)
  have h1 := pow_inv hn ha j (by omega)
  rw [Nat.pow_add, Nat.mul_mod, he]
  exact h1

theorem pow_onto (t : Nat) (ht0 : 0 < t) (htn : t < n) : ∃ i, i < n - 1 ∧ a ^ i % n = t :=
  hit (n - 1) (fun i => a ^ i % n)
    (fun i j hi hj he => by
      rcases Nat.lt_trichotomy i j with h | h | h
      · exact absurd he (pow_distinct hn hprod hfs ha hq i j h hj)
      · exact h
      · exact absurd he.symm (pow_distinct hn hprod hfs ha hq j i h hi))
    (fun i hi => ⟨Nat.pos_of_ne_zero (pow_ne_zero' hn ha i (by omega)),
      by have := Nat.mod_lt (a ^ i) (by omega : n > 0); omega⟩)
    t ht0 (by omega)

/-- **Lucas's test**: `n` is prime, and Fermat's little theorem holds mod `n`. -/
theorem lucas : IsPrime n ∧ ∀ t, 0 < t → t < n → t ^ (n - 1) % n = 1 := by
  refine ⟨⟨hn, fun d hd => ?_⟩, fun t ht0 htn => ?_⟩
  · have hdn : d ≤ n := Nat.le_of_dvd (by omega) hd
    have hd0 : d ≠ 0 := fun h => by subst h; rw [Nat.zero_dvd] at hd; omega
    by_cases h1 : d = 1
    · exact .inl h1
    by_cases h2 : d = n
    · exact .inr h2
    obtain ⟨i, hi, hai⟩ := pow_onto hn hprod hfs ha hq d (by omega) (by omega)
    have hinv := pow_inv hn ha i (by omega)
    rw [hai] at hinv
    have : d ∣ d * (a ^ (n - 1 - i) % n) % n := (Nat.dvd_mod_iff hd).mpr (Nat.dvd_mul_right _ _)
    rw [hinv] at this
    exact absurd (Nat.le_of_dvd (by decide) this) (by omega)
  · obtain ⟨i, _, hai⟩ := pow_onto hn hprod hfs ha hq t ht0 htn
    rw [← hai, ← Nat.pow_mod, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul, Nat.pow_mod, ha, Nat.one_pow, one_mod hn]

end lucas

theorem lucas_of_check {n a : Nat} {fs : List (Nat × Nat)} (h : check n a fs = true) (hfs : AllPrime fs) :
    IsPrime n ∧ ∀ t, 0 < t → t < n → t ^ (n - 1) % n = 1 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hn, hlt⟩, hprod⟩, ha⟩, hall⟩ := h
  have hpow : ∀ e, e < n → powMod a e n = a ^ e % n := fun e he =>
    powModAux_eq 256 a e n (by omega)
  refine lucas (a := a) hn hprod (AllPrime.mem hfs) ?_ ?_
  · rw [← hpow _ (by omega)]; exact ha
  · intro qe hqe
    obtain ⟨hq0, hne⟩ := hall qe hqe
    rw [← hpow _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
    exact hne

theorem prime_2 : IsPrime 2 := ⟨Nat.le_refl _, fun d hd => by
  have := Nat.le_of_dvd (by decide) hd
  rcases d with _ | _ | _ | d
  · rw [Nat.zero_dvd] at hd; cases hd
  · exact .inl rfl
  · exact .inr rfl
  · omega⟩

theorem prime_3 : IsPrime 3 := (
  lucas_of_check (n := 3) (a := 2)
    (fs := [(2, 1)]) (by decide +kernel)
    ⟨prime_2, trivial⟩).1

theorem prime_5 : IsPrime 5 := (
  lucas_of_check (n := 5) (a := 2)
    (fs := [(2, 2)]) (by decide +kernel)
    ⟨prime_2, trivial⟩).1

theorem prime_7 : IsPrime 7 := (
  lucas_of_check (n := 7) (a := 3)
    (fs := [(2, 1), (3, 1)]) (by decide +kernel)
    ⟨prime_2, prime_3, trivial⟩).1

theorem prime_11 : IsPrime 11 := (
  lucas_of_check (n := 11) (a := 2)
    (fs := [(2, 1), (5, 1)]) (by decide +kernel)
    ⟨prime_2, prime_5, trivial⟩).1

theorem prime_13 : IsPrime 13 := (
  lucas_of_check (n := 13) (a := 2)
    (fs := [(2, 2), (3, 1)]) (by decide +kernel)
    ⟨prime_2, prime_3, trivial⟩).1

theorem prime_17 : IsPrime 17 := (
  lucas_of_check (n := 17) (a := 3)
    (fs := [(2, 4)]) (by decide +kernel)
    ⟨prime_2, trivial⟩).1

theorem prime_19 : IsPrime 19 := (
  lucas_of_check (n := 19) (a := 2)
    (fs := [(2, 1), (3, 2)]) (by decide +kernel)
    ⟨prime_2, prime_3, trivial⟩).1

theorem prime_23 : IsPrime 23 := (
  lucas_of_check (n := 23) (a := 5)
    (fs := [(2, 1), (11, 1)]) (by decide +kernel)
    ⟨prime_2, prime_11, trivial⟩).1

theorem prime_29 : IsPrime 29 := (
  lucas_of_check (n := 29) (a := 2)
    (fs := [(2, 2), (7, 1)]) (by decide +kernel)
    ⟨prime_2, prime_7, trivial⟩).1

theorem prime_31 : IsPrime 31 := (
  lucas_of_check (n := 31) (a := 3)
    (fs := [(2, 1), (3, 1), (5, 1)]) (by decide +kernel)
    ⟨prime_2, prime_3, prime_5, trivial⟩).1

theorem prime_37 : IsPrime 37 := (
  lucas_of_check (n := 37) (a := 2)
    (fs := [(2, 2), (3, 2)]) (by decide +kernel)
    ⟨prime_2, prime_3, trivial⟩).1

theorem prime_41 : IsPrime 41 := (
  lucas_of_check (n := 41) (a := 6)
    (fs := [(2, 3), (5, 1)]) (by decide +kernel)
    ⟨prime_2, prime_5, trivial⟩).1

theorem prime_47 : IsPrime 47 := (
  lucas_of_check (n := 47) (a := 5)
    (fs := [(2, 1), (23, 1)]) (by decide +kernel)
    ⟨prime_2, prime_23, trivial⟩).1

theorem prime_53 : IsPrime 53 := (
  lucas_of_check (n := 53) (a := 2)
    (fs := [(2, 2), (13, 1)]) (by decide +kernel)
    ⟨prime_2, prime_13, trivial⟩).1

theorem prime_71 : IsPrime 71 := (
  lucas_of_check (n := 71) (a := 7)
    (fs := [(2, 1), (5, 1), (7, 1)]) (by decide +kernel)
    ⟨prime_2, prime_5, prime_7, trivial⟩).1

theorem prime_83 : IsPrime 83 := (
  lucas_of_check (n := 83) (a := 2)
    (fs := [(2, 1), (41, 1)]) (by decide +kernel)
    ⟨prime_2, prime_41, trivial⟩).1

theorem prime_107 : IsPrime 107 := (
  lucas_of_check (n := 107) (a := 2)
    (fs := [(2, 1), (53, 1)]) (by decide +kernel)
    ⟨prime_2, prime_53, trivial⟩).1

theorem prime_137 : IsPrime 137 := (
  lucas_of_check (n := 137) (a := 3)
    (fs := [(2, 3), (17, 1)]) (by decide +kernel)
    ⟨prime_2, prime_17, trivial⟩).1

theorem prime_223 : IsPrime 223 := (
  lucas_of_check (n := 223) (a := 3)
    (fs := [(2, 1), (3, 1), (37, 1)]) (by decide +kernel)
    ⟨prime_2, prime_3, prime_37, trivial⟩).1

theorem prime_229 : IsPrime 229 := (
  lucas_of_check (n := 229) (a := 6)
    (fs := [(2, 2), (3, 1), (19, 1)]) (by decide +kernel)
    ⟨prime_2, prime_3, prime_19, trivial⟩).1

theorem prime_379 : IsPrime 379 := (
  lucas_of_check (n := 379) (a := 2)
    (fs := [(2, 1), (3, 3), (7, 1)]) (by decide +kernel)
    ⟨prime_2, prime_3, prime_7, trivial⟩).1

theorem prime_409 : IsPrime 409 := (
  lucas_of_check (n := 409) (a := 21)
    (fs := [(2, 3), (3, 1), (17, 1)]) (by decide +kernel)
    ⟨prime_2, prime_3, prime_17, trivial⟩).1

theorem prime_449 : IsPrime 449 := (
  lucas_of_check (n := 449) (a := 3)
    (fs := [(2, 6), (7, 1)]) (by decide +kernel)
    ⟨prime_2, prime_7, trivial⟩).1

theorem prime_491 : IsPrime 491 := (
  lucas_of_check (n := 491) (a := 2)
    (fs := [(2, 1), (5, 1), (7, 2)]) (by decide +kernel)
    ⟨prime_2, prime_5, prime_7, trivial⟩).1

theorem prime_661 : IsPrime 661 := (
  lucas_of_check (n := 661) (a := 2)
    (fs := [(2, 2), (3, 1), (5, 1), (11, 1)]) (by decide +kernel)
    ⟨prime_2, prime_3, prime_5, prime_11, trivial⟩).1

theorem prime_823 : IsPrime 823 := (
  lucas_of_check (n := 823) (a := 3)
    (fs := [(2, 1), (3, 1), (137, 1)]) (by decide +kernel)
    ⟨prime_2, prime_3, prime_137, trivial⟩).1

theorem prime_853 : IsPrime 853 := (
  lucas_of_check (n := 853) (a := 2)
    (fs := [(2, 2), (3, 1), (71, 1)]) (by decide +kernel)
    ⟨prime_2, prime_3, prime_71, trivial⟩).1

theorem prime_983 : IsPrime 983 := (
  lucas_of_check (n := 983) (a := 5)
    (fs := [(2, 1), (491, 1)]) (by decide +kernel)
    ⟨prime_2, prime_491, trivial⟩).1

theorem prime_1637 : IsPrime 1637 := (
  lucas_of_check (n := 1637) (a := 2)
    (fs := [(2, 2), (409, 1)]) (by decide +kernel)
    ⟨prime_2, prime_409, trivial⟩).1

theorem prime_3691 : IsPrime 3691 := (
  lucas_of_check (n := 3691) (a := 2)
    (fs := [(2, 1), (3, 2), (5, 1), (41, 1)]) (by decide +kernel)
    ⟨prime_2, prime_3, prime_5, prime_41, trivial⟩).1

theorem prime_4999 : IsPrime 4999 := (
  lucas_of_check (n := 4999) (a := 3)
    (fs := [(2, 1), (3, 1), (7, 2), (17, 1)]) (by decide +kernel)
    ⟨prime_2, prime_3, prime_7, prime_17, trivial⟩).1

theorem prime_5501 : IsPrime 5501 := (
  lucas_of_check (n := 5501) (a := 2)
    (fs := [(2, 2), (5, 3), (11, 1)]) (by decide +kernel)
    ⟨prime_2, prime_5, prime_11, trivial⟩).1

theorem prime_11003 : IsPrime 11003 := (
  lucas_of_check (n := 11003) (a := 2)
    (fs := [(2, 1), (5501, 1)]) (by decide +kernel)
    ⟨prime_2, prime_5501, trivial⟩).1

theorem prime_20963 : IsPrime 20963 := (
  lucas_of_check (n := 20963) (a := 2)
    (fs := [(2, 1), (47, 1), (223, 1)]) (by decide +kernel)
    ⟨prime_2, prime_47, prime_223, trivial⟩).1

theorem prime_41927 : IsPrime 41927 := (
  lucas_of_check (n := 41927) (a := 5)
    (fs := [(2, 1), (20963, 1)]) (by decide +kernel)
    ⟨prime_2, prime_20963, trivial⟩).1

theorem prime_93001 : IsPrime 93001 := (
  lucas_of_check (n := 93001) (a := 14)
    (fs := [(2, 3), (3, 1), (5, 3), (31, 1)]) (by decide +kernel)
    ⟨prime_2, prime_3, prime_5, prime_31, trivial⟩).1

theorem prime_237073 : IsPrime 237073 := (
  lucas_of_check (n := 237073) (a := 15)
    (fs := [(2, 4), (3, 1), (11, 1), (449, 1)]) (by decide +kernel)
    ⟨prime_2, prime_3, prime_11, prime_449, trivial⟩).1

theorem prime_1593227 : IsPrime 1593227 := (
  lucas_of_check (n := 1593227) (a := 2)
    (fs := [(2, 1), (19, 1), (41927, 1)]) (by decide +kernel)
    ⟨prime_2, prime_19, prime_41927, trivial⟩).1

theorem prime_405928799 : IsPrime 405928799 := (
  lucas_of_check (n := 405928799) (a := 22)
    (fs := [(2, 1), (11, 1), (3691, 1), (4999, 1)]) (by decide +kernel)
    ⟨prime_2, prime_11, prime_3691, prime_4999, trivial⟩).1

theorem prime_639533339 : IsPrime 639533339 := (
  lucas_of_check (n := 639533339) (a := 2)
    (fs := [(2, 1), (229, 1), (853, 1), (1637, 1)]) (by decide +kernel)
    ⟨prime_2, prime_229, prime_853, prime_1637, trivial⟩).1

theorem prime_12048837557 : IsPrime 12048837557 := (
  lucas_of_check (n := 12048837557) (a := 2)
    (fs := [(2, 2), (7, 2), (661, 1), (93001, 1)]) (by decide +kernel)
    ⟨prime_2, prime_7, prime_661, prime_93001, trivial⟩).1

theorem prime_5156902474397 : IsPrime 5156902474397 := (
  lucas_of_check (n := 5156902474397) (a := 2)
    (fs := [(2, 2), (107, 1), (12048837557, 1)]) (by decide +kernel)
    ⟨prime_2, prime_107, prime_12048837557, trivial⟩).1

theorem prime_1670836401704629 : IsPrime 1670836401704629 := (
  lucas_of_check (n := 1670836401704629) (a := 2)
    (fs := [(2, 2), (3, 4), (5156902474397, 1)]) (by decide +kernel)
    ⟨prime_2, prime_3, prime_5156902474397, trivial⟩).1

theorem prime_65865678001877903 : IsPrime 65865678001877903 := (
  lucas_of_check (n := 65865678001877903) (a := 5)
    (fs := [(2, 1), (83, 1), (379, 1), (1637, 1), (639533339, 1)]) (by decide +kernel)
    ⟨prime_2, prime_83, prime_379, prime_1637, prime_639533339, trivial⟩).1

theorem prime_13818364434197438864469338081 : IsPrime 13818364434197438864469338081 := (
  lucas_of_check (n := 13818364434197438864469338081) (a := 3)
    (fs := [(2, 5), (5, 1), (823, 1), (1593227, 1), (65865678001877903, 1)]) (by decide +kernel)
    ⟨prime_2, prime_5, prime_823, prime_1593227, prime_65865678001877903, trivial⟩).1

theorem lucas_bn254 : IsPrime bn254 ∧ ∀ t, 0 < t → t < bn254 → t ^ (bn254 - 1) % bn254 = 1 :=
  lucas_of_check (n := bn254) (a := 5)
    (fs := [(2, 28), (3, 2), (13, 1), (29, 1), (983, 1), (11003, 1), (237073, 1), (405928799, 1),
      (1670836401704629, 1), (13818364434197438864469338081, 1)]) (by decide +kernel)
    ⟨prime_2, prime_3, prime_13, prime_29, prime_983, prime_11003, prime_237073, prime_405928799,
      prime_1670836401704629, prime_13818364434197438864469338081, trivial⟩

theorem fpow_val (t : Fp) : ∀ e, (fpow t e).val = t.val ^ e % bn254
  | 0 => rfl
  | e + 1 => by
    rw [fpow, Fin.val_mul, fpow_val t e, Nat.pow_succ, Nat.mul_mod (t.val ^ e), Nat.mod_eq_of_lt t.isLt]

/-- `GlueField.Fermat`, proven: `bn254` is prime (`lucas_bn254`). -/
theorem fermat_bn254 : Fermat := fun t ht => Fin.ext (by
  rw [fpow_val]
  exact lucas_bn254.2 t.val (Nat.pos_of_ne_zero fun h => ht (Fin.ext h)) t.isLt)

end Proofs.GluePrime
