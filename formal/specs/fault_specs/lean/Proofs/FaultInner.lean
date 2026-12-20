import essey_v4.Outer

/-! The canonical inner text of `outer.move` (F5): `be32`, `slice`, `inner_digest` and `matches`, over the generated
model. -/
namespace Proofs.FaultInner

open essey_v4.Outer

theorem u64_add_val (a b : BoundedNat (2^64)) (h : a.val + b.val < 2^64) :
    (BoundedNat.add a b).val = a.val + b.val :=
  BoundedNat.add_val_of_no_overflow a b h

theorem u64_add_one_val (i : BoundedNat (2^64)) (h : i.val + 1 < 2^64) : (BoundedNat.add i 1).val = i.val + 1 :=
  u64_add_val i 1 h

theorem u64_add_aborts (a b : BoundedNat (2^64)) (h : a.val + b.val < 2^64) : BoundedNat.add_aborts a b = false := by
  simp [BoundedNat.add_aborts, BoundedNat.add_overflows, nat_blt_eq_true h]

theorem u64_lt_true {a b : BoundedNat (2^64)} (h : BoundedNat.lt a b = true) : a.val < b.val := by
  simpa [BoundedNat.lt] using h

theorem u64_lt_false {a b : BoundedNat (2^64)} (h : BoundedNat.lt a b = false) : b.val ≤ a.val := by
  cases hh : Nat.blt a.val b.val
  · exact Nat.le_of_not_lt (fun hlt => by rw [nat_blt_eq_true hlt] at hh; cases hh)
  · simp [BoundedNat.lt, hh] at h

theorem shl8_aborts (x : BoundedNat (2^256)) : BoundedNat.shl_bounded_aborts x (8 : BoundedNat (2^8)) = false := by
  simp only [BoundedNat.shl_bounded_aborts, Nat.log2_two_pow]
  rfl

/-- `be32` (`outer.move:102-106`) reads 32 bytes from `at_`; inside the vector it does not abort. -/
theorem be32_aborts_loop (p : List (BoundedNat (2^8))) (at_ : BoundedNat (2^64)) (hlen : at_.val + 32 ≤ p.length)
    (hat : at_.val + 32 < 2^64) :
    ∀ (n : Nat) (i : BoundedNat (2^64)) (x : BoundedNat (2^256)), 32 - i.val ≤ n →
      be32.aborts.while_0 i x p at_ = .NoAbort := by
  intro n
  induction n with
  | zero =>
    intro i x hn
    rw [be32.aborts.while_0.eq_1]
    have hlt : BoundedNat.lt i (32 : BoundedNat (2^64)) = false :=
      nat_blt_eq_false (by show ¬ i.val < 32; omega)
    simp [be32.aborts.while_0_step, hlt, be32.aborts.while_0.after]
  | succ n ih =>
    intro i x hn
    rw [be32.aborts.while_0.eq_1]
    cases hlt : BoundedNat.lt i (32 : BoundedNat (2^64))
    · simp [be32.aborts.while_0_step, hlt, be32.aborts.while_0.after]
    · have hi : i.val < 32 := u64_lt_true hlt
      have h2 := u64_add_aborts at_ i (by omega)
      have h3 : _root_.MoveVector.borrow.aborts (BoundedNat (2^8)) p (BoundedNat.add at_ i) = false := by
        simp [_root_.MoveVector.borrow.aborts, u64_add_val at_ i (by omega)]
        omega
      have h4 := u64_add_aborts i 1 (by show i.val + 1 < 2^64; omega)
      simp only [be32.aborts.while_0_step, hlt, shl8_aborts, h2, h3, h4, if_true, Bool.false_eq_true, if_false]
      apply ih
      rw [u64_add_one_val i (by omega)]
      omega

theorem be32_aborts (p : List (BoundedNat (2^8))) (at_ : BoundedNat (2^64)) (hlen : at_.val + 32 ≤ p.length)
    (hat : at_.val + 32 < 2^64) : be32.aborts p at_ = .NoAbort :=
  be32_aborts_loop p at_ hlen hat 32 0 0 (by show 32 - 0 ≤ 32; omega)

/-- The big-endian value of a byte string, most significant byte first, on top of `acc`. -/
def beFold (bs : List (BoundedNat (2^8))) (acc : Nat) : Nat := bs.foldl (fun a b => a * 256 + b.val) acc

theorem drop_take_step {α : Type} [Inhabited α] (d : List α) (k m : Nat) (hk : k < d.length) :
    (d.drop k).take (m + 1) = d.getD k default :: (d.drop (k + 1)).take m := by
  rw [List.drop_eq_getElem_cons hk, List.take_succ_cons]
  simp [List.getD_eq_getElem?_getD, hk]

/-- `be32` (`outer.move:102-106`), value side: each step shifts the accumulator one byte up and ors the next byte in.
With `i` bytes read the accumulator is below `256^i`, so the shift keeps every bit and the `or` is an addition. -/
theorem be32_loop (p : List (BoundedNat (2^8))) (at_ : BoundedNat (2^64)) (hlen : at_.val + 32 ≤ p.length)
    (hat : at_.val + 32 < 2^64) :
    ∀ (n : Nat) (i : BoundedNat (2^64)) (x : BoundedNat (2^256)), 32 - i.val ≤ n → i.val ≤ 32 →
      x.val < 256 ^ i.val →
      (be32.while_0 i x p at_).val = beFold ((p.drop (at_.val + i.val)).take (32 - i.val)) x.val := by
  intro n
  induction n with
  | zero =>
    intro i x hn hi hx
    rw [be32.while_0.eq_1]
    have hlt : BoundedNat.lt i (32 : BoundedNat (2^64)) = false := nat_blt_eq_false (by show ¬ i.val < 32; omega)
    have h0 : 32 - i.val = 0 := by omega
    simp [hlt, be32.while_0.after, h0, beFold]
  | succ n ih =>
    intro i x hn hi hx
    rw [be32.while_0.eq_1]
    cases hlt : BoundedNat.lt i (32 : BoundedNat (2^64))
    · have hge : 32 ≤ i.val := u64_lt_false hlt
      have h0 : 32 - i.val = 0 := by omega
      simp [be32.while_0.after, h0, beFold]
    · have hi' : i.val < 32 := u64_lt_true hlt
      have hs : 32 - i.val = (32 - (i.val + 1)) + 1 := by omega
      have hb := (p.getD (at_.val + i.val) default).property
      have hpow : (256 : Nat) ^ (i.val + 1) ≤ 2 ^ 256 := by
        have h32 : (256 : Nat) ^ 32 = 2 ^ 256 := by decide
        rw [← h32]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have hsucc : (256 : Nat) ^ (i.val + 1) = 256 ^ i.val * 256 := Nat.pow_succ 256 i.val
      have hshl : (x <<< (8 : BoundedNat (2^8))).val = x.val * 256 := by
        rw [BoundedNat.shiftLeft_bounded_val]
        show x.val <<< 8 % 2 ^ 256 = x.val * 256
        rw [Nat.shiftLeft_eq]
        exact Nat.mod_eq_of_lt (by omega)
      have hcv : (BoundedNat.convert (p.getD (at_.val + i.val) default) : BoundedNat (2^256)).val =
          (p.getD (at_.val + i.val) default).val :=
        BoundedNat.convert_val_of_lt _ (Nat.lt_trans hb (by decide))
      have hor : x.val * 256 ||| (p.getD (at_.val + i.val) default).val =
          x.val * 256 + (p.getD (at_.val + i.val) default).val := by
        have := Nat.shiftLeft_add_eq_or_of_lt (i := 8) hb x.val
        rw [Nat.shiftLeft_eq] at this
        exact this.symm
      have hnew : (BoundedNat.lor (x <<< (8 : BoundedNat (2^8)))
          (BoundedNat.convert (p.getD (at_.val + i.val) default) : BoundedNat (2^256))).val =
          x.val * 256 + (p.getD (at_.val + i.val) default).val := by
        unfold BoundedNat.lor
        rw [hshl, hcv, hor]
        have hfit : x.val * 256 + (p.getD (at_.val + i.val) default).val < 2 ^ 256 := by omega
        rw [dif_pos hfit]
      simp only [if_true]
      rw [ih _ _ (by rw [u64_add_one_val i (by omega)]; omega) (by rw [u64_add_one_val i (by omega)]; omega)
        (by
          rw [u64_add_one_val i (by omega), hsucc]
          have hbv : _root_.MoveVector.borrow (BoundedNat (2^8)) p (BoundedNat.add at_ i) =
              p.getD (at_.val + i.val) default := by
            simp [_root_.MoveVector.borrow, u64_add_val at_ i (by omega)]
          rw [hbv, hnew]
          omega),
        u64_add_one_val i (by omega), hs, drop_take_step p _ _ (by omega)]
      have hbv : _root_.MoveVector.borrow (BoundedNat (2^8)) p (BoundedNat.add at_ i) =
          p.getD (at_.val + i.val) default := by
        simp [_root_.MoveVector.borrow, u64_add_val at_ i (by omega)]
      rw [hbv, hnew]
      simp [beFold, Nat.add_assoc]

/-- F5, word value. `be32(p, at)` is the big-endian value of bytes `at..at+31`. -/
theorem be32_val (p : List (BoundedNat (2^8))) (at_ : BoundedNat (2^64)) (hlen : at_.val + 32 ≤ p.length)
    (hat : at_.val + 32 < 2^64) : (be32 p at_).val = beFold ((p.drop at_.val).take 32) 0 := by
  have h := be32_loop p at_ hlen hat 32 0 0 (by show 32 - 0 ≤ 32; omega) (by show 0 ≤ 32; omega)
    (by show 0 < 256 ^ 0; decide)
  exact h

/-- `slice` (`outer.move:100`) inside the vector is `take` after `drop`. -/
theorem slice_loop (d : List (BoundedNat (2^256))) (len from_ : BoundedNat (2^64))
    (hd : from_.val + len.val ≤ d.length) (hfl : from_.val + len.val < 2^64) :
    ∀ (n : Nat) (i : BoundedNat (2^64)) (acc : List (BoundedNat (2^256))), len.val - i.val ≤ n → i.val ≤ len.val →
      slice.while_0 acc i d len from_ = acc ++ (d.drop (from_.val + i.val)).take (len.val - i.val) := by
  have hl := len.property
  intro n
  induction n with
  | zero =>
    intro i acc hn hi
    rw [slice.while_0.eq_1]
    have hlt : BoundedNat.lt i len = false := nat_blt_eq_false (by omega)
    have h0 : len.val - i.val = 0 := by omega
    simp [hlt, slice.while_0.after, h0]
  | succ n ih =>
    intro i acc hn hi
    rw [slice.while_0.eq_1]
    cases hlt : BoundedNat.lt i len
    · have h0 : len.val - i.val = 0 := by have := u64_lt_false hlt; omega
      simp [slice.while_0.after, h0]
    · have hi' : i.val < len.val := u64_lt_true hlt
      have hs : len.val - i.val = (len.val - (i.val + 1)) + 1 := by omega
      simp only [if_true, Prover.Mutation.Mutation.val_ofLocal]
      rw [ih _ _ (by rw [u64_add_one_val i (by omega)]; omega) (by rw [u64_add_one_val i (by omega)]; omega),
        u64_add_one_val i (by omega), hs, drop_take_step d _ _ (by omega)]
      simp [_root_.MoveVector.push_back, _root_.MoveVector.borrow, u64_add_val from_ i (by omega), Nat.add_assoc]

theorem slice_eq (d : List (BoundedNat (2^256))) (from_ to : BoundedNat (2^64)) (hft : from_.val ≤ to.val)
    (hd : to.val ≤ d.length) : slice d from_ to = (d.drop from_.val).take (to.val - from_.val) := by
  unfold slice
  have hsub : (BoundedNat.sub to from_).val = to.val - from_.val := rfl
  have h0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  have ht := to.property
  have := slice_loop d (BoundedNat.sub to from_) from_ (by rw [hsub]; omega) (by rw [hsub]; omega) _ 0 []
    (Nat.le_refl _) (Nat.zero_le _)
  simpa [hsub, h0] using this

theorem slice_aborts_loop (d : List (BoundedNat (2^256))) (len from_ : BoundedNat (2^64))
    (hd : from_.val + len.val ≤ d.length) (hfl : from_.val + len.val < 2^64) :
    ∀ (n : Nat) (i : BoundedNat (2^64)) (acc : List (BoundedNat (2^256))), len.val - i.val ≤ n →
      slice.aborts.while_0 acc i d len from_ = .NoAbort := by
  have hl := len.property
  have hf := from_.property
  intro n
  induction n with
  | zero =>
    intro i acc hn
    rw [slice.aborts.while_0.eq_1]
    have hlt : BoundedNat.lt i len = false := nat_blt_eq_false (by omega)
    simp [slice.aborts.while_0_step, hlt, slice.aborts.while_0.after]
  | succ n ih =>
    intro i acc hn
    rw [slice.aborts.while_0.eq_1]
    cases hlt : BoundedNat.lt i len
    · simp [slice.aborts.while_0_step, hlt, slice.aborts.while_0.after]
    · have hi : i.val < len.val := u64_lt_true hlt
      have hsum : from_.val + i.val < 2^64 := by omega
      have h2 := u64_add_aborts from_ i hsum
      have h3 : _root_.MoveVector.borrow.aborts (BoundedNat (2^256)) d (BoundedNat.add from_ i) = false := by
        simp [_root_.MoveVector.borrow.aborts, u64_add_val from_ i hsum]
        omega
      have h4 := u64_add_aborts i 1 (by show i.val + 1 < 2^64; omega)
      simp only [slice.aborts.while_0_step, hlt, h2, h3, h4, if_true, Bool.false_eq_true, if_false]
      apply ih
      rw [u64_add_one_val i (by omega)]
      omega

theorem slice_aborts (d : List (BoundedNat (2^256))) (from_ to : BoundedNat (2^64)) (hft : from_.val ≤ to.val)
    (hd : to.val ≤ d.length) : slice.aborts d from_ to = .NoAbort := by
  unfold slice.aborts
  have hsub : (BoundedNat.sub to from_).val = to.val - from_.val := rfl
  have hna : BoundedNat.sub_aborts to from_ = false := nat_blt_eq_false (by omega)
  simp only [hna, Bool.false_eq_true, if_false]
  have ht := to.property
  exact slice_aborts_loop d _ from_ (by rw [hsub]; omega) (by rw [hsub]; omega) _ 0 [] (Nat.le_refl _)

theorem modulus_pos : 0 < PoseidonBn254.fieldModulus := by
  unfold PoseidonBn254.fieldModulus
  omega

theorem getElem!_zero_lt (p : Nat) (hp : 0 < p) (a : Array Nat) (h : ∀ x ∈ a, x < p) : a[0]! < p := by
  by_cases h0 : 0 < a.size
  · rw [getElem!_pos a 0 h0]
    exact h _ (Array.getElem_mem h0)
  · rw [getElem!_neg a 0 h0]
    exact hp

theorem foldl_lt (p : Nat) (f : Nat → Nat → Nat) (hf : ∀ a j, f a j < p) :
    ∀ (l : List Nat) (acc : Nat), acc < p → l.foldl f acc < p
  | [], _, h => h
  | j :: l, acc, _ => foldl_lt p f hf l _ (hf acc j)

theorem round_lt (t nP : Nat) (c m state : Array Nat) (r : Nat) :
    ∀ x ∈ PoseidonBn254.round t nP c m state r, x < PoseidonBn254.fieldModulus := by
  intro x hx
  unfold PoseidonBn254.round at hx
  simp only [Array.mem_map] at hx
  obtain ⟨i, _, rfl⟩ := hx
  rw [← Array.foldl_toList]
  exact foldl_lt _ _ (fun a j => Nat.mod_lt _ modulus_pos) _ _ modulus_pos

/-- Every Poseidon output of the bundle model is a canonical field element. -/
theorem permuteFirst_lt (inputs : Array Nat) : PoseidonBn254.permuteFirst inputs < PoseidonBn254.fieldModulus := by
  unfold PoseidonBn254.permuteFirst
  simp only []
  have h8 : ∀ nP : Nat, PoseidonBn254.fullRounds + nP = (7 + nP) + 1 := by
    intro nP
    unfold PoseidonBn254.fullRounds
    omega
  rw [h8, List.range_succ, List.foldl_append]
  exact getElem!_zero_lt _ modulus_pos _ (round_lt _ _ _ _ _ _)

theorem poseidon_lt (xs : List (BoundedNat (2^256))) :
    (_root_.Poseidon.poseidon_bn254 xs).val < PoseidonBn254.fieldModulus := by
  show ((PoseidonBn254.poseidonBn254 (xs.map (·.val))).getD 0) % 2^256 < _
  unfold PoseidonBn254.poseidonBn254
  cases PoseidonBn254.abortCode (xs.map (·.val)) with
  | some c => exact modulus_pos
  | none => exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (permuteFirst_lt _)

/-- `poseidon_bn254` returns on 1 to 16 canonical elements (`sui::poseidon` `EEmptyInput`, `ETooManyInputs`,
`ENonCanonicalInput`). -/
theorem poseidon_aborts (xs : List (BoundedNat (2^256))) (hne : xs ≠ []) (hlen : xs.length ≤ 16)
    (hall : ∀ x ∈ xs, x.val < PoseidonBn254.fieldModulus) : _root_.Poseidon.poseidon_bn254.aborts xs = false := by
  unfold _root_.Poseidon.poseidon_bn254.aborts PoseidonBn254.poseidonBn254
  have hc : PoseidonBn254.abortCode (xs.map (·.val)) = none := by
    unfold PoseidonBn254.abortCode PoseidonBn254.maxInputs
    have h1 : (xs.map (·.val)).isEmpty = false := by simpa using hne
    have h2 : ¬ (xs.map (·.val)).length > 16 := by simpa using hlen
    have h3 : (xs.map (·.val)).any (· ≥ PoseidonBn254.fieldModulus) = false := by
      rw [List.any_eq_false]
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      simpa using hall x hx
    simp [h1, h3, hlen]
  simp [hc]

theorem r_val : _root_.essey_v3_config.Domains.r.val = PoseidonBn254.fieldModulus :=
  _root_.essey_v3_config.Domains.large_uint_u256_21888242871839275222246405745257275088548364400416034343698204186575808495617_val

theorem dom_v4k_lt : _root_.essey_v4.Domains.dom_v4k.val < PoseidonBn254.fieldModulus := by
  unfold _root_.essey_v4.Domains.dom_v4k PoseidonBn254.fieldModulus
  rw [_root_.essey_v4.Domains.large_uint_u256_7310313288124216427_val]
  omega

/-- `inner_digest` (`outer.move:90-98`) as three chained hashes over 15, 15 and 4 words. -/
theorem inner_digest_eq (ws : List (BoundedNat (2^256))) (hlen : 34 ≤ ws.length) :
    inner_digest ws =
      _root_.Poseidon.poseidon_bn254 (_root_.Poseidon.poseidon_bn254 (_root_.Poseidon.poseidon_bn254
        (_root_.essey_v4.Domains.dom_v4k :: ws.take 15) :: (ws.drop 15).take 15) :: (ws.drop 30).take 4) := by
  unfold inner_digest
  rw [slice_eq ws 0 15 (by decide) (by show 15 ≤ ws.length; omega),
    slice_eq ws 15 30 (by decide) (by show 30 ≤ ws.length; omega),
    slice_eq ws 30 34 (by decide) (by show 34 ≤ ws.length; omega)]
  rfl

/-- `inner_digest` returns on at least 34 canonical words. -/
theorem inner_digest_aborts (ws : List (BoundedNat (2^256))) (hlen : 34 ≤ ws.length)
    (hall : ∀ x ∈ ws, x.val < PoseidonBn254.fieldModulus) : inner_digest.aborts ws = .NoAbort := by
  have ha : _root_.Poseidon.poseidon_bn254.aborts (_root_.essey_v4.Domains.dom_v4k :: ws.take 15) = false :=
    poseidon_aborts _ (by simp) (by simp; omega) (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact dom_v4k_lt
      · exact hall x (List.mem_of_mem_take hx))
  have hb : _root_.Poseidon.poseidon_bn254.aborts (_root_.Poseidon.poseidon_bn254
      (_root_.essey_v4.Domains.dom_v4k :: ws.take 15) :: (ws.drop 15).take 15) = false :=
    poseidon_aborts _ (by simp) (by simp; omega) (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact poseidon_lt _
      · exact hall x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
  have hc : _root_.Poseidon.poseidon_bn254.aborts (_root_.Poseidon.poseidon_bn254 (_root_.Poseidon.poseidon_bn254
      (_root_.essey_v4.Domains.dom_v4k :: ws.take 15) :: (ws.drop 15).take 15) :: (ws.drop 30).take 4) = false :=
    poseidon_aborts _ (by simp) (by simp; omega) (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact poseidon_lt _
      · exact hall x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
  unfold inner_digest.aborts
  rw [slice_aborts ws 0 15 (by decide) (by show 15 ≤ ws.length; omega),
    slice_aborts ws 15 30 (by decide) (by show 30 ≤ ws.length; omega),
    slice_aborts ws 30 34 (by decide) (by show 34 ≤ ws.length; omega),
    slice_eq ws 0 15 (by decide) (by show 15 ≤ ws.length; omega),
    slice_eq ws 15 30 (by decide) (by show 30 ≤ ws.length; omega),
    slice_eq ws 30 34 (by decide) (by show 34 ≤ ws.length; omega)]
  simp only [_root_.essey_v4.Domains.dom_v4k.aborts]
  rw [if_neg, if_neg, if_neg]
  all_goals first
    | exact Bool.eq_false_iff.mp ha
    | exact Bool.eq_false_iff.mp hb
    | exact Bool.eq_false_iff.mp hc

def u64 (n : Nat) : BoundedNat (2^64) := ⟨n % 2^64, Nat.mod_lt _ (by decide)⟩

/-- Word `k` of a plaintext: `be32(p, k * 32)` (`outer.move:85`). -/
def word (p : List (BoundedNat (2^8))) (k : Nat) : BoundedNat (2^256) := be32 p (u64 (k * 32))

/-- The 34 words `matches` reads (`outer.move:85`), in order. -/
def words (p : List (BoundedNat (2^8))) : List (BoundedNat (2^256)) := (List.range 34).map (word p)

theorem mul32 (i : BoundedNat (2^64)) : BoundedNat.mul i (32 : BoundedNat (2^64)) = u64 (i.val * 32) := by
  apply BoundedNat.ext
  simp [BoundedNat.mul, u64]
  rfl

/-- The `tabulate!` of `outer.move:85`: the loop appends words `i..33` and hands the vector to the tail. -/
theorem matches_loop (p : List (BoundedNat (2^8))) (h1 : BoundedNat (2^256)) :
    ∀ (n : Nat) (i : BoundedNat (2^64)) (acc : List (BoundedNat (2^256))), 34 - i.val ≤ n → i.val ≤ 34 →
      matches_.while_0 i acc p h1 =
        matches_.while_0.after 0 (acc ++ (List.range' i.val (34 - i.val)).map (word p)) h1 := by
  intro n
  induction n with
  | zero =>
    intro i acc hn hi
    rw [matches_.while_0.eq_1]
    have hlt : BoundedNat.lt i (34 : BoundedNat (2^64)) = false := nat_blt_eq_false (by show ¬ i.val < 34; omega)
    have h0 : 34 - i.val = 0 := by omega
    simp [hlt, h0]
    rfl
  | succ n ih =>
    intro i acc hn hi
    rw [matches_.while_0.eq_1]
    cases hlt : BoundedNat.lt i (34 : BoundedNat (2^64))
    · have hge : 34 ≤ i.val := u64_lt_false hlt
      have h0 : 34 - i.val = 0 := by omega
      simp [h0]
      rfl
    · have hi' : i.val < 34 := u64_lt_true hlt
      have hs : 34 - i.val = (34 - (i.val + 1)) + 1 := by omega
      simp only [if_true, Prover.Mutation.Mutation.val_ofLocal]
      rw [ih _ _ (by rw [u64_add_one_val i (by omega)]; omega) (by rw [u64_add_one_val i (by omega)]; omega),
        u64_add_one_val i (by omega), hs, List.range'_succ, mul32]
      simp [_root_.MoveVector.push_back, word]

/-- The `all!` of `outer.move:86`: every word from `j` on is below `r`. -/
theorem labeled_loop (ws : List (BoundedNat (2^256))) (len : BoundedNat (2^64)) :
    ∀ (n : Nat) (j : BoundedNat (2^64)), len.val - j.val ≤ n →
      (matches_.labeled_0.while_0 j ws len = true ↔
        ∀ k, j.val ≤ k → k < len.val → (ws.getD k default).val < _root_.essey_v3_config.Domains.r.val) := by
  have hl := len.property
  intro n
  induction n with
  | zero =>
    intro j hn
    rw [matches_.labeled_0.while_0.eq_1]
    have hlt : BoundedNat.lt j len = false := nat_blt_eq_false (by omega)
    simp only [hlt, Bool.false_eq_true, if_false, matches_.labeled_0.while_0.after, true_iff]
    intro k h1 h2
    omega
  | succ n ih =>
    intro j hn
    rw [matches_.labeled_0.while_0.eq_1]
    cases hlt : BoundedNat.lt j len
    · have := u64_lt_false hlt
      simp only [Bool.false_eq_true, if_false, matches_.labeled_0.while_0.after, true_iff]
      intro k h1 h2
      omega
    · have hj : j.val < len.val := u64_lt_true hlt
      simp only [if_true]
      cases hx : BoundedNat.lt (_root_.MoveVector.borrow (BoundedNat (2^256)) ws j) _root_.essey_v3_config.Domains.r
      · simp only [Bool.not_false, if_true, Bool.false_eq_true, false_iff]
        intro hall
        have hlt' : BoundedNat.lt (_root_.MoveVector.borrow (BoundedNat (2^256)) ws j)
            _root_.essey_v3_config.Domains.r = true := nat_blt_eq_true (hall j.val (Nat.le_refl _) hj)
        rw [hlt'] at hx
        cases hx
      · simp only [Bool.not_true, Bool.false_eq_true, if_false]
        rw [ih _ (by rw [u64_add_one_val j (by omega)]; omega), u64_add_one_val j (by omega)]
        have hxv : (ws.getD j.val default).val < _root_.essey_v3_config.Domains.r.val := by
          simpa [BoundedNat.lt] using hx
        constructor
        · intro hall k h1 h2
          by_cases hk : k = j.val
          · rw [hk]; exact hxv
          · exact hall k (by omega) h2
        · intro hall k h1 h2
          exact hall k (by omega) h2

theorem words_length (p : List (BoundedNat (2^8))) : (words p).length = 34 := by
  simp [words]

theorem u256_eq_true {a b : BoundedNat (2^256)} : BoundedNat.eq a b = true ↔ a = b := by
  constructor
  · intro h
    exact BoundedNat.ext (Nat.eq_of_beq_eq_true h)
  · intro h
    rw [h]
    exact Nat.beq_refl _

/-- F5. `matches` (`outer.move:81-87`) is true exactly for a plaintext of 1088 bytes whose 34 big-endian words are all
below `r` and whose `inner_digest` is `h1`. -/
theorem matches_iff (plain : _root_.MoveOption.MoveOption (List (BoundedNat (2^8)))) (h1 : BoundedNat (2^256)) :
    matches_ plain h1 = true ↔
      _root_.MoveOption.is_none (List (BoundedNat (2^8))) plain = false ∧
      (_root_.MoveVector.length (BoundedNat (2^8))
        (_root_.MoveOption.borrow (List (BoundedNat (2^8))) plain)).val = 1088 ∧
      (∀ x ∈ words (_root_.MoveOption.borrow (List (BoundedNat (2^8))) plain),
        x.val < _root_.essey_v3_config.Domains.r.val) ∧
      inner_digest (words (_root_.MoveOption.borrow (List (BoundedNat (2^8))) plain)) = h1 := by
  unfold matches_
  cases hn : _root_.MoveOption.is_none (List (BoundedNat (2^8))) plain
  · simp only [Bool.false_eq_true, if_false, true_and]
    generalize _root_.MoveOption.borrow (List (BoundedNat (2^8))) plain = p
    cases hl : BoundedNat.neq (_root_.MoveVector.length (BoundedNat (2^8)) p) (1088 : BoundedNat (2^64))
    · have hlv : (_root_.MoveVector.length (BoundedNat (2^8)) p).val = 1088 := by
        have hb : Nat.beq (_root_.MoveVector.length (BoundedNat (2^8)) p).val (1088 : BoundedNat (2^64)).val = true := by
          simpa [BoundedNat.neq] using hl
        exact Nat.eq_of_beq_eq_true hb
      simp only [Bool.false_eq_true, if_false, hlv, true_and]
      have hloop := matches_loop p h1 34 0 [] (by show 34 - 0 ≤ 34; omega) (by show 0 ≤ 34; omega)
      have hr : (List.range' (0 : BoundedNat (2^64)).val (34 - (0 : BoundedNat (2^64)).val)).map (word p) = words p := by
        show (List.range' 0 34).map (word p) = words p
        rw [← List.range_eq_range']
        rfl
      rw [hloop, List.nil_append, hr]
      unfold matches_.while_0.after matches_.labeled_0
      have hlen : (_root_.MoveVector.length (BoundedNat (2^256)) (words p)).val = 34 := by
        rw [_root_.MoveVector.length_val_of_lt _ (by rw [words_length]; decide), words_length]
      have hall := labeled_loop (words p) (_root_.MoveVector.length (BoundedNat (2^256)) (words p)) 34 0
        (by rw [hlen]; show 34 - 0 ≤ 34; omega)
      have hmem : (∀ k, (0 : BoundedNat (2^64)).val ≤ k →
          k < (_root_.MoveVector.length (BoundedNat (2^256)) (words p)).val →
          ((words p).getD k default).val < _root_.essey_v3_config.Domains.r.val) ↔
          ∀ x ∈ words p, x.val < _root_.essey_v3_config.Domains.r.val := by
        rw [hlen]
        constructor
        · intro h x hx
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
          have := h k (Nat.zero_le _) (by rw [words_length] at hk; exact hk)
          simpa [List.getD_eq_getElem?_getD, hk] using this
        · intro h k _ hk
          have hk' : k < (words p).length := by rw [words_length]; exact hk
          have := h _ (List.getElem_mem hk')
          simpa [List.getD_eq_getElem?_getD, hk'] using this
      cases hlab : matches_.labeled_0.while_0 0 (words p) (_root_.MoveVector.length (BoundedNat (2^256)) (words p))
      · simp only [hlab, Bool.false_eq_true, if_false, false_iff]
        intro ⟨hx, _⟩
        rw [← hmem, ← hall, hlab] at hx
        cases hx
      · simp only [hlab, if_true]
        rw [u256_eq_true]
        constructor
        · intro hd
          exact ⟨hmem.mp (hall.mp hlab), hd⟩
        · intro ⟨_, hd⟩
          exact hd
    · have hlv : (_root_.MoveVector.length (BoundedNat (2^8)) p).val ≠ 1088 := by
        intro he
        simp [BoundedNat.neq, he] at hl
        revert hl
        decide
      simp [hlv]
  · simp

theorem labeled_aborts_loop (ws : List (BoundedNat (2^256))) (len : BoundedNat (2^64)) (h1 : BoundedNat (2^256))
    (hlen : len.val = ws.length) (h34 : 34 ≤ ws.length) :
    ∀ (n : Nat) (j : BoundedNat (2^64)), len.val - j.val ≤ n →
      (∀ k, k < j.val → (ws.getD k default).val < _root_.essey_v3_config.Domains.r.val) →
      matches_.aborts.labeled_0.while_0 j ws len h1 ws = .NoAbort := by
  have hl := len.property
  have hend : ∀ j : BoundedNat (2^64), len.val ≤ j.val →
      (∀ k, k < j.val → (ws.getD k default).val < _root_.essey_v3_config.Domains.r.val) →
      matches_.aborts.while_0.after.cont_1 h1 ws true = .NoAbort := by
    intro j hj hall
    unfold matches_.aborts.while_0.after.cont_1
    have hd : inner_digest.aborts ws = .NoAbort := by
      apply inner_digest_aborts ws h34
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      have := hall k (by omega)
      rw [r_val] at this
      simpa [List.getD_eq_getElem?_getD, hk] using this
    simp [hd, matches_.aborts.while_0.after.cont_0]
  intro n
  induction n with
  | zero =>
    intro j hn hall
    rw [matches_.aborts.labeled_0.while_0.eq_1]
    have hlt : BoundedNat.lt j len = false := nat_blt_eq_false (by omega)
    simp only [matches_.aborts.labeled_0.while_0_step, hlt, Bool.false_eq_true, if_false,
      matches_.aborts.labeled_0.while_0.after]
    exact hend j (by omega) hall
  | succ n ih =>
    intro j hn hall
    rw [matches_.aborts.labeled_0.while_0.eq_1]
    cases hlt : BoundedNat.lt j len
    · have := u64_lt_false hlt
      simp only [matches_.aborts.labeled_0.while_0_step, hlt, Bool.false_eq_true, if_false,
        matches_.aborts.labeled_0.while_0.after]
      exact hend j this hall
    · have hj : j.val < len.val := u64_lt_true hlt
      have h3 : _root_.MoveVector.borrow.aborts (BoundedNat (2^256)) ws j = false := by
        simp [_root_.MoveVector.borrow.aborts]
        omega
      have h4 := u64_add_aborts j 1 (by show j.val + 1 < 2^64; omega)
      cases hx : BoundedNat.lt (_root_.MoveVector.borrow (BoundedNat (2^256)) ws j) _root_.essey_v3_config.Domains.r
      · simp only [matches_.aborts.labeled_0.while_0_step, hlt, h3, hx, if_true, Bool.false_eq_true, if_false,
          _root_.essey_v3_config.Domains.r.aborts, Bool.not_false, matches_.aborts.while_0.after.cont_1,
          matches_.aborts.while_0.after.cont_0]
      · simp only [matches_.aborts.labeled_0.while_0_step, hlt, h3, h4, hx, if_true, Bool.false_eq_true, if_false,
          _root_.essey_v3_config.Domains.r.aborts, Bool.not_true]
        apply ih _ (by rw [u64_add_one_val j (by omega)]; omega)
        intro k hk
        rw [u64_add_one_val j (by omega)] at hk
        by_cases hkj : k = j.val
        · rw [hkj]
          simpa [BoundedNat.lt] using hx
        · exact hall k (by omega)

theorem matches_aborts_loop (p : List (BoundedNat (2^8))) (h1 : BoundedNat (2^256)) (hp : 1088 ≤ p.length) :
    ∀ (n : Nat) (i : BoundedNat (2^64)) (acc : List (BoundedNat (2^256))), 34 - i.val ≤ n → i.val ≤ 34 →
      acc.length = i.val → matches_.aborts.while_0 i acc p h1 = .NoAbort := by
  have hend : ∀ (i : BoundedNat (2^64)) (acc : List (BoundedNat (2^256))), acc.length = 34 →
      matches_.aborts.while_0.after i acc h1 = .NoAbort := by
    intro i acc hacc
    unfold matches_.aborts.while_0.after
    have hlen : (_root_.MoveVector.length (BoundedNat (2^256)) acc).val = acc.length :=
      _root_.MoveVector.length_val_of_lt _ (by rw [hacc]; decide)
    exact labeled_aborts_loop acc _ h1 hlen (by omega) _ 0 (Nat.le_refl _) (fun k hk => absurd hk (Nat.not_lt_zero k))
  intro n
  induction n with
  | zero =>
    intro i acc hn hi hacc
    rw [matches_.aborts.while_0.eq_1]
    have hlt : BoundedNat.lt i (34 : BoundedNat (2^64)) = false := nat_blt_eq_false (by show ¬ i.val < 34; omega)
    simp only [matches_.aborts.while_0_step, hlt, Bool.false_eq_true, if_false]
    exact hend i acc (by omega)
  | succ n ih =>
    intro i acc hn hi hacc
    rw [matches_.aborts.while_0.eq_1]
    cases hlt : BoundedNat.lt i (34 : BoundedNat (2^64))
    · have hge : 34 ≤ i.val := u64_lt_false hlt
      simp only [matches_.aborts.while_0_step, hlt, Bool.false_eq_true, if_false]
      exact hend i acc (by omega)
    · have hi' : i.val < 34 := u64_lt_true hlt
      have h32 : (32 : BoundedNat (2^64)).val = 32 := rfl
      have h1' : BoundedNat.mul_aborts i (32 : BoundedNat (2^64)) = false :=
        BoundedNat.mul_aborts_eq_false_of_lt i 32 (by rw [h32]; omega)
      have hmv : (BoundedNat.mul i (32 : BoundedNat (2^64))).val = i.val * 32 := by
        rw [mul32]
        show i.val * 32 % 2^64 = i.val * 32
        exact Nat.mod_eq_of_lt (by omega)
      have h2 : be32.aborts p (BoundedNat.mul i (32 : BoundedNat (2^64))) = .NoAbort :=
        be32_aborts p _ (by rw [hmv]; omega) (by rw [hmv]; omega)
      have h4 := u64_add_aborts i 1 (by show i.val + 1 < 2^64; omega)
      simp only [matches_.aborts.while_0_step, hlt, h1', h2, h4, if_true, Bool.false_eq_true, if_false]
      apply ih _ _ (by rw [u64_add_one_val i (by omega)]; omega) (by rw [u64_add_one_val i (by omega)]; omega)
      rw [u64_add_one_val i (by omega)]
      simp [_root_.MoveVector.push_back, hacc]

/-- F5, abort half. `matches` (`outer.move:81-87`) aborts for no input: the index bounds follow from the length
test, and the hashes run only on canonical words. -/
theorem matches_aborts (plain : _root_.MoveOption.MoveOption (List (BoundedNat (2^8)))) (h1 : BoundedNat (2^256)) :
    matches_.aborts plain h1 = .NoAbort := by
  unfold matches_.aborts
  simp only [_root_.MoveOption.is_none.aborts]
  cases hn : _root_.MoveOption.is_none (List (BoundedNat (2^8))) plain
  · have hb : _root_.MoveOption.borrow.aborts (List (BoundedNat (2^8))) plain = .NoAbort := by
      unfold _root_.MoveOption.borrow.aborts _root_.MoveOption.is_some
      unfold _root_.MoveOption.is_none at hn
      cases hv : plain.vec with
      | nil => simp [hv] at hn
      | cons a l =>
        have h0 : (0 : BoundedNat (2^64)).val = 0 := rfl
        simp [_root_.MoveVector.borrow.aborts, h0]
    simp only [hb, Bool.false_eq_true, if_false]
    generalize _root_.MoveOption.borrow (List (BoundedNat (2^8))) plain = p
    cases hl : BoundedNat.neq (_root_.MoveVector.length (BoundedNat (2^8)) p) (1088 : BoundedNat (2^64))
    · have hlv : (_root_.MoveVector.length (BoundedNat (2^8)) p).val = 1088 := by
        have hb : Nat.beq (_root_.MoveVector.length (BoundedNat (2^8)) p).val (1088 : BoundedNat (2^64)).val = true := by
          simpa [BoundedNat.neq] using hl
        exact Nat.eq_of_beq_eq_true hb
      have hp : 1088 ≤ p.length := by
        have := _root_.MoveVector.length_val_le p
        omega
      simp only [Bool.false_eq_true, if_false]
      exact matches_aborts_loop p h1 hp 34 0 [] (by show 34 - 0 ≤ 34; omega) (by show 0 ≤ 34; omega) rfl
    · simp
  · simp

/-- F5, word value. Word `k` of a 1088-byte plaintext is the big-endian value of bytes `32k..32k+31`. -/
theorem word_val (p : List (BoundedNat (2^8))) (k : Nat) (hk : k < 34) (hp : 1088 ≤ p.length) :
    (word p k).val = beFold ((p.drop (32 * k)).take 32) 0 := by
  have hu : (u64 (k * 32)).val = k * 32 := Nat.mod_eq_of_lt (by omega)
  unfold word
  rw [be32_val p _ (by rw [hu]; omega) (by rw [hu]; omega), hu, Nat.mul_comm]

end Proofs.FaultInner
