import seal_.Bf_hmac_encryption
import Proofs.FaultInner

/-! Seal's `decrypt` (`bf_hmac_encryption.move`) hands back the world it was given. The model threads the world
through `decrypt` only because the hash natives take it; every loop on the way is a counting loop, so each is
unrolled by induction on the distance to its bound. No BLS12-381 native is unfolded. -/
namespace Proofs.FaultSeal

open Proofs.FaultInner seal_.Bf_hmac_encryption

theorem stop_lt {i len : BoundedNat (2^64)} (hn : len.val - i.val ≤ 0) : BoundedNat.lt i len = false :=
  nat_blt_eq_false (by omega)

theorem step_le {i len : BoundedNat (2^64)} {n : Nat} (hlt : BoundedNat.lt i len = true)
    (hn : len.val - i.val ≤ n + 1) : len.val - (BoundedNat.add i 1).val ≤ n := by
  have hi := u64_lt_true hlt
  have hl := len.property
  rw [u64_add_one_val i (by omega)]
  omega

/-- `kdf::kdf` ends in `sha3_256`, which returns its world. -/
theorem kdf_world (a : _root_.Group_ops.Element _root_.Bls12381.GT) (b : _root_.Group_ops.Element _root_.Bls12381.G2)
    (c : _root_.Group_ops.Element _root_.Bls12381.G1) (d : Address) (e : BoundedNat (2^8)) (w : World) :
    (_root_.seal_.Kdf.kdf a b c d e w).2 = w := rfl

/-- `hmac256ctr::mac` ends in `hmac_sha3_256`, which returns its world. -/
theorem mac_world (k aux ct : List (BoundedNat (2^8))) (w : World) : (_root_.seal_.Hmac256ctr.mac k aux ct w).2 = w :=
  rfl

theorem hmac_loop_world : ∀ (n : Nat) (i len : BoundedNat (2^64)), len.val - i.val ≤ n → ∀ ks ctr blk acc w ct key w0,
    (_root_.seal_.Hmac256ctr.decrypt.while_0 ks ctr i blk acc w ct len key w0).2 = w := by
  intro n
  induction n with
  | zero =>
    intro i len hn ks ctr blk acc w ct key w0
    rw [_root_.seal_.Hmac256ctr.decrypt.while_0.eq_1]
    simp only [stop_lt hn, Bool.false_eq_true, if_false]
    rfl
  | succ n ih =>
    intro i len hn ks ctr blk acc w ct key w0
    rw [_root_.seal_.Hmac256ctr.decrypt.while_0.eq_1]
    cases hlt : BoundedNat.lt i len
    · simp only [Bool.false_eq_true, if_false]
      rfl
    · simp only [if_true]
      split <;> exact ih _ _ (step_le hlt hn) _ _ _ _ _ _ _ _

/-- `hmac256ctr::decrypt` returns the world it was given. -/
theorem hmac_decrypt_world (ct m aad key : List (BoundedNat (2^8))) (w : World) :
    (_root_.seal_.Hmac256ctr.decrypt ct m aad key w).2 = w := by
  unfold _root_.seal_.Hmac256ctr.decrypt
  simp only [mac_world]
  split
  · rfl
  · exact hmac_loop_world _ _ _ (Nat.le_refl _) _ _ _ _ _ _ _ _

theorem derive_key_loop_1_world : ∀ (n : Nat) (i len : BoundedNat (2^64)), len.val - i.val ≤ n → ∀ acc svcs w,
    (derive_key.while_1 acc i svcs len w).2 = w := by
  intro n
  induction n with
  | zero =>
    intro i len hn acc svcs w
    rw [derive_key.while_1.eq_1]
    simp only [stop_lt hn, Bool.false_eq_true, if_false]
    rfl
  | succ n ih =>
    intro i len hn acc svcs w
    rw [derive_key.while_1.eq_1]
    cases hlt : BoundedNat.lt i len
    · simp only [Bool.false_eq_true, if_false]
      rfl
    · simp only [if_true]
      apply ih _ _ (step_le hlt hn)

theorem derive_key_loop_0_world : ∀ (n : Nat) (i len : BoundedNat (2^64)), len.val - i.val ≤ n → ∀ acc shares e w,
    (derive_key.while_0 acc i shares e len w).2 = w := by
  intro n
  induction n with
  | zero =>
    intro i len hn acc shares e w
    rw [derive_key.while_0.eq_1]
    simp only [stop_lt hn, Bool.false_eq_true, if_false]
    exact derive_key_loop_1_world _ _ _ (Nat.le_refl _) _ _ _
  | succ n ih =>
    intro i len hn acc shares e w
    rw [derive_key.while_0.eq_1]
    cases hlt : BoundedNat.lt i len
    · simp only [Bool.false_eq_true, if_false]
      exact derive_key_loop_1_world _ _ _ (Nat.le_refl _) _ _ _
    · simp only [if_true]
      apply ih _ _ (step_le hlt hn)

/-- `derive_key` returns the world it was given. -/
theorem derive_key_world (p : KeyPurpose) (k : List (BoundedNat (2^8))) (e : EncryptedObject) (w : World) :
    (derive_key p k e w).2 = w := by
  unfold derive_key
  exact derive_key_loop_0_world _ _ _ (Nat.le_refl _) _ _ _ _

/-- The loop of `decrypt_remaining_shares_with_randomness`: `kdf` returns its world, so the world it threads stays
the one it was given. -/
theorem remaining_loop_world : ∀ (n : Nat) (i len : BoundedNat (2^64)), len.val - i.val ≤ n →
    ∀ acc eo r idxs pks gid w,
      (decrypt_remaining_shares_with_randomness.while_0 i acc w eo r idxs len pks gid w).2 = w := by
  intro n
  induction n with
  | zero =>
    intro i len hn acc eo r idxs pks gid w
    rw [decrypt_remaining_shares_with_randomness.while_0.eq_1]
    simp only [stop_lt hn, Bool.false_eq_true, if_false]
    rfl
  | succ n ih =>
    intro i len hn acc eo r idxs pks gid w
    rw [decrypt_remaining_shares_with_randomness.while_0.eq_1]
    cases hlt : BoundedNat.lt i len
    · simp only [Bool.false_eq_true, if_false]
      rfl
    · simp only [if_true]
      rw [kdf_world]
      exact ih _ _ (step_le hlt hn) _ _ _ _ _ _ _

theorem remaining_world (r : _root_.Group_ops.Element _root_.Bls12381.Scalar) (eo : EncryptedObject)
    (idxs : List (BoundedNat (2^64))) (pks : List (_root_.Group_ops.Element _root_.Bls12381.G2))
    (gid : _root_.Group_ops.Element _root_.Bls12381.G1) (w : World) :
    (decrypt_remaining_shares_with_randomness r eo idxs pks gid w).2 = w := by
  unfold decrypt_remaining_shares_with_randomness
  try simp only []
  split
  · exact remaining_loop_world _ _ _ (Nat.sub_le _ _) _ _ _ _ _ _ _
  · rfl

/-- The two loops of `decrypt_shares_with_derived_keys`, one inside the other. -/
theorem shares_loop_world : ∀ (n : Nat) (i len : BoundedNat (2^64)), len.val - i.val ≤ n →
    ∀ acc ipv vdks eo gid w,
      (decrypt_shares_with_derived_keys.while_0 i acc w ipv vdks eo len gid w).2 = w := by
  intro n
  induction n with
  | zero =>
    intro i len hn acc ipv vdks eo gid w
    rw [decrypt_shares_with_derived_keys.while_0.eq_1]
    simp only [stop_lt hn, Bool.false_eq_true, if_false]
    rfl
  | succ n ih =>
    intro i len hn acc ipv vdks eo gid w
    rw [decrypt_shares_with_derived_keys.while_0.eq_1]
    cases hlt : BoundedNat.lt i len
    · simp only [Bool.false_eq_true, if_false]
      rfl
    · simp only [if_true]
      have inner : ∀ (m : Nat) (j len2 : BoundedNat (2^64)), len2.val - j.val ≤ m →
          ∀ acc2 ipv vdks acc eo idx gid accm gt,
            (decrypt_shares_with_derived_keys.while_1 j acc2 w ipv i vdks acc eo len idx gid accm gt len2 w).2 = w := by
        intro m
        induction m with
        | zero =>
          intro j len2 hm acc2 ipv vdks acc eo idx gid accm gt
          rw [decrypt_shares_with_derived_keys.while_1.eq_1]
          simp only [stop_lt hm, Bool.false_eq_true, if_false]
          rw [decrypt_shares_with_derived_keys.while_1.after.eq_1]
          exact ih _ _ (step_le hlt hn) _ _ _ _ _ _
        | succ m ihm =>
          intro j len2 hm acc2 ipv vdks acc eo idx gid accm gt
          rw [decrypt_shares_with_derived_keys.while_1.eq_1]
          cases hlt2 : BoundedNat.lt j len2
          · simp only [Bool.false_eq_true, if_false]
            rw [decrypt_shares_with_derived_keys.while_1.after.eq_1]
            exact ih _ _ (step_le hlt hn) _ _ _ _ _ _
          · simp only [if_true]
            rw [kdf_world]
            exact ihm _ _ (step_le hlt2 hm) _ _ _ _ _ _ _ _ _
      exact inner _ _ _ (Nat.sub_le _ _) _ _ _ _ _ _ _ _ _

theorem shares_world (ipv : List (List (BoundedNat (2^64)))) (vdks : List VerifiedDerivedKey) (eo : EncryptedObject)
    (gid : _root_.Group_ops.Element _root_.Bls12381.G1) (w : World) :
    (decrypt_shares_with_derived_keys ipv vdks eo gid w).2 = w := by
  unfold decrypt_shares_with_derived_keys
  try simp only []
  split
  · exact shares_loop_world _ _ _ (Nat.sub_le _ _) _ _ _ _ _ _
  · rfl

theorem w9_world : ∀ (n : Nat) (i len : BoundedNat (2^64)), len.val - i.val ≤ n →
    ∀ acc a b c d e f g h w, (decrypt.while_9 acc i a b c d e f g h len w).2 = w := by
  have after : ∀ acc i b c d f w, (decrypt.while_9.after acc i b c d f w).2 = w := by
    intro acc i b c d f w
    unfold decrypt.while_9.after
    try simp only []
    split
    · rfl
    · simp only [hmac_decrypt_world]
  intro n
  induction n with
  | zero =>
    intro i len hn acc a b c d e f g h w
    rw [decrypt.while_9.eq_1]
    simp only [stop_lt hn, Bool.false_eq_true, if_false]
    exact after _ _ _ _ _ _ _
  | succ n ih =>
    intro i len hn acc a b c d e f g h w
    rw [decrypt.while_9.eq_1]
    cases hlt : BoundedNat.lt i len
    · simp only [Bool.false_eq_true, if_false]
      exact after _ _ _ _ _ _ _
    · simp only [if_true]
      exact ih _ _ (step_le hlt hn) _ _ _ _ _ _ _ _ _ _

theorem w8_world : ∀ (n : Nat) (i len : BoundedNat (2^64)), len.val - i.val ≤ n →
    ∀ acc a b c d e f g h k l m o p q w, (decrypt.while_8 acc i a b c d e f g h k l m o p q len w).2 = w := by
  have after : ∀ acc i a b c d e f g h k l m w, (decrypt.while_8.after acc i a b c d e f g h k l m w).2 = w := by
    intro acc i a b c d e f g h k l m w
    unfold decrypt.while_8.after
    try simp only []
    simp only [remaining_world]
    split
    · exact w9_world _ _ _ (Nat.sub_le _ _) _ _ _ _ _ _ _ _ _ _
    · rfl
  intro n
  induction n with
  | zero =>
    intro i len hn acc a b c d e f g h k l m o p q w
    rw [decrypt.while_8.eq_1]
    simp only [stop_lt hn, Bool.false_eq_true, if_false]
    exact after _ _ _ _ _ _ _ _ _ _ _ _ _ _
  | succ n ih =>
    intro i len hn acc a b c d e f g h k l m o p q w
    rw [decrypt.while_8.eq_1]
    cases hlt : BoundedNat.lt i len
    · simp only [Bool.false_eq_true, if_false]
      exact after _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · simp only [if_true]
      exact ih _ _ (step_le hlt hn) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem w7_world : ∀ (n : Nat) (i len : BoundedNat (2^64)), len.val - i.val ≤ n →
    ∀ acc a b c d e f g h k l m o w, (decrypt.while_7 acc i a b c d e f g h k l m o len w).2 = w := by
  have after : ∀ acc i a b c d e f g h k l m w, (decrypt.while_7.after acc i a b c d e f g h k l m w).2 = w := by
    intro acc i a b c d e f g h k l m w
    unfold decrypt.while_7.after
    exact w8_world _ _ _ (Nat.sub_le _ _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro n
  induction n with
  | zero =>
    intro i len hn acc a b c d e f g h k l m o w
    rw [decrypt.while_7.eq_1]
    simp only [stop_lt hn, Bool.false_eq_true, if_false]
    exact after _ _ _ _ _ _ _ _ _ _ _ _ _ _
  | succ n ih =>
    intro i len hn acc a b c d e f g h k l m o w
    rw [decrypt.while_7.eq_1]
    cases hlt : BoundedNat.lt i len
    · simp only [Bool.false_eq_true, if_false]
      exact after _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · simp only [if_true]
      exact ih _ _ (step_le hlt hn) _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem w6_world : ∀ (n : Nat) (i len : BoundedNat (2^64)), len.val - i.val ≤ n →
    ∀ acc a b c d e f g h k l m o w, (decrypt.while_6 acc i a b c d e f g h k l m o len w).2 = w := by
  have after : ∀ acc i a b c d e f g h k l m o w, (decrypt.while_6.after acc i a b c d e f g h k l m o w).2 = w := by
    intro acc i a b c d e f g h k l m o w
    unfold decrypt.while_6.after
    try simp only []
    simp only [derive_key_world]
    split
    · rfl
    · split
      · rfl
      · exact w7_world _ _ _ (Nat.sub_le _ _) _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro n
  induction n with
  | zero =>
    intro i len hn acc a b c d e f g h k l m o w
    rw [decrypt.while_6.eq_1]
    simp only [stop_lt hn, Bool.false_eq_true, if_false]
    exact after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  | succ n ih =>
    intro i len hn acc a b c d e f g h k l m o w
    rw [decrypt.while_6.eq_1]
    cases hlt : BoundedNat.lt i len
    · simp only [Bool.false_eq_true, if_false]
      exact after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · simp only [if_true]
      exact ih _ _ (step_le hlt hn) _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem w5_world : ∀ (n : Nat) (i len : BoundedNat (2^64)), len.val - i.val ≤ n →
    ∀ acc st a b c d e f g h k l m o p w, (decrypt.while_5 acc st i a b c d e f g h k l m o len p w).2 = w := by
  have after : ∀ acc st i a b c d e f g h k l m o p w,
      (decrypt.while_5.after acc st i a b c d e f g h k l m o p w).2 = w := by
    intro acc st i a b c d e f g h k l m o p w
    unfold decrypt.while_5.after
    try simp only []
    split
    · rfl
    · exact w6_world _ _ _ (Nat.sub_le _ _) _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro n
  induction n with
  | zero =>
    intro i len hn acc st a b c d e f g h k l m o p w
    rw [decrypt.while_5.eq_1]
    simp only [stop_lt hn, Bool.false_eq_true, if_false]
    exact after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  | succ n ih =>
    intro i len hn acc st a b c d e f g h k l m o p w
    rw [decrypt.while_5.eq_1]
    cases hlt : BoundedNat.lt i len
    · simp only [Bool.false_eq_true, if_false]
      exact after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · simp only [if_true]
      exact ih _ _ (step_le hlt hn) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The loop over the derived keys (`decrypt.while_4`) and the loop over the services inside it (`while_10`). -/
theorem w4_world : ∀ (n : Nat) (i len : BoundedNat (2^64)), len.val - i.val ≤ n →
    ∀ acc a b c d e f g h k l m o w, (decrypt.while_4 acc i a b c d e f g h k l m len o w).2 = w := by
  have after : ∀ acc i a b c d e f g h k l m w, (decrypt.while_4.after acc i a b c d e f g h k l m w).2 = w := by
    intro acc i a b c d e f g h k l m w
    unfold decrypt.while_4.after
    try simp only []
    split
    · simp only [shares_world]
      exact w5_world _ _ _ (Nat.sub_le _ _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · rfl
  intro n
  induction n with
  | zero =>
    intro i len hn acc a b c d e f g h k l m o w
    rw [decrypt.while_4.eq_1]
    simp only [stop_lt hn, Bool.false_eq_true, if_false]
    exact after _ _ _ _ _ _ _ _ _ _ _ _ _ _
  | succ n ih =>
    intro i len hn acc a b c d e f g h k l m o w
    rw [decrypt.while_4.eq_1]
    cases hlt : BoundedNat.lt i len
    · simp only [Bool.false_eq_true, if_false]
      exact after _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · simp only [if_true]
      have inner : ∀ (m' : Nat) (j len2 : BoundedNat (2^64)), len2.val - j.val ≤ m' →
          ∀ acc2 a acc b c d e f g h k l m p q o,
            (decrypt.while_10 acc2 j a acc b c d e f g h k l m len p q len2 o i w).2 = w := by
        intro m'
        induction m' with
        | zero =>
          intro j len2 hm acc2 a acc b c d e f g h k l m p q o
          rw [decrypt.while_10.eq_1]
          simp only [stop_lt hm, Bool.false_eq_true, if_false]
          rw [decrypt.while_10.after.eq_1]
          split
          · exact ih _ _ (step_le hlt hn) _ _ _ _ _ _ _ _ _ _ _ _ _ _
          · rfl
        | succ m' ihm =>
          intro j len2 hm acc2 a acc b c d e f g h k l m p q o
          rw [decrypt.while_10.eq_1]
          cases hlt2 : BoundedNat.lt j len2
          · simp only [Bool.false_eq_true, if_false]
            rw [decrypt.while_10.after.eq_1]
            split
            · exact ih _ _ (step_le hlt hn) _ _ _ _ _ _ _ _ _ _ _ _ _ _
            · rfl
          · simp only [if_true]
            exact ihm _ _ (step_le hlt2 hm) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      exact inner _ _ _ (Nat.sub_le _ _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem w3_world : ∀ (n : Nat) (i len : BoundedNat (2^64)), len.val - i.val ≤ n →
    ∀ a b c d e f g h k l m p w, (decrypt.while_3 i a b c d e f g h k l m len p w).2 = w := by
  have after : ∀ i a b c d e f g h k l m p w, (decrypt.while_3.after i a b c d e f g h k l m p w).2 = w := by
    intro i a b c d e f g h k l m p w
    unfold decrypt.while_3.after
    exact w4_world _ _ _ (Nat.sub_le _ _) _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro n
  induction n with
  | zero =>
    intro i len hn a b c d e f g h k l m p w
    rw [decrypt.while_3.eq_1]
    simp only [stop_lt hn, Bool.false_eq_true, if_false]
    exact after _ _ _ _ _ _ _ _ _ _ _ _ _ _
  | succ n ih =>
    intro i len hn a b c d e f g h k l m p w
    rw [decrypt.while_3.eq_1]
    cases hlt : BoundedNat.lt i len
    · simp only [Bool.false_eq_true, if_false]
      exact after _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · simp only [if_true]
      split
      · exact ih _ _ (step_le hlt hn) _ _ _ _ _ _ _ _ _ _ _ _ _
      · rfl

/-- `while_2` (key servers' public keys), `while_1` and `while_0` (the two `assert_all_unique` lists). -/
theorem w2_world : ∀ (n : Nat) (i len : BoundedNat (2^64)), len.val - i.val ≤ n →
    ∀ acc a b c d e f g h k l p w, (decrypt.while_2 acc i a b c d e f g h k l len p w).2 = w := by
  have after : ∀ acc i a b c d e f g h k l p w, (decrypt.while_2.after acc i a b c d e f g h k l p w).2 = w := by
    intro acc i a b c d e f g h k l p w
    unfold decrypt.while_2.after
    exact w3_world _ _ _ (Nat.sub_le _ _) _ _ _ _ _ _ _ _ _ _ _ _ _
  intro n
  induction n with
  | zero =>
    intro i len hn acc a b c d e f g h k l p w
    rw [decrypt.while_2.eq_1]
    simp only [stop_lt hn, Bool.false_eq_true, if_false]
    exact after _ _ _ _ _ _ _ _ _ _ _ _ _ _
  | succ n ih =>
    intro i len hn acc a b c d e f g h k l p w
    rw [decrypt.while_2.eq_1]
    cases hlt : BoundedNat.lt i len
    · simp only [Bool.false_eq_true, if_false]
      exact after _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · simp only [if_true]
      exact ih _ _ (step_le hlt hn) _ _ _ _ _ _ _ _ _ _ _ _ _

theorem w1_world : ∀ (n : Nat) (i len : BoundedNat (2^64)), len.val - i.val ≤ n →
    ∀ acc a b c d e f g h k l p w, (decrypt.while_1 acc i a b c d e f g h k l len p w).2 = w := by
  have after : ∀ acc i a b c d e f g h k l p w, (decrypt.while_1.after acc i a b c d e f g h k l p w).2 = w := by
    intro acc i a b c d e f g h k l p w
    unfold decrypt.while_1.after
    exact w2_world _ _ _ (Nat.sub_le _ _) _ _ _ _ _ _ _ _ _ _ _ _ _
  intro n
  induction n with
  | zero =>
    intro i len hn acc a b c d e f g h k l p w
    rw [decrypt.while_1.eq_1]
    simp only [stop_lt hn, Bool.false_eq_true, if_false]
    exact after _ _ _ _ _ _ _ _ _ _ _ _ _ _
  | succ n ih =>
    intro i len hn acc a b c d e f g h k l p w
    rw [decrypt.while_1.eq_1]
    cases hlt : BoundedNat.lt i len
    · simp only [Bool.false_eq_true, if_false]
      exact after _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · simp only [if_true]
      exact ih _ _ (step_le hlt hn) _ _ _ _ _ _ _ _ _ _ _ _ _

theorem w0_world : ∀ (n : Nat) (i len : BoundedNat (2^64)), len.val - i.val ≤ n →
    ∀ acc a b c d e f g h k l p w, (decrypt.while_0 acc i a b c d e f g h k len l p w).2 = w := by
  have after : ∀ acc i a b c d e f g h k l p w, (decrypt.while_0.after acc i a b c d e f g h k l p w).2 = w := by
    intro acc i a b c d e f g h k l p w
    unfold decrypt.while_0.after
    exact w1_world _ _ _ (Nat.sub_le _ _) _ _ _ _ _ _ _ _ _ _ _ _ _
  intro n
  induction n with
  | zero =>
    intro i len hn acc a b c d e f g h k l p w
    rw [decrypt.while_0.eq_1]
    simp only [stop_lt hn, Bool.false_eq_true, if_false]
    exact after _ _ _ _ _ _ _ _ _ _ _ _ _ _
  | succ n ih =>
    intro i len hn acc a b c d e f g h k l p w
    rw [decrypt.while_0.eq_1]
    cases hlt : BoundedNat.lt i len
    · simp only [Bool.false_eq_true, if_false]
      exact after _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · simp only [if_true]
      exact ih _ _ (step_le hlt hn) _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Gap 1. Seal's `decrypt` returns the world it was given, whatever the BLS12-381 natives under it return. -/
theorem decrypt_world (eo : EncryptedObject) (vdks : List VerifiedDerivedKey) (pks : List PublicKey) (w : World) :
    (decrypt eo vdks pks w).2 = w := by
  unfold decrypt
  try simp only []
  split
  · exact w0_world _ _ _ (Nat.sub_le _ _) _ _ _ _ _ _ _ _ _ _ _ _ _
  · rfl

end Proofs.FaultSeal
