import essey_v3_config.Fee_config
import Proofs.NatBool

/-! V1 over the generated model of `move/v3/config/sources/fee_config.move`. -/
namespace Proofs.FeeCfg

open essey_v3_config.Fee_config Proofs.NatBool

set_option linter.unusedSimpArgs false

section

variable (t : Type) [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t]

/-- V1: `acceptable` is true exactly for a non-zero claim that is the current commit, or the previous commit while
the clock is at or before `prev_valid_until_ms` (`fee_config.move:70-74`). -/
theorem acceptable_iff (cfg : FeeConfig t) (claimed : BoundedNat (2^256)) (clock : _root_.Clock.Clock) :
    acceptable t cfg claimed clock = true ↔
      claimed.val ≠ 0 ∧ (claimed.val = cfg.fee_commit.val ∨
        (claimed.val = cfg.prev_commit.val ∧ clock.timestamp_ms.val ≤ cfg.prev_valid_until_ms.val)) := by
  have v0 : (0 : BoundedNat (2^256)).val = 0 := rfl
  simp [acceptable, v0, _root_.Clock.timestamp_ms]

/-- `acceptable` never aborts. -/
theorem acceptable_no_abort (cfg : FeeConfig t) (claimed : BoundedNat (2^256)) (clock : _root_.Clock.Clock) :
    acceptable.aborts t cfg claimed clock = .NoAbort := by
  unfold acceptable.aborts
  simp only [_root_.Clock.timestamp_ms.aborts, acceptable.aborts.cont_0.cont_0.cont_0]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- V1: `accept` returns exactly when the claim is acceptable (`fee_config.move:76-80`). -/
theorem accept_returns_iff (cfg : FeeConfig t) (claimed : BoundedNat (2^256)) (clock : _root_.Clock.Clock) :
    accept.aborts t cfg claimed clock = .NoAbort ↔ acceptable t cfg claimed clock = true := by
  have v0 : (0 : BoundedNat (2^256)).val = 0 := rfl
  have hz := (acceptable_iff t cfg claimed clock)
  unfold accept.aborts
  rw [acceptable_no_abort]
  by_cases h0 : claimed.val = 0
  · have hf : acceptable t cfg claimed clock = false := by
      cases ha : acceptable t cfg claimed clock
      · rfl
      · exact absurd h0 (hz.mp ha).1
    simp [v0, h0, hf]
  · cases ha : acceptable t cfg claimed clock <;> simp [v0, h0, ha, beq_false_iff]

/-- V1: a returning `accept` hands back the claim. -/
theorem accept_value (cfg : FeeConfig t) (claimed : BoundedNat (2^256)) (clock : _root_.Clock.Clock)
    (h : acceptable t cfg claimed clock = true) : accept t cfg claimed clock = claimed := by
  have v0 : (0 : BoundedNat (2^256)).val = 0 := rfl
  have h0 := ((acceptable_iff t cfg claimed clock).mp h).1
  simp [accept, v0, h0, h]

/-- `update` (`fee_config.move:50-65`) returns exactly when the new commit is a non-zero field element, the grace is
at most 3,600,000 ms, the grace end fits a u64 and so does the next version. -/
theorem update_returns_iff (cap : FeeAdminCap) (cfg : Mutation (FeeConfig t)) (new_commit : BoundedNat (2^256))
    (grace_ms : BoundedNat (2^64)) (clock : _root_.Clock.Clock) (world : World) :
    update.aborts t cap cfg new_commit grace_ms clock world = .NoAbort ↔
      new_commit.val ≠ 0 ∧ new_commit.val < _root_.essey_v3_config.Domains.r.val ∧ grace_ms.val ≤ 3600000 ∧
        clock.timestamp_ms.val + grace_ms.val < 2^64 ∧ cfg.val.version.val + 1 < 2^64 := by
  have v0 : (0 : BoundedNat (2^256)).val = 0 := rfl
  have v1 : (1 : BoundedNat (2^64)).val = 1 := rfl
  have hg := large_uint_u64_3600000_val
  unfold update.aborts update.aborts.cont_0.cont_0.cont_0
  simp only [_root_.essey_v3_config.Domains.r.aborts, _root_.Clock.timestamp_ms.aborts, _root_.Clock.timestamp_ms]
  by_cases h0 : new_commit.val = 0
  · simp [v0, h0]
  · by_cases h1 : new_commit.val < _root_.essey_v3_config.Domains.r.val
    · by_cases h2 : grace_ms.val ≤ 3600000
      · by_cases h3 : clock.timestamp_ms.val + grace_ms.val < 2^64
        · have h3' : clock.timestamp_ms.val + grace_ms.val < 18446744073709551616 := h3
          by_cases h4 : cfg.val.version.val + 1 < 2^64
          · have h4' : cfg.val.version.val + 1 < 18446744073709551616 := h4
            simp [v0, v1, hg, h0, h1, h2, h3, h4, beq_false_iff, blt_false_iff, h3', h4', Nat.not_le.mpr h3',
              Nat.not_le.mpr h4']
          · have h4' : ¬ cfg.val.version.val + 1 < 18446744073709551616 := h4
            simp [v0, v1, hg, h0, h1, h2, h3, h4, beq_false_iff, blt_false_iff, h3', h4', Nat.not_le.mpr h3',
              Nat.le_of_not_lt h4']
        · have h3' : ¬ clock.timestamp_ms.val + grace_ms.val < 18446744073709551616 := h3
          simp [v0, v1, hg, h0, h1, h2, h3, beq_false_iff, blt_false_iff, h3', Nat.le_of_not_lt h3']
      · simp [v0, v1, hg, h0, h1, h2, beq_false_iff, blt_false_iff]
    · simp [v0, v1, hg, h0, h1, beq_false_iff, blt_false_iff]

/-- V1: what a returning `update` writes. The current commit moves to the previous slot, the grace ends
`grace_ms` after the clock (so at most 3,600,000 ms after it), and the version rises by exactly one. -/
theorem update_effect (cap : FeeAdminCap) (cfg : Mutation (FeeConfig t)) (new_commit : BoundedNat (2^256))
    (grace_ms : BoundedNat (2^64)) (clock : _root_.Clock.Clock) (world : World)
    (h : update.aborts t cap cfg new_commit grace_ms clock world = .NoAbort) :
    (update t cap cfg new_commit grace_ms clock world).1.val.fee_commit = new_commit ∧
      (update t cap cfg new_commit grace_ms clock world).1.val.prev_commit = cfg.val.fee_commit ∧
      (update t cap cfg new_commit grace_ms clock world).1.val.prev_valid_until_ms.val
        = clock.timestamp_ms.val + grace_ms.val ∧
      (update t cap cfg new_commit grace_ms clock world).1.val.prev_valid_until_ms.val
        ≤ clock.timestamp_ms.val + 3600000 ∧
      (update t cap cfg new_commit grace_ms clock world).1.val.version.val = cfg.val.version.val + 1 ∧
      (update t cap cfg new_commit grace_ms clock world).1.val.id = cfg.val.id := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := (update_returns_iff t cap cfg new_commit grace_ms clock world).mp h
  have v0 : (0 : BoundedNat (2^256)).val = 0 := rfl
  have v1 : (1 : BoundedNat (2^64)).val = 1 := rfl
  have hg := large_uint_u64_3600000_val
  have ha : (BoundedNat.add (_root_.Clock.timestamp_ms clock) grace_ms).val
      = clock.timestamp_ms.val + grace_ms.val := BoundedNat.add_val_of_no_overflow _ _ h3
  have hv : (BoundedNat.add cfg.val.version (1 : BoundedNat (2^64))).val = cfg.val.version.val + 1 :=
    BoundedNat.add_val_of_no_overflow _ _ (by rw [v1]; exact h4)
  simp [update, v0, hg, h0, h1, h2, ha, hv, beq_false_iff]

/-- What `pool::folded_fee_version` (`pool.move:815-820`) needs of a config: a version of at least 1, and at least 2
once a previous commit exists. `fee_config::create` writes version 1 and previous commit 0 (`fee_config.move:38-44`,
read from the source: `create` has no proof here). `update_keeps_inv` is the step. -/
def Inv (cfg : FeeConfig t) : Prop :=
  1 ≤ cfg.version.val ∧ (cfg.prev_commit.val ≠ 0 → 2 ≤ cfg.version.val)

/-- V1: `update` keeps `Inv`. -/
theorem update_keeps_inv (cap : FeeAdminCap) (cfg : Mutation (FeeConfig t)) (new_commit : BoundedNat (2^256))
    (grace_ms : BoundedNat (2^64)) (clock : _root_.Clock.Clock) (world : World) (hi : Inv t cfg.val)
    (h : update.aborts t cap cfg new_commit grace_ms clock world = .NoAbort) :
    Inv t (update t cap cfg new_commit grace_ms clock world).1.val := by
  obtain ⟨_, _, _, _, hv, _⟩ := update_effect t cap cfg new_commit grace_ms clock world h
  unfold Inv at hi ⊢
  rw [hv]
  omega

/-- V1: under `Inv`, a claim accepted on the grace branch (not the current commit) finds a version of at least 2, so
`v - 1` at `pool.move:818` does not underflow and is at least 1. -/
theorem grace_branch_version (cfg : FeeConfig t) (claimed : BoundedNat (2^256)) (clock : _root_.Clock.Clock)
    (hi : Inv t cfg) (h : acceptable t cfg claimed clock = true) (hne : claimed.val ≠ cfg.fee_commit.val) :
    2 ≤ (version t cfg).val := by
  obtain ⟨h0, h1⟩ := (acceptable_iff t cfg claimed clock).mp h
  rcases h1 with h1 | ⟨h1, _⟩
  · exact absurd h1 hne
  · exact hi.2 (by rw [← h1]; exact h0)

end

end Proofs.FeeCfg
