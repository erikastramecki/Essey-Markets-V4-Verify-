import essey_v4_membership.Membership
import Proofs.MembershipBase

/-! M5, M6, M8 of `membership.move`: what the functions that write a `PassKey` do to it, and the sequence
properties that follow. `Step` has one constructor per public function with a `&mut PassKey` parameter
(`formal/tools/check-step-complete-membership.sh` compares the two lists), and each constructor carries the
`PassAdminCap` the Move function demands. Lean-only: `PassKey` has private fields and the package has no spec
accessor. -/
namespace Proofs.MembershipKey

open essey_v4_membership.Membership Proofs.MembershipBase

theorem v16_1 : (1 : BoundedNat (2^16)).val = 1 := rfl

/-- The version gate `rotate`, `bump_epoch` and every proof check open with (`check_version`): it returns exactly on
a key at code version 1. -/
theorem check_version_iff (key : PassKey) : check_version.aborts key = .NoAbort ↔ key.code_version.val = 1 := by
  unfold check_version.aborts
  simp only [eq_dec, v16_1]
  by_cases h : key.code_version.val = 1 <;> simp [h]

/-- `bump_epoch` (membership.move:144-146) writes `epoch` and nothing else. -/
theorem bump_epoch_val (cap : PassAdminCap) (key : Mutation PassKey) :
    (bump_epoch cap key).val = { key.val with epoch := BoundedNat.add key.val.epoch 1 } := by
  unfold bump_epoch
  simp

/-- `bump_epoch` returns exactly when the epoch is below the u64 maximum. -/
theorem bump_epoch_returns_iff (cap : PassAdminCap) (key : Mutation PassKey) :
    bump_epoch.aborts cap key = .NoAbort ↔ key.val.code_version.val = 1 ∧ key.val.epoch.val + 1 < 2^64 := by
  unfold bump_epoch.aborts
  rw [← check_version_iff]
  cases hv : check_version.aborts key.val
  · simp only [add_aborts_iff, v64_1, true_and]
    by_cases h : key.val.epoch.val + 1 < 2^64 <;> simp [h]
  · simp

/-- M6: a `bump_epoch` that returns raises the epoch by exactly one. -/
theorem bump_epoch_epoch (cap : PassAdminCap) (key : Mutation PassKey)
    (h : bump_epoch.aborts cap key = .NoAbort) :
    (bump_epoch cap key).val.epoch.val = key.val.epoch.val + 1 := by
  have hlt := ((bump_epoch_returns_iff cap key).mp h).2
  rw [bump_epoch_val]
  show (BoundedNat.add key.val.epoch 1).val = _
  have := BoundedNat.add_val_of_no_overflow key.val.epoch (1 : BoundedNat (2^64)) (by rw [v64_1]; exact hlt)
  rw [v64_1] at this
  exact this

/-- What `rotate` checks before it writes (membership.move:130-132) and the version bound of line 136. -/
def RotateOk (key : PassKey) (ax ay : BoundedNat (2^256)) : Prop :=
  ax.val < R ∧ ay.val < R ∧ ¬ (ax.val = 0 ∧ ay.val = 1) ∧ on_curve ax ay = true ∧ key.version.val + 1 < 2^64

/-- A `rotate` that returns passed every check of `RotateOk`. -/
theorem rotate_checks (cap : Mutation PassAdminCap) (key : Mutation PassKey) (ax ay : BoundedNat (2^256))
    (world : World) (h : rotate.aborts cap key ax ay world = .NoAbort) : RotateOk key.val ax ay := by
  unfold rotate.aborts at h
  have hcv : check_version.aborts key.val = .NoAbort := by
    revert h
    cases check_version.aborts key.val <;> simp
  rw [hcv] at h
  dsimp only at h
  by_cases c1 : (if BoundedNat.lt ax RBig = true then BoundedNat.lt ay RBig else false) = true
  case neg => rw [if_neg c1] at h; cases h
  rw [if_pos c1] at h
  by_cases c2 : (!(if BoundedNat.eq ax 0 = true then BoundedNat.eq ay 1 else false)) = true
  case neg => rw [if_neg c2] at h; cases h
  rw [if_pos c2] at h
  cases hoc : on_curve.aborts ax ay with
  | Aborted c => rw [hoc] at h; cases h
  | NoAbort =>
    rw [hoc] at h
    dsimp only at h
    by_cases hc : on_curve ax ay = true
    case neg => rw [if_neg hc] at h; cases h
    rw [if_pos hc] at h
    simp only [lt_dec, r_val] at c1
    simp only [eq_dec, v256_0, v256_1] at c2
    have hax : ax.val < R := by
      by_cases hx : ax.val < R
      · exact hx
      · simp [hx] at c1
    have hay : ay.val < R := by
      by_cases hy : ay.val < R
      · exact hy
      · simp [hax, hy] at c1
    have hne : ¬ (ax.val = 0 ∧ ay.val = 1) := by
      intro hp
      simp [hp.1, hp.2] at c2
    refine ⟨hax, hay, hne, hc, ?_⟩
    unfold rotate.aborts.cont_0.cont_0.cont_0 at h
    simp only [add_aborts_iff, v64_1] at h
    by_cases hv : key.val.version.val + 1 < 2^64
    · exact hv
    · exfalso
      revert h
      simp only [Prover.Mutation.Mutation.val_set, hv, not_false_eq_true, decide_true, if_true]
      repeat' split
      all_goals simp

/-- M5: a `rotate` that returns stores the new point, raises the version by one and writes no other field
(membership.move:134-136). -/
theorem rotate_val (cap : Mutation PassAdminCap) (key : Mutation PassKey) (ax ay : BoundedNat (2^256))
    (world : World) (h : rotate.aborts cap key ax ay world = .NoAbort) :
    (rotate cap key ax ay world).2.1.val =
      { key.val with ax := ax, ay := ay, version := BoundedNat.add key.val.version 1 } := by
  obtain ⟨hax, hay, hne, hc, _⟩ := rotate_checks cap key ax ay world h
  have c1 : (if BoundedNat.lt ax RBig = true then BoundedNat.lt ay RBig else false) = true := by
    simp [lt_dec, r_val, hax, hay]
  have c2 : (!(if BoundedNat.eq ax 0 = true then BoundedNat.eq ay 1 else false)) = true := by
    simp only [eq_dec, v256_0, v256_1]
    by_cases a : ax.val = 0
    · by_cases b : ay.val = 1
      · exact absurd ⟨a, b⟩ hne
      · simp [a, b]
    · simp [a]
  unfold rotate
  dsimp only
  rw [if_pos c1, if_pos c2, if_pos hc]
  simp

/-- A `rotate` that returns found the key at code version 1. -/
theorem rotate_version_gate (cap : Mutation PassAdminCap) (key : Mutation PassKey) (ax ay : BoundedNat (2^256))
    (world : World) (h : rotate.aborts cap key ax ay world = .NoAbort) : key.val.code_version.val = 1 := by
  unfold rotate.aborts at h
  rw [← check_version_iff]
  revert h
  cases check_version.aborts key.val <;> simp

/-- A `rotate` that returns raises the version by exactly one. -/
theorem rotate_version (cap : Mutation PassAdminCap) (key : Mutation PassKey) (ax ay : BoundedNat (2^256))
    (world : World) (h : rotate.aborts cap key ax ay world = .NoAbort) :
    (rotate cap key ax ay world).2.1.val.version.val = key.val.version.val + 1 := by
  have hv := (rotate_checks cap key ax ay world h).2.2.2.2
  rw [rotate_val cap key ax ay world h]
  show (BoundedNat.add key.val.version 1).val = _
  have := BoundedNat.add_val_of_no_overflow key.val.version (1 : BoundedNat (2^64)) (by rw [v64_1]; exact hv)
  rw [v64_1] at this
  exact this

/-- The issuer key `rotate` files under the cap (membership.move:133): the point and its negation share the entry
with the smaller x coordinate. -/
noncomputable def canonicalIssuer (ax ay : BoundedNat (2^256)) : IssuerKey :=
  { ax := _root_.U256.min ax (BoundedNat.sub RBig ax), ay := ay }

/-- `claim_issuer_key` (membership.move:139-142) returns exactly when no field is filed under the cap for the
issuer key, or the field read as a `u8` equals `role`. -/
theorem claim_issuer_key_returns_iff (cap : Mutation PassAdminCap) (issuer : IssuerKey) (role : BoundedNat (2^8))
    (world : World) :
    claim_issuer_key.aborts cap issuer role world = .NoAbort ↔
      (_root_.Dynamic_field.has IssuerKey cap.val.id issuer world).1 = false ∨
        (_root_.Dynamic_field.borrow.aborts IssuerKey (BoundedNat (2^8)) cap.val.id issuer world = false ∧
          (_root_.Dynamic_field.borrow IssuerKey (BoundedNat (2^8)) cap.val.id issuer world).1.val = role.val) := by
  have hadd : _root_.Dynamic_field.add.aborts IssuerKey (BoundedNat (2^8)) cap.val.id issuer role world =
      (_root_.Dynamic_field.has IssuerKey cap.val.id issuer world).1 := rfl
  have hw : (_root_.Dynamic_field.has IssuerKey cap.val.id issuer world).2 = world := rfl
  unfold claim_issuer_key.aborts
  cases hh : _root_.Dynamic_field.has IssuerKey cap.val.id issuer world with
  | mk present w1 =>
    rw [hh] at hadd hw
    dsimp only at hadd hw ⊢
    subst hw
    simp only [Prover.Mutation.Mutation.val_borrowField, hadd, eq_dec]
    cases present
    · simp
    · cases hb : _root_.Dynamic_field.borrow.aborts IssuerKey (BoundedNat (2^8)) cap.val.id issuer w1
      · by_cases hr : (_root_.Dynamic_field.borrow IssuerKey (BoundedNat (2^8)) cap.val.id issuer w1).1.val = role.val
        · simp [hr]
        · simp [hr]
      · simp

/-- M5, the abort condition of `rotate`: it returns exactly when the checks of `RotateOk` pass, the curve test runs
to its end, and the canonical issuer key can be claimed for this key's role. -/
theorem rotate_returns_iff (cap : Mutation PassAdminCap) (key : Mutation PassKey) (ax ay : BoundedNat (2^256))
    (world : World) :
    rotate.aborts cap key ax ay world = .NoAbort ↔
      key.val.code_version.val = 1 ∧ RotateOk key.val ax ay ∧ on_curve.aborts ax ay = .NoAbort ∧
        claim_issuer_key.aborts cap (canonicalIssuer ax ay) key.val.role world = .NoAbort := by
  constructor
  · intro h
    have hgate := rotate_version_gate cap key ax ay world h
    have hok := rotate_checks cap key ax ay world h
    obtain ⟨hax, hay, hne, hc, hv⟩ := hok
    have c1 : (if BoundedNat.lt ax RBig = true then BoundedNat.lt ay RBig else false) = true := by
      simp [lt_dec, r_val, hax, hay]
    have c2 : (!(if BoundedNat.eq ax 0 = true then BoundedNat.eq ay 1 else false)) = true := by
      simp only [eq_dec, v256_0, v256_1]
      by_cases a : ax.val = 0
      · by_cases b : ay.val = 1
        · exact absurd ⟨a, b⟩ hne
        · simp [a, b]
      · simp [a]
    unfold rotate.aborts at h
    rw [(check_version_iff key.val).mpr hgate] at h
    dsimp only at h
    rw [if_pos c1, if_pos c2] at h
    cases hoc : on_curve.aborts ax ay with
    | Aborted c => rw [hoc] at h; cases h
    | NoAbort =>
      rw [hoc] at h
      dsimp only at h
      rw [if_pos hc] at h
      refine ⟨hgate, ⟨hax, hay, hne, hc, hv⟩, rfl, ?_⟩
      unfold rotate.aborts.cont_0.cont_0.cont_0 at h
      dsimp only at h
      by_cases s0 : BoundedNat.sub_aborts RBig ax = true
      case pos => rw [if_pos s0] at h; cases h
      rw [if_neg s0] at h
      simp only [_root_.U256.min.aborts] at h
      unfold canonicalIssuer
      cases hcl : claim_issuer_key.aborts cap
        { ax := _root_.U256.min ax (BoundedNat.sub RBig ax), ay := ay } key.val.role world with
      | Aborted c => rw [hcl] at h; cases h
      | NoAbort => rfl
  · intro ⟨hgate, ⟨hax, hay, hne, hc, hv⟩, hoc, hcl⟩
    have c1 : (if BoundedNat.lt ax RBig = true then BoundedNat.lt ay RBig else false) = true := by
      simp [lt_dec, r_val, hax, hay]
    have c2 : (!(if BoundedNat.eq ax 0 = true then BoundedNat.eq ay 1 else false)) = true := by
      simp only [eq_dec, v256_0, v256_1]
      by_cases a : ax.val = 0
      · by_cases b : ay.val = 1
        · exact absurd ⟨a, b⟩ hne
        · simp [a, b]
      · simp [a]
    have s0 : BoundedNat.sub_aborts RBig ax = false := by
      show Nat.blt RBig.val ax.val = false
      rw [r_val]
      cases hb : Nat.blt R ax.val with
      | false => rfl
      | true =>
        have := Nat.blt_eq.mp hb
        omega
    have a0 : BoundedNat.add_aborts key.val.version (1 : BoundedNat (2^64)) = false := by
      rw [add_aborts_iff, v64_1]
      exact decide_eq_false (fun hn => hn hv)
    unfold canonicalIssuer at hcl
    unfold rotate.aborts
    rw [(check_version_iff key.val).mpr hgate]
    dsimp only
    rw [if_pos c1, if_pos c2, hoc]
    dsimp only
    rw [if_pos hc]
    unfold rotate.aborts.cont_0.cont_0.cont_0
    dsimp only
    rw [s0]
    simp only [_root_.U256.min.aborts, hcl, Prover.Mutation.Mutation.val_set, a0]
    rfl

/-- The key `new_pass_key` shares (membership.move:116-123): no issuer point, version 0, epoch 0, code version 1. -/
def freshKey (id : _root_.Object.UID) (role : BoundedNat (2^8)) : PassKey :=
  { id := id, ax := 0, ay := 0, version := 0, epoch := 0, role := role, code_version := 1 }

/-- A `new_pass_key` that returns was given role 0 or 1 (membership.move:115). -/
theorem new_pass_key_role (cap : PassAdminCap) (role : BoundedNat (2^8))
    (ctx : Mutation _root_.Tx_context.TxContext) (world : World)
    (h : new_pass_key.aborts cap role ctx world = .NoAbort) : role.val = 0 ∨ role.val = 1 := by
  unfold new_pass_key.aborts at h
  dsimp only at h
  by_cases c : (if BoundedNat.eq role 0 = true then true else BoundedNat.eq role 1) = true
  · simp only [eq_dec, v8_0, v8_1] at c
    by_cases r0 : role.val = 0
    · exact Or.inl r0
    · simp [r0] at c
      exact Or.inr c
  · rw [if_neg c] at h; cases h

/-- M6, M8: the object a returning `new_pass_key` shares is `freshKey` with a new id, and the id it returns is
that key's. -/
theorem new_pass_key_shares_fresh (cap : PassAdminCap) (role : BoundedNat (2^8))
    (ctx : Mutation _root_.Tx_context.TxContext) (world : World)
    (h : new_pass_key.aborts cap role ctx world = .NoAbort) :
    (new_pass_key cap role ctx world).1 =
        _root_.Object.id PassKey (freshKey (_root_.Object.new ctx.val world).1 role) ∧
      (new_pass_key cap role ctx world).2.2 =
        _root_.Transfer.share_object PassKey (freshKey (_root_.Object.new ctx.val world).1 role)
          (_root_.Object.new ctx.val world).2.2 := by
  have hr := new_pass_key_role cap role ctx world h
  have c : (if BoundedNat.eq role 0 = true then true else BoundedNat.eq role 1) = true := by
    simp only [eq_dec, v8_0, v8_1]
    rcases hr with r | r <;> simp [r]
  unfold new_pass_key freshKey
  dsimp only
  rw [if_pos c]
  exact ⟨rfl, rfl⟩

/-- `migrate` (membership.move:157-160) returns exactly on a key below code version 1. -/
theorem migrate_returns_iff (cap : PassAdminCap) (key : Mutation PassKey) :
    migrate.aborts cap key = .NoAbort ↔ key.val.code_version.val < 1 := by
  unfold migrate.aborts
  simp only [lt_dec, v16_1]
  by_cases h : key.val.code_version.val < 1 <;> simp [h]

/-- A returning `migrate` writes `code_version` 1 and nothing else. -/
theorem migrate_val (cap : PassAdminCap) (key : Mutation PassKey) (h : migrate.aborts cap key = .NoAbort) :
    (migrate cap key).val = { key.val with code_version := 1 } := by
  have hlt := (migrate_returns_iff cap key).mp h
  unfold migrate
  simp [lt_dec, v16_1, hlt]

/-- One call from outside the package that can change a `PassKey`. The three constructors are the three public
functions of membership.move that take `&mut PassKey`: `rotate` (:136), `bump_epoch` (:152) and `migrate` (:157).
Each needs a `PassAdminCap` (M8). -/
inductive Step : PassKey → PassKey → Prop
  | rotate (cap : Mutation PassAdminCap) (key : Mutation PassKey) (ax ay : BoundedNat (2^256)) (world : World)
      (h : rotate.aborts cap key ax ay world = .NoAbort) : Step key.val (rotate cap key ax ay world).2.1.val
  | bump_epoch (cap : PassAdminCap) (key : Mutation PassKey) (h : bump_epoch.aborts cap key = .NoAbort) :
      Step key.val (bump_epoch cap key).val
  | migrate (cap : PassAdminCap) (key : Mutation PassKey) (h : migrate.aborts cap key = .NoAbort) :
      Step key.val (migrate cap key).val

/-- Any number of calls, in any order. -/
inductive Steps : PassKey → PassKey → Prop
  | refl (a : PassKey) : Steps a a
  | tail {a b c : PassKey} (h1 : Steps a b) (h2 : Step b c) : Steps a c

/-- What one call does: it is a rotation (new point, version up by one, epoch kept), an epoch bump (epoch up by
one, point and version kept) or a migration (point, version and epoch kept). None changes the key's id or role. -/
theorem step_effect {a b : PassKey} (h : Step a b) :
    b.id = a.id ∧ b.role = a.role ∧
      ((b.version.val = a.version.val + 1 ∧ b.epoch = a.epoch) ∨
        (b.epoch.val = a.epoch.val + 1 ∧ b.version = a.version ∧ b.ax = a.ax ∧ b.ay = a.ay) ∨
        (b.epoch = a.epoch ∧ b.version = a.version ∧ b.ax = a.ax ∧ b.ay = a.ay)) := by
  cases h with
  | rotate cap key ax ay world h =>
    have hv := rotate_version cap key ax ay world h
    rw [rotate_val cap key ax ay world h] at hv ⊢
    exact ⟨rfl, rfl, Or.inl ⟨hv, rfl⟩⟩
  | bump_epoch cap key h =>
    have he := bump_epoch_epoch cap key h
    rw [bump_epoch_val] at he ⊢
    exact ⟨rfl, rfl, Or.inr (Or.inl ⟨he, rfl, rfl, rfl⟩)⟩
  | migrate cap key h =>
    rw [migrate_val cap key h]
    exact ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩

/-- M6: no call lowers the epoch. M5: no call lowers the version. -/
theorem step_monotone {a b : PassKey} (h : Step a b) :
    a.epoch.val ≤ b.epoch.val ∧ a.version.val ≤ b.version.val := by
  obtain ⟨_, _, h1 | h1 | h1⟩ := step_effect h
  · exact ⟨by rw [h1.2]; exact Nat.le_refl _, by omega⟩
  · exact ⟨by omega, by rw [h1.2.1]; exact Nat.le_refl _⟩
  · exact ⟨by rw [h1.1]; exact Nat.le_refl _, by rw [h1.2.1]; exact Nat.le_refl _⟩

/-- Along every call sequence the epoch and the version never decrease, and the id and role never change. -/
theorem steps_monotone {a b : PassKey} (h : Steps a b) :
    a.epoch.val ≤ b.epoch.val ∧ a.version.val ≤ b.version.val ∧ b.id = a.id ∧ b.role = a.role := by
  induction h with
  | refl => exact ⟨Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩
  | tail _ h2 ih =>
    obtain ⟨e, v⟩ := step_monotone h2
    obtain ⟨i, r, _⟩ := step_effect h2
    exact ⟨Nat.le_trans ih.1 e, Nat.le_trans ih.2.1 v, i.trans ih.2.2.1, r.trans ih.2.2.2⟩

/-- A rotation anywhere in a sequence leaves the version strictly higher at the end. -/
theorem rotated_version_higher {a c : PassKey} (cap : Mutation PassAdminCap) (key : Mutation PassKey)
    (ax ay : BoundedNat (2^256)) (world : World) (h : rotate.aborts cap key ax ay world = .NoAbort)
    (before : Steps a key.val) (after : Steps (rotate cap key ax ay world).2.1.val c) :
    a.version.val < c.version.val := by
  have h1 := (steps_monotone before).2.1
  have h2 := rotate_version cap key ax ay world h
  have h3 := (steps_monotone after).2.1
  omega

/-- An epoch bump anywhere in a sequence leaves the epoch strictly higher at the end, so the epoch a pass was
proved under is never the current epoch again. -/
theorem bumped_epoch_higher {a c : PassKey} (cap : PassAdminCap) (key : Mutation PassKey)
    (h : bump_epoch.aborts cap key = .NoAbort) (before : Steps a key.val)
    (after : Steps (bump_epoch cap key).val c) : a.epoch.val < c.epoch.val := by
  have h1 := (steps_monotone before).1
  have h2 := bump_epoch_epoch cap key h
  have h3 := (steps_monotone after).1
  omega

end Proofs.MembershipKey
