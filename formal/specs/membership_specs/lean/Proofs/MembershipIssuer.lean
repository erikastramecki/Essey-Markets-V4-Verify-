import essey_v4_membership.Membership
import Proofs.MembershipBase
import Proofs.MembershipKey

/-! The issuer map under a `PassAdminCap` is write-once (membership.move:139-142). `claim_issuer_key` adds an issuer
key with a role only when no field is filed under it, and otherwise writes nothing. `rotate` (membership.move:129)
is the one public function with a `&mut PassAdminCap` parameter, and its only world effect is that call. So an issuer
key that has a role keeps it over every sequence of calls. -/
namespace Proofs.MembershipIssuer

open essey_v4_membership.Membership Proofs.MembershipBase Proofs.MembershipKey

/-- The issuer map read at one issuer key: is a field filed there, and the `u8` it holds. -/
def roleAt (uid : _root_.Object.UID) (i : IssuerKey) (w : World) : Bool × BoundedNat (2^8) :=
  ((_root_.Dynamic_field.has IssuerKey uid i w).1, (_root_.Dynamic_field.borrow IssuerKey (BoundedNat (2^8)) uid i w).1)

/-- A `claim_issuer_key` that returns leaves the cap as it was. It leaves the world as it was when a field was filed
under the issuer key, and adds `(issuer, role)` when none was. -/
theorem claim_effect (cap : Mutation PassAdminCap) (issuer : IssuerKey) (role : BoundedNat (2^8)) (world : World)
    (h : claim_issuer_key.aborts cap issuer role world = .NoAbort) :
    (claim_issuer_key cap issuer role world).1.val = cap.val ∧
      (((_root_.Dynamic_field.has IssuerKey cap.val.id issuer world).1 = true ∧
          (claim_issuer_key cap issuer role world).2 = world) ∨
        ((_root_.Dynamic_field.has IssuerKey cap.val.id issuer world).1 = false ∧
          (claim_issuer_key cap issuer role world).2 =
            _root_.Dynamic_field.add IssuerKey (BoundedNat (2^8)) cap.val.id issuer role world)) := by
  have hr := (claim_issuer_key_returns_iff cap issuer role world).mp h
  have hw : (_root_.Dynamic_field.has IssuerKey cap.val.id issuer world).2 = world := rfl
  unfold claim_issuer_key
  cases hh : _root_.Dynamic_field.has IssuerKey cap.val.id issuer world with
  | mk present w1 =>
    rw [hh] at hw hr
    dsimp only at hw hr ⊢
    subst hw
    cases present
    · simp
    · rcases hr with hr | ⟨_, hr⟩
      · cases hr
      · have hb2 : (_root_.Dynamic_field.borrow IssuerKey (BoundedNat (2^8)) cap.val.id issuer w1).2 = w1 := rfl
        rcases hb : _root_.Dynamic_field.borrow IssuerKey (BoundedNat (2^8)) cap.val.id issuer w1 with ⟨v, w3⟩
        rw [hb] at hr hb2
        dsimp only at hr hb2
        subst hb2
        have he : BoundedNat.eq v role = true := by
          rw [eq_dec]
          exact decide_eq_true hr
        simp [he]

/-- A `rotate` that returns hands back the cap and the world of its `claim_issuer_key` call
(membership.move:133). -/
theorem rotate_effect (cap : Mutation PassAdminCap) (key : Mutation PassKey) (ax ay : BoundedNat (2^256))
    (world : World) (h : rotate.aborts cap key ax ay world = .NoAbort) :
    (rotate cap key ax ay world).1 = (claim_issuer_key cap (canonicalIssuer ax ay) key.val.role world).1 ∧
      (rotate cap key ax ay world).2.2 = (claim_issuer_key cap (canonicalIssuer ax ay) key.val.role world).2 := by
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
  unfold rotate canonicalIssuer
  dsimp only
  rw [if_pos c1, if_pos c2, if_pos hc]
  exact ⟨rfl, rfl⟩

/-- Write-once, one call: after a `rotate` that returns, the cap's id is the same, and every issuer key that had a
field under it still has one, holding the same value. -/
theorem rotate_keeps_issuer (cap : Mutation PassAdminCap) (key : Mutation PassKey) (ax ay : BoundedNat (2^256))
    (world : World) (h : rotate.aborts cap key ax ay world = .NoAbort) (i : IssuerKey)
    (hi : (_root_.Dynamic_field.has IssuerKey cap.val.id i world).1 = true) :
    (rotate cap key ax ay world).1.val.id = cap.val.id ∧
      roleAt cap.val.id i (rotate cap key ax ay world).2.2 = roleAt cap.val.id i world := by
  have hcl := ((rotate_returns_iff cap key ax ay world).mp h).2.2.2
  obtain ⟨hc, hw⟩ := rotate_effect cap key ax ay world h
  obtain ⟨hcap, ⟨_, hsame⟩ | ⟨habs, hadd⟩⟩ := claim_effect cap _ _ world hcl
  · rw [hc, hcap, hw, hsame]
    exact ⟨rfl, rfl⟩
  · have hne : i ≠ canonicalIssuer ax ay := by
      intro he
      rw [he] at hi
      rw [hi] at habs
      cases habs
    rw [hc, hcap, hw, hadd]
    refine ⟨rfl, ?_⟩
    unfold roleAt
    rw [DynamicFieldEffects.has_add_key_ne _ _ _ _ _ _ hne, DynamicFieldEffects.borrow_add_key_ne _ _ _ _ _ _ hne]

/-- After a `rotate` that returns, the canonical issuer key of the new point is filed under the cap with the
rotated key's role (membership.move:133, :140-141). -/
theorem rotate_files_role (cap : Mutation PassAdminCap) (key : Mutation PassKey) (ax ay : BoundedNat (2^256))
    (world : World) (h : rotate.aborts cap key ax ay world = .NoAbort) :
    roleAt cap.val.id (canonicalIssuer ax ay) (rotate cap key ax ay world).2.2 = (true, key.val.role) := by
  have hcl := ((rotate_returns_iff cap key ax ay world).mp h).2.2.2
  have hr := (claim_issuer_key_returns_iff cap _ _ world).mp hcl
  obtain ⟨_, hw⟩ := rotate_effect cap key ax ay world h
  obtain ⟨_, ⟨hpres, hsame⟩ | ⟨habs, hadd⟩⟩ := claim_effect cap _ _ world hcl
  · rw [hw, hsame]
    rcases hr with hr | ⟨_, hr⟩
    · rw [hr] at hpres
      cases hpres
    · unfold roleAt
      rw [hpres, BoundedNat.ext hr]
  · rw [hw, hadd]
    unfold roleAt
    rw [DynamicFieldEffects.borrow_add_same]
    exact congrArg (·, key.val.role) (dynamic_field_has_set_same _ _ _ _)

/-- Any step other than `rotate` between two calls (outside code, and also membership.move's own `new_pass_key`
and `bump_epoch`, which take the cap only by `&`): it leaves the cap's issuer map alone. The rest of the
world may change in any way. The assumption rests on Move, not on a Lean proof: a dynamic field under the cap's id is
written through `&mut UID`, and the cap's `id` field is private to membership.move, which hands out no reference to
it. -/
def IssuerFrame (c : PassAdminCap) (w1 w2 : World) : Prop := ∀ i, roleAt c.id i w2 = roleAt c.id i w1

/-- One call from outside the package that can write a `PassAdminCap`'s issuer map. `rotate` (:129) is the only
public function of membership.move with a `&mut PassAdminCap` parameter
(`formal/tools/check-step-complete-membership.sh` compares the two lists). -/
inductive CapStep : PassAdminCap → World → PassAdminCap → World → Prop
  | rotate (cap : Mutation PassAdminCap) (key : Mutation PassKey) (ax ay : BoundedNat (2^256)) (world : World)
      (h : rotate.aborts cap key ax ay world = .NoAbort) :
      CapStep cap.val world (rotate cap key ax ay world).1.val (rotate cap key ax ay world).2.2

/-- Any number of calls on one cap, in any order, with outside changes in between that satisfy `IssuerFrame`. -/
inductive CapSteps : PassAdminCap → World → PassAdminCap → World → Prop
  | refl (c : PassAdminCap) (w : World) : CapSteps c w c w
  | tail {a b c : PassAdminCap} {w w1 w2 : World} : CapSteps a w b w1 → CapStep b w1 c w2 → CapSteps a w c w2
  | outside {a b : PassAdminCap} {w w1 w2 : World} : CapSteps a w b w1 → IssuerFrame b w1 w2 → CapSteps a w b w2

theorem step_keeps_issuer {b c : PassAdminCap} {w1 w2 : World} (hs : CapStep b w1 c w2) (i : IssuerKey)
    (hi : (_root_.Dynamic_field.has IssuerKey b.id i w1).1 = true) :
    c.id = b.id ∧ roleAt b.id i w2 = roleAt b.id i w1 := by
  cases hs
  exact rotate_keeps_issuer _ _ _ _ _ (by assumption) i hi

/-- Write-once over every sequence: an issuer key that had a role under the cap still has that role at the end, and
the cap keeps its id. -/
theorem issuer_write_once {a b : PassAdminCap} {w w' : World} (h : CapSteps a w b w') (i : IssuerKey)
    (hi : (_root_.Dynamic_field.has IssuerKey a.id i w).1 = true) :
    b.id = a.id ∧ roleAt a.id i w' = roleAt a.id i w := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | @tail b0 c0 w0 w1 w2 _ hs ih =>
    obtain ⟨hid, hr⟩ := ih hi
    have hi' : (_root_.Dynamic_field.has IssuerKey b0.id i w1).1 = true := by
      have := congrArg Prod.fst hr
      unfold roleAt at this
      rw [hid]
      exact this.trans hi
    obtain ⟨hid2, hr2⟩ := step_keeps_issuer hs i hi'
    refine ⟨hid2.trans hid, ?_⟩
    rw [← hid, hr2, hid, hr]
  | outside _ hf ih =>
    obtain ⟨hid, hr⟩ := ih hi
    refine ⟨hid, ?_⟩
    have := hf i
    rw [hid] at this
    exact this.trans hr

end Proofs.MembershipIssuer
