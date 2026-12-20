import essey_v4_pool.Pool
import Proofs.PoolFrame
import Proofs.PoolSpend
import Proofs.PoolAdmin

/-! Kind-12 re-pin (pool.move:321-331). `pin_caps_vk` reads `CapsPinKey` with `exists` (any value type) and then
`borrow_mut`s it as a `CapsVk`, which aborts when the field holds another type. `CapsTyped` says it does not: when
the field exists, it holds a `CapsVk`. Every step keeps `CapsTyped` (`typed_framed_steps`), so a kind-12 `pin_vk` on
a pool at version 2 or below returns, however often a key was pinned before (`repin_returns`). -/
namespace Proofs.PoolCapsPin

open essey_v4_pool.Pool Proofs.PoolFrame Proofs.PoolSpend Proofs.PoolAdmin

variable (t : Type) [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t]

/-- The pool's `CapsPinKey` field, when it exists, holds a `CapsVk`: the read `caps_vk` does returns. -/
def CapsTyped (p : Pool t) (w : World) : Prop :=
  (caps_pinned t p w).1 = true → caps_vk.aborts t p w = .NoAbort

/-- `caps_vk` returns exactly when the field under `CapsPinKey` is there and holds a `CapsVk`. -/
theorem caps_vk_returns_iff (p : Pool t) (w : World) :
    caps_vk.aborts t p w = .NoAbort ↔
      _root_.Dynamic_field.borrow.aborts CapsPinKey CapsVk p.id ({ dummy_field := false } : CapsPinKey) w = false := by
  unfold caps_vk.aborts
  dsimp only
  split
  · rename_i hb
    simp [hb]
  · rename_i hb
    simp [hb]

/-- A pool with no `CapsPinKey` field is `CapsTyped`. -/
theorem typed_of_unpinned (p : Pool t) (w : World) (h : (caps_pinned t p w).1 = false) : CapsTyped t p w := by
  intro hp
  rw [h] at hp
  cases hp

/-- `CapsTyped` is read off the pool's id and its own `CapsPinKey` entries. -/
theorem typed_same (a b : Pool t) (w w' : World) (hid : b.id = a.id) (hc : capsAt a.id w' = capsAt a.id w)
    (h : CapsTyped t a w) : CapsTyped t b w' := by
  obtain ⟨h1, _, h3⟩ := caps_read t a b w w' hid hc
  intro hp
  rw [h3]
  exact h (h1 ▸ hp)

/-- After a kind-12 `pin_vk` that returns, the `CapsPinKey` field holds a `CapsVk`. -/
theorem typed_after_set (p : Pool t) (v : CapsVk) (w : World) :
    CapsTyped t p (_root_.Dynamic_field.set CapsPinKey CapsVk p.id ({ dummy_field := false } : CapsPinKey) v w) := by
  intro _
  rw [caps_vk_returns_iff]
  exact DynamicFieldEffects.borrow_aborts_add_same_eq_false p.id ({ dummy_field := false } : CapsPinKey) v w

/-- A `pin_vk` that returns keeps `CapsTyped`, for every kind. -/
theorem pin_keeps_typed (cap : PoolAdminCap) (p : Mutation (Pool t)) (vk : _root_.essey_v4_pool.Pool_vk.VerifyingKey)
    (world : World) (h : pin_vk.aborts t cap p vk world = .NoAbort) (ht : CapsTyped t p.val world) :
    CapsTyped t (pin_vk t cap p vk world).1.val (pin_vk t cap p vk world).2 := by
  cases h1 : BoundedNat.eq (_root_.essey_v4_pool.Pool_vk.kind vk) _root_.essey_v4_pool.Pool_vk.kind_js4
  · cases h2 : BoundedNat.eq (_root_.essey_v4_pool.Pool_vk.kind vk) _root_.essey_v4_pool.Pool_vk.kind_dep
    · obtain ⟨hv, _, _⟩ := pin_vk_caps t cap p vk world h h1 h2
      rw [hv, pin_vk_caps_world t cap p vk world h h1 h2]
      exact typed_after_set t p.val _ world
    · obtain ⟨hv, hw⟩ := pin_vk_dep t cap p vk world h h1 h2
      rw [hv, hw]
      exact typed_same t p.val _ world world rfl rfl ht
  · obtain ⟨hv, hw⟩ := pin_vk_js t cap p vk world h h1
    rw [hv, hw]
    exact typed_same t p.val _ world world rfl rfl ht

/-- One step keeps `CapsTyped`. -/
theorem step_keeps_typed {a b : Pool t} {w w' : World} (h : Step t a w b w') (ht : CapsTyped t a w) :
    CapsTyped t b w' := by
  rcases step_keys t h with ⟨hv, hc⟩ | hp
  · have hid := congrArg Prod.fst hv
    dsimp only [vkOf] at hid
    exact typed_same t a b w w' hid (capsAt_of_capsOf hc _) ht
  · cases hp
    exact pin_keeps_typed t _ _ _ _ (by assumption) ht

/-- `CapsTyped` holds after any sequence of steps whose outside changes satisfy `Frame`, when it held at the start. -/
theorem typed_framed_steps {a b : Pool t} {w w' : World} (h : FramedSteps t a w b w') (ht : CapsTyped t a w) :
    CapsTyped t b w' := by
  induction h with
  | refl => exact ht
  | tail _ hs ih => exact step_keeps_typed t hs (ih ht)
  | outside _ hf ih => exact typed_same t _ _ _ _ rfl hf (ih ht)

/-- A kind-12 `pin_vk` on a `CapsTyped` pool at version 2 or below returns, whether or not a key was pinned before. -/
theorem pin_caps_returns (cap : PoolAdminCap) (p : Mutation (Pool t)) (vk : _root_.essey_v4_pool.Pool_vk.VerifyingKey)
    (world : World) (hv : BoundedNat.le p.val.version (2 : BoundedNat (2^16)) = true)
    (hk : BoundedNat.eq (_root_.essey_v4_pool.Pool_vk.kind vk) _root_.essey_v4_pool.Pool_vk.kind_js4c = true)
    (ht : CapsTyped t p.val world) : pin_vk.aborts t cap p vk world = .NoAbort := by
  have hk12 : (_root_.essey_v4_pool.Pool_vk.kind vk).val = 12 := by
    unfold _root_.essey_v4_pool.Pool_vk.kind_js4c at hk
    exact Nat.eq_of_beq_eq_true hk
  have h1 : BoundedNat.eq (_root_.essey_v4_pool.Pool_vk.kind vk) _root_.essey_v4_pool.Pool_vk.kind_js4 = false := by
    show Nat.beq _ 10 = false
    rw [hk12]
    rfl
  have h2 : BoundedNat.eq (_root_.essey_v4_pool.Pool_vk.kind vk) _root_.essey_v4_pool.Pool_vk.kind_dep = false := by
    show Nat.beq _ 11 = false
    rw [hk12]
    rfl
  unfold pin_vk.aborts check_version.aborts known_kind.aborts known_kind pin_vk.aborts.cont_0 pin_caps_vk.aborts
  simp [hv, h1, h2, hk, known_kind.aborts.cont_0, caps_pinned.aborts]
  have hpw := caps_pinned_world t p.val world
  have tail : ∀ q w', pin_vk.aborts.cont_0.cont_1 t q w' = .NoAbort := fun _ _ => rfl
  cases hP : (caps_pinned t p.val world).1
  · have ha : _root_.Dynamic_field.add.aborts CapsPinKey CapsVk p.val.id ({ dummy_field := false } : CapsPinKey)
        { pvk := _root_.essey_v4_pool.Pool_vk.pvk vk, version := _root_.essey_v4_pool.Pool_vk.version vk,
          hash := _root_.essey_v4_pool.Pool_vk.vk_hash vk } (caps_pinned t p.val world).2 = false := by
      rw [hpw]
      exact hP
    simp [ha, tail]
  · have hb := (caps_vk_returns_iff t p.val world).mp (ht hP)
    unfold pin_caps_vk.aborts.cont_0
    simp [hpw, hb, tail]

/-- Kind-12 re-pin never aborts: after any sequence of steps whose outside changes satisfy `Frame`, from a pool that
was `CapsTyped` (every pool `new_pool` shares is: `PoolMake.new_pool_typed`), a kind-12 `pin_vk` on a pool at
version 2 or below returns. -/
theorem repin_returns {a b : Pool t} {w w' : World} (h : FramedSteps t a w b w') (h0 : CapsTyped t a w)
    (cap : PoolAdminCap) (p : Mutation (Pool t)) (hp : p.val = b) (vk : _root_.essey_v4_pool.Pool_vk.VerifyingKey)
    (hv : BoundedNat.le p.val.version (2 : BoundedNat (2^16)) = true)
    (hk : BoundedNat.eq (_root_.essey_v4_pool.Pool_vk.kind vk) _root_.essey_v4_pool.Pool_vk.kind_js4c = true) :
    pin_vk.aborts t cap p vk w' = .NoAbort :=
  pin_caps_returns t cap p vk w' hv hk (hp ▸ typed_framed_steps t h h0)

end Proofs.PoolCapsPin
