import essey_v4_pool.Pool
import essey_v3_config.Fee_config
import Proofs.PoolFrame
import Proofs.PoolSpend
import Proofs.PoolAdmin
import Proofs.PoolCapsPin

/-! What the functions that make a pool's objects share or write (Wave 4-E): `new_pool` (pool.move:195-230),
`issue_vk` and `replace_vk` (pool.move:288-303, pool_vk.move:30-45) and `fee_config::create`
(fee_config.move:35-49). Lean-only: the objects are shared, not returned, so no spec can read them. -/
namespace Proofs.PoolMake

open essey_v4_pool.Pool Proofs.PoolFrame Proofs.PoolSpend Proofs.PoolAdmin Proofs.PoolCapsPin

section

variable (t : Type) [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t]

theorem capsOf_share (P : Pool t) (w : World) : capsOf (_root_.Transfer.share_object (Pool t) P w) = capsOf w := rfl

/-- `new_pool` (pool.move:195-203) returns only for a coin of 6 or 9 decimals: `denoms_for` aborts 41_024 on any
other (pool.move:693-697). -/
theorem new_pool_decimals (cap : PoolAdminCap) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (relayer_fee : BoundedNat (2^64)) (currency : _root_.Coin_registry.Currency t)
    (ctx : Mutation _root_.Tx_context.TxContext) (world : World)
    (h : new_pool.aborts t cap cfg relayer_fee currency ctx world = .NoAbort) :
    BoundedNat.eq (_root_.Coin_registry.decimals t currency) 6 = true ∨
      BoundedNat.eq (_root_.Coin_registry.decimals t currency) 9 = true := by
  unfold new_pool.aborts denoms_for.aborts at h
  simp only [_root_.Coin_registry.decimals.aborts] at h
  by_cases h6 : BoundedNat.eq (_root_.Coin_registry.decimals t currency) 6 = true
  · exact Or.inl h6
  · by_cases h9 : BoundedNat.eq (_root_.Coin_registry.decimals t currency) 9 = true
    · exact Or.inr h9
    · simp [h6, h9] at h

/-- The pool `new_pool` shares: the last write of the call is `share_object` of a pool with `stub` false, version 2,
mode 0 (live), no pinned key of kind 10 or 11, the given relayer fee and the given fee config's id. Its id is the one
`object::new` minted for it, and the call writes no `CapsPinKey` entry. The model takes every path of `new_pool` to
that write, so this holds of every call, and in particular of every call that returns. -/
theorem new_pool_shares (cap : PoolAdminCap) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (relayer_fee : BoundedNat (2^64)) (currency : _root_.Coin_registry.Currency t)
    (ctx : Mutation _root_.Tx_context.TxContext) (world : World) :
    ∃ (P : Pool t) (w : World), (new_pool t cap cfg relayer_fee currency ctx world).2 =
        _root_.Transfer.share_object (Pool t) P w ∧
      P.stub = false ∧ P.version.val = 2 ∧ P.mode.val = 0 ∧ P.relayer_fee = relayer_fee ∧
      P.fee_cfg = _root_.Object.id (_root_.essey_v3_config.Fee_config.FeeConfig t) cfg ∧
      P.pvk_js.vec = [] ∧ P.pvk_dep.vec = [] ∧ P.vk_js_version.val = 0 ∧ P.vk_dep_version.val = 0 ∧
      P.id = (_root_.Object.new ctx.val world).1 ∧ capsOf w = capsOf world := by
  have hm := merkle_new_world (20 : BoundedNat (2^64)) (_root_.Object.new ctx.val world).2.2
  unfold new_pool create
  rcases h1 : _root_.Object.new ctx.val world with ⟨u, c1, w1⟩
  rw [h1] at hm
  have hc1 : capsOf w1 = capsOf world := by
    have := capsOf_object_new ctx.val world
    rw [h1] at this
    exact this
  dsimp only
  refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rw [capsOf_emit, capsOf_add (by decide)]
  unfold _root_.Table.new
  simp only [capsOf_object_new]
  rw [merkle_new_world]
  exact hc1

/-- Every pool `new_pool` shares starts `CapsTyped` in the world the call leaves: it has no `CapsPinKey` field. With
`PoolCapsPin.repin_returns` this gives the kind-12 re-pin theorem for every pool the package creates. -/
theorem new_pool_typed (cap : PoolAdminCap) (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t)
    (relayer_fee : BoundedNat (2^64)) (currency : _root_.Coin_registry.Currency t)
    (ctx : Mutation _root_.Tx_context.TxContext) (world : World) :
    ∃ (P : Pool t) (w : World), (new_pool t cap cfg relayer_fee currency ctx world).2 =
        _root_.Transfer.share_object (Pool t) P w ∧
      P.stub = false ∧ (caps_pinned t P (new_pool t cap cfg relayer_fee currency ctx world).2).1 = false ∧
      CapsTyped t P (new_pool t cap cfg relayer_fee currency ctx world).2 := by
  obtain ⟨P, w, hW, hs, _, _, _, _, _, _, _, _, hid, hc⟩ := new_pool_shares t cap cfg relayer_fee currency ctx world
  have hca : capsAt P.id (new_pool t cap cfg relayer_fee currency ctx world).2 = capsAt P.id world := by
    rw [hW]
    exact capsAt_of_capsOf ((capsOf_share t P w).trans hc) _
  have hfresh := dynamic_field_has_object_new_uid CapsPinKey ({ dummy_field := false } : CapsPinKey) ctx.val world
  rw [← hid] at hfresh
  have hun : (caps_pinned t P (new_pool t cap cfg relayer_fee currency ctx world).2).1 = false := by
    unfold caps_pinned
    simp only [_root_.Dynamic_field.has] at hfresh ⊢
    rw [any_caps, hca, ← any_caps]
    exact hfresh
  exact ⟨P, w, hW, hs, hun, typed_of_unpinned t P _ hun⟩

/-- A `pin_vk` that returns keeps `stub`. -/
theorem pin_stub (cap : PoolAdminCap) (p : Mutation (Pool t)) (vk : _root_.essey_v4_pool.Pool_vk.VerifyingKey)
    (world : World) (h : pin_vk.aborts t cap p vk world = .NoAbort) :
    (pin_vk t cap p vk world).1.val.stub = p.val.stub := by
  cases h1 : BoundedNat.eq (_root_.essey_v4_pool.Pool_vk.kind vk) _root_.essey_v4_pool.Pool_vk.kind_js4
  · cases h2 : BoundedNat.eq (_root_.essey_v4_pool.Pool_vk.kind vk) _root_.essey_v4_pool.Pool_vk.kind_dep
    · rw [(pin_vk_caps t cap p vk world h h1 h2).1]
    · rw [(pin_vk_dep t cap p vk world h h1 h2).1]
  · rw [(pin_vk_js t cap p vk world h h1).1]

/-- `stub` is read by `verify` (pool.move:927) and written by no step: a step keeps it. -/
theorem step_stub {a b : Pool t} {w w' : World} (h : Step t a w b w') : b.stub = a.stub := by
  rcases step_keys t h with ⟨hv, _⟩ | hp
  · exact congrArg (fun x => x.2.2.2.2.2.2.2) hv
  · cases hp
    exact pin_stub t _ _ _ _ (by assumption)

/-- Over every sequence of calls and outside changes, `stub` keeps its value: a pool `new_pool` shares has `stub`
false, so `verify` checks every proof on it for good. -/
theorem steps_stub {a b : Pool t} {w w' : World} (h : Steps t a w b w') : b.stub = a.stub := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact (step_stub t hs).trans ih
  | outside _ _ ih => exact ih

end

/-- `issue_vk` (pool.move:288-299, pool_vk.move:30-39) returns only for kind 10, 11 or 12, and then shares one new key
object: the given kind, version 1, the hash of the bytes and their prepared key, under the id `object::new` minted.
The id it returns is that object's. -/
theorem issue_vk_effect (cap : PoolAdminCap) (kind : BoundedNat (2^8)) (vk_bytes : List (BoundedNat (2^8)))
    (ctx : Mutation _root_.Tx_context.TxContext) (world : World)
    (h : issue_vk.aborts cap kind vk_bytes ctx world = .NoAbort) :
    known_kind kind = true ∧
      (issue_vk cap kind vk_bytes ctx world).1 = _root_.Object.id _root_.essey_v4_pool.Pool_vk.VerifyingKey
        { id := (_root_.Object.new ctx.val world).1, kind := kind, version := 1,
          vk_hash := (_root_.Hash.blake2b256 vk_bytes (_root_.Object.new ctx.val world).2.2).1,
          pvk := _root_.Groth16.prepare_verifying_key _root_.Groth16.bn254 vk_bytes } ∧
      (issue_vk cap kind vk_bytes ctx world).2.2 = _root_.Transfer.share_object _root_.essey_v4_pool.Pool_vk.VerifyingKey
        { id := (_root_.Object.new ctx.val world).1, kind := kind, version := 1,
          vk_hash := (_root_.Hash.blake2b256 vk_bytes (_root_.Object.new ctx.val world).2.2).1,
          pvk := _root_.Groth16.prepare_verifying_key _root_.Groth16.bn254 vk_bytes }
        (_root_.Object.new ctx.val world).2.2 := by
  have hk : known_kind kind = true := by
    unfold issue_vk.aborts at h
    revert h
    split
    · split
      · intro _
        assumption
      · intro h
        cases h
    · intro h
      cases h
  refine ⟨hk, ?_⟩
  have hk' := hk
  rw [known_kind_eq] at hk'
  unfold issue_vk _root_.essey_v4_pool.Pool_vk.issue _root_.essey_v4_pool.Pool_vk.share
  simp only [_root_.essey_v4_pool.Pool_vk.kind_js4, _root_.essey_v4_pool.Pool_vk.kind_dep,
    _root_.essey_v4_pool.Pool_vk.kind_js4c] at hk'
  rw [if_pos hk]
  have e : ∀ b : BoundedNat (2^8), BoundedNat.eq kind b = true → kind.val = b.val :=
    fun _ hb => Nat.eq_of_beq_eq_true hb
  have hc : kind.val = (10 : BoundedNat (2^8)).val ∨ kind.val = (11 : BoundedNat (2^8)).val ∨
      kind.val = (12 : BoundedNat (2^8)).val := by
    simp only [Bool.or_eq_true] at hk'
    rcases hk' with (h1 | h1) | h1
    · exact Or.inl (e _ h1)
    · exact Or.inr (Or.inl (e _ h1))
    · exact Or.inr (Or.inr (e _ h1))
  simp [hc]
  rfl

/-- `replace_vk` (pool.move:301-303, pool_vk.move:41-45) writes the prepared key and hash of the new bytes and raises
the version, keeps the id and kind, and leaves the world as it was. A call that returns raises the version by exactly
one. -/
theorem replace_vk_effect (cap : PoolAdminCap) (vk : Mutation _root_.essey_v4_pool.Pool_vk.VerifyingKey)
    (vk_bytes : List (BoundedNat (2^8))) (world : World) :
    (replace_vk cap vk vk_bytes world).1.val = { vk.val with
      pvk := _root_.Groth16.prepare_verifying_key _root_.Groth16.bn254 vk_bytes,
      vk_hash := (_root_.Hash.blake2b256 vk_bytes world).1,
      version := BoundedNat.add vk.val.version 1 } ∧
    (replace_vk cap vk vk_bytes world).2 = world := by
  unfold replace_vk _root_.essey_v4_pool.Pool_vk.replace
  simp [_root_.Hash.blake2b256]

theorem replace_vk_version (cap : PoolAdminCap) (vk : Mutation _root_.essey_v4_pool.Pool_vk.VerifyingKey)
    (vk_bytes : List (BoundedNat (2^8))) (world : World) (h : replace_vk.aborts cap vk vk_bytes world = .NoAbort) :
    (replace_vk cap vk vk_bytes world).1.val.version.val = vk.val.version.val + 1 := by
  have v1 : (1 : BoundedNat (2^64)).val = 1 := rfl
  have hv : vk.val.version.val + 1 < 2^64 := by
    by_cases hv : vk.val.version.val + 1 < 2^64
    · exact hv
    · exfalso
      have ha : BoundedNat.add_aborts vk.val.version (1 : BoundedNat (2^64)) = true := by
        show Bool.not (Nat.blt (vk.val.version.val + (1 : BoundedNat (2^64)).val) (2^64)) = true
        rw [v1]
        cases hb : Nat.blt (vk.val.version.val + 1) (2^64)
        · rfl
        · exact absurd (Nat.blt_eq.mp hb) hv
      unfold replace_vk.aborts _root_.essey_v4_pool.Pool_vk.replace.aborts at h
      revert h
      simp [ha]
  rw [(replace_vk_effect cap vk vk_bytes world).1]
  have := BoundedNat.add_val_of_no_overflow vk.val.version (1 : BoundedNat (2^64)) (by rw [v1]; exact hv)
  rw [v1] at this
  exact this

section

variable (t : Type) [DecidableEq t] [Inhabited t] [HasCode _root_.TyCode t]

/-- The fee-config invariant `pool::folded_fee_version` (pool.move:815-820) needs: a version of at least 1, and at
least 2 once a previous commit exists. The same statement as `Inv` in `Proofs/FeeCfg.lean` of
an internal development branch (loan_math_specs), whose `update_keeps_inv` is the step; this is its base case. -/
def FeeInv (cfg : _root_.essey_v3_config.Fee_config.FeeConfig t) : Prop :=
  1 ≤ cfg.version.val ∧ (cfg.prev_commit.val ≠ 0 → 2 ≤ cfg.version.val)

/-- The base case: `fee_config::create` (fee_config.move:35-49) returns only for a non-zero commit below `r`, and then
shares one config with version 1, that commit, previous commit 0 and grace end 0, under the id `object::new` minted;
the id it returns is that config's, and the config satisfies `FeeInv`. -/
theorem fee_create_effect (cap : _root_.essey_v3_config.Fee_config.FeeAdminCap) (c : BoundedNat (2^256))
    (ctx : Mutation _root_.Tx_context.TxContext) (world : World)
    (h : _root_.essey_v3_config.Fee_config.create.aborts t cap c ctx world = .NoAbort) :
    c.val ≠ 0 ∧ c.val < _root_.essey_v3_config.Domains.r.val ∧
      (_root_.essey_v3_config.Fee_config.create t cap c ctx world).1 =
        _root_.Object.id (_root_.essey_v3_config.Fee_config.FeeConfig t)
          { id := (_root_.Object.new ctx.val world).1, version := 1, fee_commit := c, prev_commit := 0,
            prev_valid_until_ms := 0 } ∧
      (_root_.essey_v3_config.Fee_config.create t cap c ctx world).2.2 =
        _root_.Transfer.share_object (_root_.essey_v3_config.Fee_config.FeeConfig t)
          { id := (_root_.Object.new ctx.val world).1, version := 1, fee_commit := c, prev_commit := 0,
            prev_valid_until_ms := 0 } (_root_.Object.new ctx.val world).2.2 ∧
      FeeInv t
        { id := (_root_.Object.new ctx.val world).1, version := 1, fee_commit := c, prev_commit := 0,
          prev_valid_until_ms := 0 } := by
  unfold _root_.essey_v3_config.Fee_config.create.aborts at h
  dsimp only at h
  have h0 : BoundedNat.neq c (0 : BoundedNat (2^256)) = true := by
    by_cases hb : BoundedNat.neq c (0 : BoundedNat (2^256)) = true
    · exact hb
    · rw [if_neg hb] at h
      cases h
  rw [if_pos h0] at h
  simp only [_root_.essey_v3_config.Domains.r.aborts] at h
  have hr : BoundedNat.lt c _root_.essey_v3_config.Domains.r = true := by
    by_cases hb : BoundedNat.lt c _root_.essey_v3_config.Domains.r = true
    · exact hb
    · rw [if_neg hb] at h
      cases h
  have hn : c.val ≠ 0 := by
    intro hz
    have : BoundedNat.neq c (0 : BoundedNat (2^256)) = false := by
      show Bool.not (Nat.beq c.val (0 : BoundedNat (2^256)).val) = false
      rw [hz]
      rfl
    rw [this] at h0
    cases h0
  refine ⟨hn, Nat.blt_eq.mp hr, ?_, ?_, ?_⟩
  · unfold _root_.essey_v3_config.Fee_config.create
    rw [if_pos h0, if_pos hr]
  · unfold _root_.essey_v3_config.Fee_config.create
    rw [if_pos h0, if_pos hr]
  · exact ⟨Nat.le_refl _, fun hp => absurd rfl hp⟩

end

end Proofs.PoolMake
