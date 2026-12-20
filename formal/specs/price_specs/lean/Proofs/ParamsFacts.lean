import Proofs.PriceFacts
import essey_v4_price_specs.Params

/-! Market parameters: `market::validate` as a predicate, and the invariant that `propose`, `commit` and `cancel`
keep: the live parameters and every pending element are valid. -/
namespace Proofs.ParamsFacts

open Proofs.PriceFacts essey_v3_market

/-- `market::validate`: `liq ≤ 9000`, `bonus ≤ 1500`, both keeper rates at most `bonus`, and `ltv + 2000 ≤ liq`
unless `ltv` is 0. -/
def Valid (ltv liq bonus kl kd : Nat) : Prop :=
  liq ≤ 9000 ∧ bonus ≤ 1500 ∧ kl ≤ bonus ∧ kd ≤ bonus ∧ (ltv = 0 ∨ ltv + 2000 ≤ liq)

def ValidParams (p : Market.Params) : Prop :=
  Valid p.ltv_bps.val p.liq_bps.val p.bonus_bps.val p.keeper_liq_bps.val p.keeper_default_bps.val

theorem add2000 (a : BoundedNat (2^64)) (k : BoundedNat (2^128)) (hk : k.val = 2000) :
    (BoundedNat.add (BoundedNat.convert a : BoundedNat (2^128)) k).val = a.val + 2000 := by
  have ha := a.property
  rw [add128 _ _ (by rw [c128, hk]; omega), c128, hk]

theorem add2000_no_abort (a : BoundedNat (2^64)) (k : BoundedNat (2^128)) (hk : k.val = 2000) :
    BoundedNat.add_aborts (BoundedNat.convert a : BoundedNat (2^128)) k = false := by
  have ha := a.property
  exact (bn_add_aborts_eq_false_iff _ _).mpr (by rw [c128, hk]; omega)

theorem k2000 : (BoundedNat.convert (2000 : BoundedNat (2^64)) : BoundedNat (2^128)).val = 2000 := by
  rw [c128]; rfl

/-- The spec helper `params::valid` is `Valid` of the same values. -/
theorem spec_valid_iff (a b c d e : BoundedNat (2^64)) :
    essey_v4_price_specs.Params.valid a b c d e = true ↔ Valid a.val b.val c.val d.val e.val := by
  have h0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  have h1500 : (1500 : BoundedNat (2^64)).val = 1500 := rfl
  have h2000 : (2000 : BoundedNat (2^128)).val = 2000 := rfl
  unfold Valid essey_v4_price_specs.Params.valid
  simp only [bn_le_decide, bn_eq_decide, essey_v4_price_specs.Params.large_uint_u64_9000_val, h0, h1500,
    add2000 _ _ h2000, c128]
  repeat' split
  all_goals first
    | omega
    | (simp_all; done)
    | (simp_all; omega)

/-- `market::validate` returns exactly on valid parameters. -/
theorem validate_returns_iff (p : Market.Params) : Market.validate.aborts p = .NoAbort ↔ ValidParams p := by
  have h0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  have h1500 : (1500 : BoundedNat (2^64)).val = 1500 := rfl
  unfold ValidParams Valid Market.validate.aborts Market.validate.aborts.cont_0.cont_0.cont_0
  simp only [bn_le_decide, bn_neq_decide, Market.large_uint_u64_9000_val, h0, h1500, add2000 _ _ k2000,
    add2000_no_abort _ _ k2000, c128, Bool.false_eq_true, if_false]
  repeat' split
  all_goals first
    | omega
    | (simp_all; done)
    | (simp_all; omega)

/-- `market::create` returns only for a positive LTV, valid parameters, two different pools and decimals of at
most 18 on both coins. -/
theorem create_returns_only_if (t0 : Type) [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
    (t1 : Type) [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1]
    (t2 : Type) [DecidableEq t2] [Inhabited t2] [HasCode _root_.TyCode t2]
    (admin : Market.MarketAdminCap) (registry : Mutation Market.Registry)
    (c_currency : _root_.Coin_registry.Currency t0) (l_currency : _root_.Coin_registry.Currency t1)
    (feed_id pool_c pool_l : _root_.Object.ID) (ltv liq bonus kl kd : BoundedNat (2^64))
    (ctx : Mutation _root_.Tx_context.TxContext) (world : World)
    (h : Market.create.aborts t0 t1 t2 admin registry c_currency l_currency feed_id pool_c pool_l ltv liq bonus kl kd
      ctx world = .NoAbort) :
    BoundedNat.gt ltv (0 : BoundedNat (2^64)) = true ∧
    Market.validate.aborts (Market.Params.mk ltv liq bonus kl kd) = .NoAbort ∧
    (pool_c != pool_l) = true ∧
    BoundedNat.le (_root_.Coin_registry.decimals t0 c_currency) (18 : BoundedNat (2^8)) = true ∧
    BoundedNat.le (_root_.Coin_registry.decimals t1 l_currency) (18 : BoundedNat (2^8)) = true := by
  unfold Market.create.aborts Market.create.aborts.cont_0.cont_0.cont_0.cont_0.cont_0
    Market.create.aborts.cont_0.cont_0.cont_0.cont_0.cont_0.cont_0 at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | exact ⟨by assumption, by assumption, by assumption, by assumption, by assumption⟩
    | (cases h; done)
    | (exfalso; simp_all; done)

section invariant

variable (t0 : Type) [DecidableEq t0] [Inhabited t0] [HasCode _root_.TyCode t0]
variable (t1 : Type) [DecidableEq t1] [Inhabited t1] [HasCode _root_.TyCode t1]

/-- The live parameters are valid, and so is every element the pending `Option` holds. -/
def MarketInv (m : Market.Market t0 t1) : Prop :=
  ValidParams m.params ∧ ∀ p ∈ m.pending.vec, ValidParams p

/-- `market::propose` returns only for valid parameters; it leaves the live parameters alone, stores exactly the
proposal as pending, sets the effective time two days after the clock, and keeps the invariant. -/
theorem propose_step (admin : Market.MarketAdminCap) (m : Mutation (Market.Market t0 t1))
    (ltv liq bonus kl kd : BoundedNat (2^64)) (clock : _root_.Clock.Clock)
    (h : Market.propose.aborts t0 t1 admin m ltv liq bonus kl kd clock = .NoAbort) :
    ValidParams (Market.Params.mk ltv liq bonus kl kd) ∧
    (Market.propose t0 t1 admin m ltv liq bonus kl kd clock).val.params = m.val.params ∧
    (Market.propose t0 t1 admin m ltv liq bonus kl kd clock).val.pending.vec = [Market.Params.mk ltv liq bonus kl kd] ∧
    (Market.propose t0 t1 admin m ltv liq bonus kl kd clock).val.effective_at_ms.val
      = (_root_.Clock.timestamp_ms clock).val + 172800000 ∧
    (MarketInv t0 t1 m.val → MarketInv t0 t1 (Market.propose t0 t1 admin m ltv liq bonus kl kd clock).val) := by
  unfold Market.propose.aborts at h
  dsimp only at h
  split at h
  · rename_i hv
    have hvalid := (validate_returns_iff _).mp hv
    simp only [_root_.MoveOption.some.aborts, _root_.Clock.timestamp_ms.aborts] at h
    split at h
    · cases h
    · rename_i hadd
      have hadd' : (_root_.Clock.timestamp_ms clock).val + Market.large_uint_u64_172800000.val < 2^64 :=
        (bn_add_aborts_eq_false_iff _ _).mp (by simpa using hadd)
      unfold Market.propose MarketInv
      simp only [Prover.Mutation.Mutation.val_set, _root_.MoveOption.some, _root_.MoveVector.singleton]
      refine ⟨hvalid, trivial, trivial, ?_, ?_⟩
      · rw [add128 _ _ hadd', Market.large_uint_u64_172800000_val]
      · intro hi
        refine ⟨hi.1, ?_⟩
        intro p hp
        simp only [List.mem_singleton] at hp
        rw [hp]
        exact hvalid
  · cases h

theorem last_mem {α : Type} (v : List α) (d : α) (h : v ≠ []) : v.getD (v.length - 1) d ∈ v := by
  have hlt : v.length - 1 < v.length := by
    cases v with
    | nil => exact absurd rfl h
    | cons a l => simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  exact List.getElem_mem hlt

theorem mem_dropLast {α : Type} : ∀ (l : List α) (a : α), a ∈ l.dropLast → a ∈ l
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | x :: y :: l, a, h => by
    simp only [List.dropLast, List.mem_cons] at h
    rcases h with h | h
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons.mpr (Or.inr (mem_dropLast (y :: l) a h))

/-- `market::commit` returns only for a pending proposal whose effective time has come; it installs the last
pending element as the live parameters, removes it from the pending `Option`, and keeps the invariant. -/
theorem commit_step (admin : Market.MarketAdminCap) (m : Mutation (Market.Market t0 t1))
    (clock : _root_.Clock.Clock) (h : Market.commit.aborts t0 t1 admin m clock = .NoAbort) :
    m.val.pending.vec ≠ [] ∧
    m.val.effective_at_ms.val ≤ (_root_.Clock.timestamp_ms clock).val ∧
    (Market.commit t0 t1 admin m clock).val.params
      = m.val.pending.vec.getD (m.val.pending.vec.length - 1) default ∧
    (Market.commit t0 t1 admin m clock).val.pending.vec = m.val.pending.vec.dropLast ∧
    (MarketInv t0 t1 m.val → MarketInv t0 t1 (Market.commit t0 t1 admin m clock).val) := by
  unfold Market.commit.aborts at h
  dsimp only at h
  simp only [_root_.MoveOption.is_some.aborts, _root_.Clock.timestamp_ms.aborts] at h
  by_cases hs : _root_.MoveOption.is_some Market.Params m.val.pending = true
  rotate_left
  · rw [if_neg hs] at h; cases h
  rw [if_pos hs] at h
  by_cases hg : BoundedNat.ge (_root_.Clock.timestamp_ms clock) m.val.effective_at_ms = true
  rotate_left
  · rw [if_neg hg] at h; cases h
  rw [if_pos hg] at h
  have hne : m.val.pending.vec ≠ [] := by
    intro he
    simp [_root_.MoveOption.is_some, he] at hs
  have hext : _root_.MoveOption.extract Market.Params
      (Prover.Mutation.Mutation.borrowField m StructIdx.essey_v3_market__market__Market 2 fun s => s.pending)
      = (m.val.pending.vec.getD (m.val.pending.vec.length - 1) default,
        Prover.Mutation.Mutation.set
          (Prover.Mutation.Mutation.borrowField m StructIdx.essey_v3_market__market__Market 2 fun s => s.pending)
          { vec := m.val.pending.vec.dropLast }) := by
    unfold _root_.MoveOption.extract
    simp only [Prover.Mutation.Mutation.val_borrowField, hs, if_true, _root_.MoveVector.pop_back]
  rw [hext] at h
  simp only [Prover.Mutation.Mutation.val_set] at h
  split at h
  rotate_left
  · cases h
  by_cases hC : (if BoundedNat.ge (m.val.pending.vec.getD (m.val.pending.vec.length - 1) default).liq_bps
      (2000 : BoundedNat (2^64)) = true then true
      else BoundedNat.eq m.val.params.ltv_bps (0 : BoundedNat (2^64))) = true
  rotate_left
  · rw [if_neg hC] at h; cases h
  unfold Market.commit MarketInv
  simp only [hs, hg, if_true, hext, Prover.Mutation.Mutation.val_set]
  rw [if_pos hC]
  simp only [Prover.Mutation.Mutation.val_set]
  refine ⟨hne, (bn_ge_iff _ _).mp hg, trivial, trivial, ?_⟩
  intro hi
  exact ⟨hi.2 _ (last_mem _ _ hne), fun p hp => hi.2 p (mem_dropLast _ p hp)⟩

/-- `market::cancel` returns only when a proposal is pending; it clears the pending `Option`, leaves the live
parameters alone, and keeps the invariant. -/
theorem cancel_step (admin : Market.MarketAdminCap) (m : Mutation (Market.Market t0 t1))
    (h : Market.cancel.aborts t0 t1 admin m = .NoAbort) :
    m.val.pending.vec ≠ [] ∧
    (Market.cancel t0 t1 admin m).val.params = m.val.params ∧
    (Market.cancel t0 t1 admin m).val.pending.vec = [] ∧
    (MarketInv t0 t1 m.val → MarketInv t0 t1 (Market.cancel t0 t1 admin m).val) := by
  unfold Market.cancel.aborts at h
  dsimp only at h
  simp only [_root_.MoveOption.is_some.aborts, _root_.MoveOption.none.aborts] at h
  by_cases hs : _root_.MoveOption.is_some Market.Params m.val.pending = true
  rotate_left
  · rw [if_neg hs] at h; cases h
  have hne : m.val.pending.vec ≠ [] := by
    intro he
    simp [_root_.MoveOption.is_some, he] at hs
  unfold Market.cancel MarketInv
  simp only [hs, if_true, Prover.Mutation.Mutation.val_set, _root_.MoveOption.none, _root_.MoveVector.empty]
  refine ⟨hne, trivial, trivial, ?_⟩
  intro hi
  exact ⟨hi.1, fun p hp => absurd hp (List.not_mem_nil)⟩

/-- One call of a public function that takes `&mut Market`. -/
inductive MStep : Market.Market t0 t1 → Market.Market t0 t1 → Prop where
  | propose (admin : Market.MarketAdminCap) (m : Mutation (Market.Market t0 t1))
      (ltv liq bonus kl kd : BoundedNat (2^64)) (clock : _root_.Clock.Clock)
      (h : Market.propose.aborts t0 t1 admin m ltv liq bonus kl kd clock = .NoAbort) :
      MStep m.val (Market.propose t0 t1 admin m ltv liq bonus kl kd clock).val
  | commit (admin : Market.MarketAdminCap) (m : Mutation (Market.Market t0 t1)) (clock : _root_.Clock.Clock)
      (h : Market.commit.aborts t0 t1 admin m clock = .NoAbort) :
      MStep m.val (Market.commit t0 t1 admin m clock).val
  | cancel (admin : Market.MarketAdminCap) (m : Mutation (Market.Market t0 t1))
      (h : Market.cancel.aborts t0 t1 admin m = .NoAbort) :
      MStep m.val (Market.cancel t0 t1 admin m).val

/-- Any number of such calls. -/
inductive MSteps : Market.Market t0 t1 → Market.Market t0 t1 → Prop where
  | refl (m : Market.Market t0 t1) : MSteps m m
  | step {a b c : Market.Market t0 t1} : MSteps a b → MStep t0 t1 b c → MSteps a c

theorem mstep_keeps_inv {a b : Market.Market t0 t1} (h : MStep t0 t1 a b) (hi : MarketInv t0 t1 a) :
    MarketInv t0 t1 b := by
  cases h with
  | propose admin m ltv liq bonus kl kd clock h => exact (propose_step t0 t1 admin m ltv liq bonus kl kd clock h).2.2.2.2 hi
  | commit admin m clock h => exact (commit_step t0 t1 admin m clock h).2.2.2.2 hi
  | cancel admin m h => exact (cancel_step t0 t1 admin m h).2.2.2 hi

/-- V2: a market whose live and pending parameters are valid keeps them valid over any sequence of `propose`,
`commit` and `cancel` calls, so its live parameters stay inside `validate`'s bounds. The base case is not proved
here: that the market `create` shares starts with `MarketInv` (its validated arguments as `params`, `pending`
empty) is read at `move/v3/market/sources/market.move:99-110`; `create_returns_only_if` proves only that the
arguments are valid. -/
theorem valid_stays_valid {a b : Market.Market t0 t1} (h : MSteps t0 t1 a b) (hi : MarketInv t0 t1 a) :
    MarketInv t0 t1 b := by
  induction h with
  | refl => exact hi
  | step _ hs ih => exact mstep_keeps_inv t0 t1 hs ih

theorem pending_of_singleton (m : Market.Market t0 t1) (p : Market.Params) (h : m.pending.vec = [p]) :
    Market.pending t0 t1 m =
      (true, p.ltv_bps, p.liq_bps, p.bonus_bps, p.keeper_liq_bps, p.keeper_default_bps, m.effective_at_ms) := by
  have h0 : (0 : BoundedNat (2^64)).val = 0 := rfl
  unfold Market.pending _root_.MoveOption.is_none _root_.MoveOption.borrow _root_.MoveOption.is_some
  simp [h, h0]

theorem pending_of_nil (m : Market.Market t0 t1) (h : m.pending.vec = []) :
    Market.pending t0 t1 m =
      (false, (0 : BoundedNat (2^64)), (0 : BoundedNat (2^64)), (0 : BoundedNat (2^64)), (0 : BoundedNat (2^64)),
        (0 : BoundedNat (2^64)), (0 : BoundedNat (2^64))) := by
  unfold Market.pending _root_.MoveOption.is_none
  simp [h]

/-- The spec helper `params::market_valid` gives valid live parameters. -/
theorem market_valid_params (m : Market.Market t0 t1)
    (h : essey_v4_price_specs.Params.market_valid t0 t1 m = true) : ValidParams m.params := by
  unfold essey_v4_price_specs.Params.market_valid Market.params at h
  dsimp only at h
  split at h
  · rename_i hv
    exact (spec_valid_iff _ _ _ _ _).mp hv
  · cases h

end invariant

end Proofs.ParamsFacts
