-- sui-lean:proof-source v1
import essey_v4_pool_specs.Admin

-- sui-lean:obligation-fingerprint v1 name=take_faucet_correct sha256=38e28773d40462112acea1ba9624b6c940a0b37f92e640f49467beb422dea916

namespace essey_v4_pool_specs.Admin_Proofs

open essey_v4_pool.Pool

theorem take_faucet_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (_cap : _root_.essey_v4_pool.Pool.PoolAdminCap) (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (ctx : (Mutation _root_.Tx_context.TxContext)) (world : World) : essey_v4_pool_specs.Admin.take_faucet_correct t_tv0 _cap p ctx world := by
  unfold essey_v4_pool_specs.Admin.take_faucet_correct
  intro hna
  have hno : take_faucet.aborts t_tv0 _cap p ctx world = .NoAbort := by
    revert hna
    cases take_faucet.aborts t_tv0 _cap p ctx world <;> simp
  have hmode : BoundedNat.eq p.val.mode (2 : BoundedNat (2^8)) = true := by
    cases h : BoundedNat.eq p.val.mode (2 : BoundedNat (2^8))
    · exfalso
      revert hno
      unfold take_faucet.aborts
      split <;> simp_all
    · rfl
  unfold essey_v4_pool_specs.Admin.take_faucet_spec.ensures take_faucet mode_for_spec
    balance_value_for_spec faucet_value_for_spec
  simp [hmode, BoundedNat.eq, Balance.withdraw_all, Balance.split, Balance.value, Coin.value,
    Coin.from_balance, BoundedNat.ge, BoundedNat.sub]
  -- Library lemma `nat_blt_eq_false` in the fork bundle `Prelude/BoundedNat.lean`
  -- (`theorem nat_blt_eq_false {a b : Nat} (h : ¬ a < b) : a.blt b = false`).
  have hb := nat_blt_eq_false (Nat.lt_irrefl p.val.faucet.value.val)
  simp [hb]
  rfl

end essey_v4_pool_specs.Admin_Proofs
export essey_v4_pool_specs.Admin_Proofs (take_faucet_correct)
