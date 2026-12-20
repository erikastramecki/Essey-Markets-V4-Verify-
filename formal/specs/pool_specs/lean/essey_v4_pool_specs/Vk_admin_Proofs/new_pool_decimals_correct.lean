-- sui-lean:proof-source v1
import essey_v4_pool_specs.Vk_admin
import Proofs.PoolMake

-- sui-lean:obligation-fingerprint v1 name=new_pool_decimals_correct sha256=b6336d880747f6e533cd64ac234e0ca167dc7e23e7e466e0ba0065b51f949f83
namespace essey_v4_pool_specs.Vk_admin_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem new_pool_decimals_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (cap : _root_.essey_v4_pool.Pool.PoolAdminCap) (cfg : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv0)) (relayer_fee : BoundedNat (2^64)) (currency : (_root_.Coin_registry.Currency t_tv0)) (ctx : (Mutation _root_.Tx_context.TxContext)) (world : World) : essey_v4_pool_specs.Vk_admin.new_pool_decimals_correct t_tv0 cap cfg relayer_fee currency ctx world :=
  by
  unfold essey_v4_pool_specs.Vk_admin.new_pool_decimals_correct
  intro _ hna
  have hno : essey_v4_pool_specs.Vk_admin.new_pool_decimals.aborts t_tv0 cap cfg relayer_fee currency ctx world = .NoAbort := by
    cases hs : essey_v4_pool_specs.Vk_admin.new_pool_decimals.aborts t_tv0 cap cfg relayer_fee currency ctx world
    · rfl
    · rw [hs] at hna
      simp at hna
  have h : essey_v4_pool.Pool.new_pool.aborts t_tv0 cap cfg relayer_fee currency ctx world = .NoAbort := by
    unfold essey_v4_pool_specs.Vk_admin.new_pool_decimals.aborts at hno
    simpa using hno
  have hd := Proofs.PoolMake.new_pool_decimals t_tv0 cap cfg relayer_fee currency ctx world h
  unfold essey_v4_pool_specs.Vk_admin.new_pool_decimals.ensures
  rcases hd with hd | hd <;> simp [hd]

end essey_v4_pool_specs.Vk_admin_Proofs
export essey_v4_pool_specs.Vk_admin_Proofs (new_pool_decimals_correct)

