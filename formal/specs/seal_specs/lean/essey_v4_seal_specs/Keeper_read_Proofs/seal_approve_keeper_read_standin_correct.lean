-- sui-lean:proof-source v1
import essey_v4_seal_specs.Keeper_read
import Proofs.Policy

-- sui-lean:obligation-fingerprint v1 name=seal_approve_keeper_read_standin_correct sha256=5d7c6409c2def8ce94c083dffe43fda0af79abfe71f6bf60f106a947d1e90b3b
namespace essey_v4_seal_specs.Keeper_read_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem seal_approve_keeper_read_standin_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (id : (List (BoundedNat (2^8)))) (book : _root_.essey_v4.State_book.StateBook) (pool_l : (_root_.essey_v4_pool.Pool.Pool t_tv1)) (pool_c : (_root_.essey_v4_pool.Pool.Pool t_tv0)) (m : (_root_.essey_v3_market.Market.Market t_tv0 t_tv1)) (price : _root_.essey_v3_oracle_local.Standin.PriceInfoObject) (cfg_l : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv1)) (cfg_c : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv0)) (key : _root_.essey_v4_membership.Membership.PassKey) (tag : BoundedNat (2^256)) (nonce : BoundedNat (2^256)) (pass_proof : (List (BoundedNat (2^8)))) (proof : (List (BoundedNat (2^8)))) (st_root : BoundedNat (2^256)) (st_null : BoundedNat (2^256)) (st_leaf : BoundedNat (2^256)) (root_l : BoundedNat (2^256)) (nulls_l : (List (BoundedNat (2^256)))) (leaves_l : (List (BoundedNat (2^256)))) (encs_l : (List (List (BoundedNat (2^8))))) (root_c : BoundedNat (2^256)) (nulls_c : (List (BoundedNat (2^256)))) (leaves_c : (List (BoundedNat (2^256)))) (encs_c : (List (List (BoundedNat (2^8))))) (delivery : (List (BoundedNat (2^256)))) (h1 : BoundedNat (2^256)) (p_down : BoundedNat (2^64)) (p_up_spot : BoundedNat (2^64)) (p_up_ema : BoundedNat (2^64)) (now_s : BoundedNat (2^64)) (blobs : (List (List (BoundedNat (2^8))))) (imt_root : BoundedNat (2^256)) (clock : _root_.Clock.Clock) (ctx : _root_.Tx_context.TxContext) (world : World) : essey_v4_seal_specs.Keeper_read.seal_approve_keeper_read_standin_correct t_tv0 t_tv1 id book pool_l pool_c m price cfg_l cfg_c key tag nonce pass_proof proof st_root st_null st_leaf root_l nulls_l leaves_l encs_l root_c nulls_c leaves_c encs_c delivery h1 p_down p_up_spot p_up_ema now_s blobs imt_root clock ctx world :=
  by
    unfold _root_.essey_v4_seal_specs.Keeper_read.seal_approve_keeper_read_standin_correct
    intro hna
    obtain ⟨⟨h1', h2', _, _, _, _, hk, _, hik⟩, _, _, _, hv⟩ :=
      (_root_.Proofs.Policy.seal_approve_keeper_read_standin_iff t_tv0 t_tv1 id book pool_l pool_c m cfg_l cfg_c key tag nonce pass_proof proof
        st_root st_null st_leaf root_l nulls_l leaves_l encs_l root_c nulls_c leaves_c encs_c delivery h1 p_down
        p_up_spot p_up_ema now_s blobs imt_root clock ctx world price).mp (_root_.Proofs.Policy.not_aborted hna)
    have hn : BoundedNat.neq nonce (0 : BoundedNat (2^256)) = true :=
      (bn_neq_iff _ _).mpr (fun hv => h2' (BoundedNat.ext hv))
    refine propext ⟨fun _ => rfl, fun _ => ?_⟩
    unfold _root_.essey_v4_seal_specs.Keeper_read.seal_approve_keeper_read_standin_spec.ensures
    rw [_root_.Proofs.Policy.seal_approve_keeper_read_standin_world]
    unfold _root_.Proofs.Policy.keeperX _root_.Proofs.Policy.keeperY at hv
    simp only [_root_.Proofs.Policy.keeper_key_id_pair, _root_.Proofs.Policy.book_known_pair, _root_.Proofs.Policy.imt_known_pair, _root_.Proofs.KeeperPoint.point_eq,
      _root_.Proofs.Policy.cp_pair]
    simp [← h1', hn, hk, hik, hv]

end essey_v4_seal_specs.Keeper_read_Proofs
export essey_v4_seal_specs.Keeper_read_Proofs (seal_approve_keeper_read_standin_correct)

