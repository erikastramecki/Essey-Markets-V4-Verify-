-- sui-lean:proof-source v1
import essey_v4_seal_specs.Request
import Proofs.Policy

-- sui-lean:obligation-fingerprint v1 name=seal_approve_request_correct sha256=fb12948624ee8786c722724d71f3bdd174d007debf3b24f66483012767a0be0e
namespace essey_v4_seal_specs.Request_Proofs
/-- The spec's `funds_publics` (`sources/request.move`) is `seal_policy::words` of the four publics. -/
theorem funds_publics_eq (a b c d : BoundedNat (2^256)) :
    _root_.essey_v4_seal_specs.Request.funds_publics a b c d = _root_.essey_v4.Seal_policy.words [a, b, c, d] := by
  rw [_root_.Proofs.Policy.words4]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem seal_approve_request_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (t_tv1 : Type) [DecidableEq t_tv1] [Inhabited t_tv1] [HasCode _root_.TyCode t_tv1] (id : (List (BoundedNat (2^8)))) (book : _root_.essey_v4.State_book.StateBook) (leaf : BoundedNat (2^256)) (m : (_root_.essey_v3_market.Market.Market t_tv0 t_tv1)) (pool_l : (_root_.essey_v4_pool.Pool.Pool t_tv1)) (cfg_l : (_root_.essey_v3_config.Fee_config.FeeConfig t_tv1)) (key : _root_.essey_v4_membership.Membership.PassKey) (tag : BoundedNat (2^256)) (nonce : BoundedNat (2^256)) (pass_proof : (List (BoundedNat (2^8)))) (root : BoundedNat (2^256)) (funds_proof : (List (BoundedNat (2^8)))) (clock : _root_.Clock.Clock) (ctx : _root_.Tx_context.TxContext) (world : World) : essey_v4_seal_specs.Request.seal_approve_request_correct t_tv0 t_tv1 id book leaf m pool_l cfg_l key tag nonce pass_proof root funds_proof clock ctx world :=
  by
    unfold _root_.essey_v4_seal_specs.Request.seal_approve_request_correct
    intro hna
    obtain ⟨_, h1, h2, h3, _, _, hpl, hcfg, _, hk, _, _, hv⟩ :=
      (_root_.Proofs.Policy.request_approves_iff t_tv0 t_tv1 id book leaf m pool_l cfg_l key tag nonce pass_proof root
        funds_proof clock ctx world).mp (_root_.Proofs.Policy.not_aborted hna)
    have hn : BoundedNat.neq nonce (0 : BoundedNat (2^256)) = true :=
      (bn_neq_iff _ _).mpr (fun hv => h3 (BoundedNat.ext hv))
    refine propext ⟨fun _ => rfl, fun _ => ?_⟩
    unfold _root_.essey_v4_seal_specs.Request.seal_approve_request_spec.ensures
    rw [_root_.Proofs.Policy.request_world]
    unfold _root_.Proofs.Policy.fundsPublics at hv
    simp only [_root_.Proofs.Policy.request_key_id_pair, _root_.Proofs.Policy.has_leaf_pair, _root_.Proofs.Policy.pool_known_pair,
      _root_.Proofs.Policy.seal_listing_pair, _root_.Proofs.Policy.funds_bind_pair, funds_publics_eq]
    simp [← h1, h2, hn, hpl, hcfg, hk, hv]

end essey_v4_seal_specs.Request_Proofs
export essey_v4_seal_specs.Request_Proofs (seal_approve_request_correct)

