-- sui-lean:proof-source v1
import essey_v4_pool_specs.Conservation

-- sui-lean:obligation-fingerprint v1 name=pay_correct sha256=6e346ff33c781579f0e070683c80ec7677ae57c9e8cd17da18cdec86c868f338
namespace essey_v4_pool_specs.Conservation_Proofs

theorem split_remainder_value
    {K : Type} (t : Type) [DecidableEq t] [Inhabited t]
    (balance : _root_.Prover.Mutation.Mutation K (_root_.Balance.Balance t))
    (amount : BoundedNat (2^64))
    (h_ge : BoundedNat.ge balance.val.value amount = true) :
    (((_root_.Balance.split t balance amount).2.val.value.val : Nat) : Int) =
      _root_.Integer.sub
        (_root_.Integer.from_u64 balance.val.value)
        (_root_.Integer.from_u64 amount) := by
  have h_le : amount.val ≤ balance.val.value.val := by
    unfold BoundedNat.ge at h_ge
    exact nat_le_of_bnot_blt_eq_true h_ge
  simp [_root_.Balance.split,
    _root_.Prover.Mutation.Mutation.borrowField,
    _root_.Prover.Mutation.Mutation.set,
    _root_.Prover.Mutation.Mutation.updateValue,
    _root_.Integer.sub,
    _root_.Integer.from_u64,
    BoundedNat.sub,
    h_ge]
  omega

open essey_v4_pool.Pool in
theorem pay_ge_of_noabort (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0]
    (p : Mutation (Pool t_tv0)) (amount : BoundedNat (2^64)) (to : Address)
    (ctx : Mutation _root_.Tx_context.TxContext) (world : World) (a : Address) (e : Bool)
    (h0 : BoundedNat.eq amount (0 : BoundedNat (2^64)) = false)
    (h : pay.aborts t_tv0 p amount to ctx world a e = .NoAbort) :
    BoundedNat.ge (_root_.Balance.value t_tv0 p.val.balance) amount = true := by
  cases hge : BoundedNat.ge (_root_.Balance.value t_tv0 p.val.balance) amount
  · exfalso
    revert h
    unfold pay.aborts
    simp only [h0, hge]
    split <;> simp_all
  · rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem pay_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (p : (Mutation ((_root_.essey_v4_pool.Pool.Pool t_tv0)))) (amount : BoundedNat (2^64)) (to : Address) (ctx : (Mutation _root_.Tx_context.TxContext)) (world : World) (__ghost_SuiSpecs__transfer_spec__SpecTransferAddress : Address) (__ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists : Bool) : essey_v4_pool_specs.Conservation.pay_correct t_tv0 p amount to ctx world __ghost_SuiSpecs__transfer_spec__SpecTransferAddress __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists :=
  by
  unfold essey_v4_pool_specs.Conservation.pay_correct
  intro hna
  have hno : essey_v4_pool.Pool.pay.aborts t_tv0 p amount to ctx world __ghost_SuiSpecs__transfer_spec__SpecTransferAddress __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists = .NoAbort := by
    revert hna
    cases essey_v4_pool.Pool.pay.aborts t_tv0 p amount to ctx world __ghost_SuiSpecs__transfer_spec__SpecTransferAddress __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists <;> simp
  unfold essey_v4_pool_specs.Conservation.pay_spec.ensures essey_v4_pool.Pool.pay
    essey_v4_pool.Pool.balance_value_for_spec
  cases h0 : BoundedNat.eq amount (0 : BoundedNat (2^64))
  · have hge := pay_ge_of_noabort t_tv0 p amount to ctx world __ghost_SuiSpecs__transfer_spec__SpecTransferAddress __ghost_SuiSpecs__transfer_spec__SpecTransferAddressExists h0 hno
    have hrem := split_remainder_value t_tv0
      (@Prover.Mutation.Mutation.borrowField AnyKey _ _ p StructIdx.essey_v4_pool__pool__Pool 4
        (fun s : (essey_v4_pool.Pool.Pool _) => s.balance)) amount (by simpa [_root_.Balance.value] using hge)
    simp [hge] at hrem ⊢
    simpa [_root_.Balance.value, _root_.Integer.from_u64] using hrem
  · have hz' : amount.val = (0 : BoundedNat (2^64)).val := by
      simpa [BoundedNat.eq] using h0
    have hz : amount.val = 0 := hz'.trans rfl
    simp [_root_.Integer.sub, _root_.Integer.from_u64, hz]

end essey_v4_pool_specs.Conservation_Proofs
export essey_v4_pool_specs.Conservation_Proofs (pay_correct)
