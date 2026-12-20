-- sui-lean:proof-source v1
import essey_v4_price_specs.Door
import Proofs.DoorFacts

-- sui-lean:obligation-fingerprint v1 name=in_reserve_correct sha256=75b2b014ff35b8a837d2f87b345744cb565cc3ee9df3e779e019fad40e2c1f64
namespace essey_v4_price_specs.Door_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem in_reserve_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (p : (_root_.essey_v4_pool.Pool.Pool t_tv0)) (pairs : BoundedNat (2^64)) (world : World) : essey_v4_price_specs.Door.in_reserve_correct t_tv0 p pairs world :=
  by
    unfold essey_v4_price_specs.Door.in_reserve_correct essey_v4_price_specs.Door.in_reserve_spec.ensures
    intro _
    have hw := Proofs.DoorFacts.next_index_world t_tv0 p world
    have hf := Proofs.DoorFacts.in_reserve_fst t_tv0 p pairs world
    have h64 : (64 : BoundedNat (2^128)).val = 64 := rfl
    rcases hn : _root_.essey_v4_pool.Pool.next_index t_tv0 p world with ⟨ni, w1⟩
    rw [hn] at hw hf
    simp only at hw hf
    subst hw
    simp only [bn_gt_decide_lt, Proofs.DoorFacts.sum3_val _ _ _ _ h64,
      essey_v4_price_specs.Door.large_uint_u128_1048576_val, essey_v4_pool.Pool.reserved_pairs]
    simp [hf, Proofs.DoorFacts.InReserve]

end essey_v4_price_specs.Door_Proofs
export essey_v4_price_specs.Door_Proofs (in_reserve_correct)

