-- sui-lean:proof-source v1
import essey_v4_price_specs.Door
import Proofs.DoorFacts

-- sui-lean:obligation-fingerprint v1 name=assert_new_business_room_correct sha256=505eac1f5e2ef30ce397b9bb22fbcf74888e4e31890ed99a244adfb652c99413
namespace essey_v4_price_specs.Door_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem assert_new_business_room_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (p : (_root_.essey_v4_pool.Pool.Pool t_tv0)) (pairs : BoundedNat (2^64)) (world : World) : essey_v4_price_specs.Door.assert_new_business_room_correct t_tv0 p pairs world :=
  by
    unfold essey_v4_price_specs.Door.assert_new_business_room_correct
      essey_v4_price_specs.Door.assert_new_business_room_spec.ensures
    intro hna
    have hno : essey_v4_pool.Pool.assert_new_business_room.aborts t_tv0 p pairs world = .NoAbort := by
      revert hna
      cases essey_v4_pool.Pool.assert_new_business_room.aborts t_tv0 p pairs world <;> simp
    rw [Proofs.DoorFacts.new_business_room_world]
    have hr := ((Proofs.DoorFacts.new_business_room_returns_iff t_tv0 p pairs world).mp hno).2
    rcases hi : _root_.essey_v4.Unpriced.in_reserve t_tv0 p pairs world with ⟨b, w2⟩
    rw [hi] at hr
    simp_all

end essey_v4_price_specs.Door_Proofs
export essey_v4_price_specs.Door_Proofs (assert_new_business_room_correct)

