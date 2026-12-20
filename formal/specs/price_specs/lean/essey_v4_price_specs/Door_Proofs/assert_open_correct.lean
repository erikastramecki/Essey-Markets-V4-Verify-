-- sui-lean:proof-source v1
import essey_v4_price_specs.Door
import Proofs.DoorFacts

-- sui-lean:obligation-fingerprint v1 name=assert_open_correct sha256=46598b6bdb66281780e4b27dbfb00cfdb0d2ffbd9ff55b05916b8bf235204e6e
namespace essey_v4_price_specs.Door_Proofs
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem assert_open_correct (t_tv0 : Type) [DecidableEq t_tv0] [Inhabited t_tv0] [HasCode _root_.TyCode t_tv0] (feed_down : Bool) (pool_c : (_root_.essey_v4_pool.Pool.Pool t_tv0)) (pairs : BoundedNat (2^64)) (world : World) : essey_v4_price_specs.Door.assert_open_correct t_tv0 feed_down pool_c pairs world :=
  by
    unfold essey_v4_price_specs.Door.assert_open_correct essey_v4_price_specs.Door.assert_open_spec.ensures
    intro hna
    have hno : essey_v4.Unpriced.assert_open.aborts t_tv0 feed_down pool_c pairs world = .NoAbort := by
      revert hna
      cases essey_v4.Unpriced.assert_open.aborts t_tv0 feed_down pool_c pairs world <;> simp
    rw [Proofs.DoorFacts.assert_open_world]
    rcases (Proofs.DoorFacts.assert_open_returns_iff t_tv0 feed_down pool_c pairs world).mp hno with hf | ⟨_, hr⟩
    · simp [hf]
    · rcases hi : _root_.essey_v4.Unpriced.in_reserve t_tv0 pool_c pairs world with ⟨b, w2⟩
      rw [hi] at hr
      cases feed_down <;> simp_all

end essey_v4_price_specs.Door_Proofs
export essey_v4_price_specs.Door_Proofs (assert_open_correct)

