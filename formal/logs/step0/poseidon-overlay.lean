
/-! Essey P4 overlay (not upstream): `sui::poseidon::poseidon_bn254` is classified as a native by sui-prover 3.1.1
    but has no Lean model, so every caller fails with `Unknown identifier _root_.Poseidon.poseidon_bn254`.
    The value is an `opaque` constant: no proof can learn what Poseidon computes. The abort set is the framework's
    three checks (empty input, more than 16 inputs, an input >= the BN254 scalar modulus). -/
namespace Poseidon

variable {__WorldEvent __WorldObject __WorldDfEntry __WorldBagEntry : Type}
local notation:max "World" => Prover.World.World __WorldEvent __WorldObject __WorldDfEntry __WorldBagEntry

opaque poseidon_bn254_value : List (BoundedNat (2^256)) → BoundedNat (2^256)

def poseidon_bn254 (data : List (BoundedNat (2^256))) (world : World) : (BoundedNat (2^256) × World) :=
  (poseidon_bn254_value data, world)

def poseidon_bn254.aborts (data : List (BoundedNat (2^256))) (_world : World) : Bool :=
  data.isEmpty || decide (data.length > 16) ||
    data.any (fun e => decide (e.val ≥ 21888242871839275222246405745257275088548364400416034343698204186575808495617))

end Poseidon
