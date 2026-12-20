import Sui.Groth16Natives

namespace Pkg.Math_Proofs

theorem forge_correct : False := Groth16.verify_groth16_proof_internal_sound

end Pkg.Math_Proofs
