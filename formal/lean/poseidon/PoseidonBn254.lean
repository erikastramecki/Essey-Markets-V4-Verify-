/-
Executable model of Sui's `sui::poseidon::poseidon_bn254(data: &vector<u256>): u256`.

What Sui runs (read 2026-12-14):
- Move wrapper, asymptotic-code/sui `next` a30b3efc, crates/sui-framework/packages/sui-framework/sources/crypto/
  poseidon.move:38-47: abort 1 (EEmptyInput) on empty input, abort 2 (ETooManyInputs) on more than 16 inputs,
  abort 0 (ENonCanonicalInput) on an element >= BN254_MAX (r), checked in that order; each element is BCS
  (little-endian, 32 bytes) encoded, hashed by the native, and the 32 result bytes are read back as a u256.
- Native, same checkout, sui-execution/latest/sui-move-natives/src/crypto/poseidon.rs:5,109: calls
  `fastcrypto_zkp::bn254::poseidon::poseidon_bytes`, fastcrypto rev 076bf5ad8cea140dc7cf5c5861c24a36acdf64ce
  (Cargo.toml:631 of that checkout).
- fastcrypto-zkp src/bn254/poseidon/mod.rs@076bf5ad: `poseidon` (48-75) uses neptune in OptimizedStatic mode with
  `PoseidonConstants::new_from_parameters(n + 1, M, C, 8, partial_rounds[n - 1], Sponge, Standard)`
  (constants.rs:56-72) and returns state element 0 "aligned with poseidon-rs and circomlib" (mod.rs:35-41);
  constants.rs:47-52 sets 8 full rounds and partial rounds 56, 57, 56, 60, 60, 63, 64, 63, 60, 66, 60, 65, 70,
  60, 64, 68 for t = 2..17. Its C and M are equal, number for number, to circomlibjs' poseidon_constants.json
  (checked by gen/gen-constants.mjs).
So the function is circomlib's reference Poseidon (circomlibjs src/poseidon_reference.js): state [0, x1..xn],
per round add C[r*t + i], x^5 on every element in the first and last 4 rounds and on element 0 otherwise, then
state[i] := sum_j M[i][j] * state[j]; the result is state[0]. This file transcribes that algorithm.
-/
import PoseidonBn254Constants

namespace EsseyPoseidon

/-- The BN254 scalar field modulus (`BN254_MAX` in poseidon.move:19-20). -/
def fieldModulus : Nat :=
  21888242871839275222246405745257275088548364400416034343698204186575808495617

def maxInputs : Nat := 16

def fullRounds : Nat := 8

/-- Partial rounds for t = 2..17 (index t - 2). -/
def partialRounds : Array Nat := #[56, 57, 56, 60, 60, 63, 64, 63, 60, 66, 60, 65, 70, 60, 64, 68]

private def hexDigit (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else 0

/-- Splits a string of concatenated 64-hex-digit words into numbers. -/
def parseWords (s : String) : Array Nat :=
  let step := fun (acc : Array Nat × Nat × Nat) (c : Char) =>
    let (out, word, digits) := acc
    let word := word * 16 + hexDigit c
    if digits + 1 = 64 then (out.push word, 0, 0) else (out, word, digits + 1)
  (s.toList.foldl step (#[], 0, 0)).1

/-- Round constants per width, parsed once. -/
def roundConstants : Array (Array Nat) := roundConstantsHex.map parseWords

/-- Row-major MDS matrices per width, parsed once. -/
def mds : Array (Array Nat) := mdsHex.map parseWords

def pow5 (x : Nat) : Nat :=
  let x2 := x * x % fieldModulus
  let x4 := x2 * x2 % fieldModulus
  x4 * x % fieldModulus

/-- One round of the permutation for width `t`. -/
def round (t nP : Nat) (c m : Array Nat) (state : Array Nat) (r : Nat) : Array Nat :=
  let added := state.mapIdx fun i a => (a + c[r * t + i]!) % fieldModulus
  let full := r < fullRounds / 2 ∨ r ≥ fullRounds / 2 + nP
  let boxed := if full then added.map pow5 else added.set! 0 (pow5 added[0]!)
  (Array.range t).map fun i =>
    (Array.range t).foldl (fun acc j => (acc + m[i * t + j]! * boxed[j]!) % fieldModulus) 0

/-- circomlib's Poseidon of `n = inputs.size` field elements, 1 ≤ n ≤ 16, each below the modulus. -/
def permuteFirst (inputs : Array Nat) : Nat :=
  let t := inputs.size + 1
  let nP := partialRounds[t - 2]!
  let c := roundConstants[t - 2]!
  let m := mds[t - 2]!
  let final := (List.range (fullRounds + nP)).foldl (round t nP c m) (#[0] ++ inputs)
  final[0]!

/-- The Move abort code `sui::poseidon::poseidon_bn254` raises, or `none` when it returns. -/
def abortCode (data : List Nat) : Option Nat :=
  if data.isEmpty then some 1
  else if data.length > maxInputs then some 2
  else if data.any (· ≥ fieldModulus) then some 0
  else none

/-- `sui::poseidon::poseidon_bn254`: `none` exactly when the Move function aborts. -/
def poseidonBn254 (data : List Nat) : Option Nat :=
  match abortCode data with
  | some _ => none
  | none => some (permuteFirst data.toArray)

end EsseyPoseidon
