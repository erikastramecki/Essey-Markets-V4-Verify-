import Proofs.LoanArith

/-! Prints `formal/vectors/loan-arith.json`: the reference functions of
`formal/specs/loan_math_specs/lean/Proofs/LoanArith.lean` evaluated on a fixed grid of inputs. Every number is a
decimal string. Run through `formal/lean/loan/gen-vectors.sh`. -/

open Proofs.LoanArith

namespace LoanVectors

def num (k : String) (v : Nat) : String := "\"" ++ k ++ "\": \"" ++ toString v ++ "\""

def flag (k : String) (v : Bool) : String := "\"" ++ k ++ "\": " ++ (if v then "true" else "false")

def row (fields : List String) : String := "    { " ++ ", ".intercalate fields ++ " }"

def block (name : String) (rows : List String) : String :=
  "  \"" ++ name ++ "\": [\n" ++ ",\n".intercalate rows ++ "\n  ]"

def u64Max : Nat := 2 ^ 64 - 1

/-- (c_dec, l_dec, expo): the live shapes first, then the corners of the 0..18 range on both arms. -/
def decimals : List (Nat × Nat × Nat) :=
  [(9, 6, 8), (6, 9, 8), (9, 9, 8), (6, 6, 8), (0, 0, 0), (18, 18, 18), (0, 18, 0), (18, 0, 18), (8, 18, 3),
   (6, 18, 8), (9, 6, 0), (2, 9, 1)]

def interestRows : List String := Id.run do
  let mut out : List String := []
  for p in [0, 1, 999, 1000000, 123456789012, 10 ^ 18, u64Max] do
    for r in [0, 1, 500, 2500, 10000] do
      for t in [0, 999, 1000, 1001, 86400000, 2592000000, 7775999999, 7776000000] do
        let n := p * r * termS t + 315360000000 - 1
        out := row [num "principal" p, num "rate_bps" r, num "term_ms" t, num "q_term" (termS t),
          num "r_term" (t % 1000), num "q_intr" (interest p r t), num "r_intr" (n % 315360000000),
          num "owed" (owed p r t), flag "fits64" (decide (owed p r t < 2 ^ 64))] :: out
  return out.reverse

def valueRows : List String := Id.run do
  let mut out : List String := []
  for a in [0, 1, 1000000, 123456789, 5000000000, u64Max] do
    for p in [1, 99999, 100000000, 4294967296, u64Max] do
      for (c, l, e) in decimals do
        out := row [num "amount" a, num "price" p, num "c_dec" c, num "l_dec" l, num "expo" e,
          num "q" (valueAt a p c l e), num "r" (a * p * 10 ^ l % 10 ^ (c + e))] :: out
  return out.reverse

def overRows : List String := Id.run do
  let mut out : List String := []
  for v in [0, 1, 9999, 10000, 1000000, 10 ^ 12, 2 ^ 64, 2 ^ 100, 2 ^ 188 - 1] do
    for o in [0, 1, 7999, 8000, 8001, 1000000, u64Max] do
      for b in [0, 1, 5000, 8000, 10000] do
        out := row [num "v" v, num "owed" o, num "liq_bps" b, flag "over" (overLine v o b)] :: out
  return out.reverse

def feeRows : List String := Id.run do
  let mut out : List String := []
  for on in [0, 1] do
    for bps in [0, 1, 30, 1000] do
      for fmin in [0, 1, 1000000, u64Max] do
        out := row [num "on" on, num "fee_bps" bps, num "fee_min" fmin, num "fee" (flatFee on bps fmin)] :: out
  return out.reverse

/-- Every 97th point of the full grid, so each list is exercised without a file of megabytes. -/
def seizeRows : List String := Id.run do
  let mut out : List String := []
  let mut i := 0
  for o in [1, 1000000, 123456789, 10 ^ 12, 2 ^ 63] do
    for bonus in [0, 500, 1000, 10000] do
      for kb in [0, 100, 250, 10000] do
        for p in [1, 99999, 100000000, 300000000, u64Max] do
          for coll in [0, 1, 10 ^ 9, 10 ^ 15, u64Max] do
            for (c, l, e) in decimals do
              i := i + 1
              if i % 97 == 0 then
                let target := seizeTarget o bonus
                let qs := collFor target p c l e
                let seize := seizePriced o bonus p coll c l e
                let (lender, borrower, keeper) := seizeSplit coll seize kb
                out := row [num "owed" o, num "bonus_bps" bonus, num "keeper_bps" kb, num "price" p,
                  num "collAmt" coll, num "c_dec" c, num "l_dec" l, num "expo" e, num "q_target" target,
                  num "r_target" (o * (10000 + bonus) % 10000), num "q_seize" qs,
                  num "r_seize" (target * 10 ^ upShift c l e % (p * 10 ^ downShift c l e)), num "seize" seize,
                  num "q_kf" (keeperFee seize kb), num "r_kf" (seize * kb % 10000), num "lender" lender,
                  num "borrower" borrower, num "keeper" keeper,
                  flag "numeratorArm" (decide (l ≤ c + e)), flag "fits64" (decide (target < 2 ^ 64))] :: out
  return out.reverse

def faultRows : List String := Id.run do
  let mut out : List String := []
  for coll in [0, 1, 9999, 10000, 10 ^ 9, u64Max] do
    for kb in [0, 1, 100, 250, 10000] do
      let (lender, borrower, keeper) := seizeSplit coll coll kb
      out := row [num "collAmt" coll, num "keeper_bps" kb, num "seize" coll, num "q_kf" (keeperFee coll kb),
        num "r_kf" (coll * kb % 10000), num "lender" lender, num "borrower" borrower, num "keeper" keeper] :: out
  return out.reverse

def document : String :=
  "{\n  \"model\": \"formal/specs/loan_math_specs/lean/Proofs/LoanArith.lean\",\n" ++
    ",\n".intercalate [block "interest" interestRows, block "valueAt" valueRows, block "overLine" overRows,
      block "flatFee" feeRows, block "seizure" seizeRows, block "fault" faultRows] ++ "\n}"

end LoanVectors

def main : IO Unit := IO.println LoanVectors.document
