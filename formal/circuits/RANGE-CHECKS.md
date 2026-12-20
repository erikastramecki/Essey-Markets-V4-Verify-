# Range checks (P4.2, L3.4)

Sources: `main` 3e196e06e. The full table is generated, not hand-copied:
`python3 -I formal/circuits/range-table.py "$PWD" <files> > formal/circuits/range-table.generated.md` with the six
entries plus every project library file they include (`circuits/v3/lib/{divrem,fee_lane,fee_flat,interest,joinsplit,
note,range,terms2,value,ecdh_blind}.circom`, `circuits/v4/lib/{cap,health_parts,joinsplit_c,lock_v4,state_v4}.circom`).

For each file it lists (a) every `Range`, `Num2Bits`, `U64`, `Bps`, `Bps10k` component with the value it ranges and
its width, and (b) every circomlib comparator (`LessThan`, `LessEqThan`, `GreaterThan`, `GreaterEqThan`) with its two
inputs. "ranged here: yes" means the input is an identifier that a range component in the **same template** bounds at
a width no larger than the comparator's. Every other input is "see note", and each one is argued below.

Why this matters: circomlib's `LessThan(n)` reads bit n of `in[0] + 2^n - in[1]` (`comparators.circom:89-99`,
circomlib 2.0.5). It is only correct when both inputs are below 2^n; a field element near p passes as a small integer
otherwise.

## Inputs the scanner could not match by name (11), each checked by hand

| Site | Input | Bound | Evidence |
|---|---|---|---|
| `circuits/v3/funds_read/funds_read.circom:57` `LessEqThan(68)` | `10 * fee_min` | `fee_min < 2^64`, so `< 2^68` | `minR = Num2Bits(64)` on `fee_min`, `funds_read.circom:54-55` |
| same | `amount` | `< 2^64` | `Note.amt = U64()` on `amount`, `circuits/v3/lib/note.circom:14-15`; `note.amount <== amount`, `funds_read.circom:39` |
| `circuits/v4/loan_action/loan_action.circom:561` `LessThan(64)` | `unlock_s` | `< 2^64` | `lock.unlock_s <== unlock_s` (`loan_action.circom:534`) into `LockV4`, whose `unlockR = U64()` ranges it (`circuits/v4/lib/lock_v4.circom:23-24`) |
| `loan_action.circom:902` `LessEqThan(65)` | `now_s + hb_gap_s` | `< 2^64 + 2^32 < 2^65` | `nowR = Range(64)` and `gapR = Num2Bits(32)` (section 2, `loan_action.circom:282-283, 296-297`) |
| `loan_action.circom:902, 905, 908` | `expiryNew` | `300 · expQ < 300 · 2^55 < 2^64` | `expiryNew <== 300 * expQ` and `expQR = Num2Bits(55)`, `loan_action.circom:684-686` |
| `loan_action.circom:905` | `now_s + 86400` | `< 2^65` | `nowR = Range(64)` |
| `loan_action.circom:911` | `hb_at_s + hb_gap_s` | `< 2^65` | `hbAtR = Range(64)`, `gapR = Num2Bits(32)` (`loan_action.circom:292-293, 296-297`) |
| `loan_action.circom:925` `LessThan(64)` | `low` | equals `pUpSpot` or `pUpEma`, both `< 2^64` | `low <== spotLower.out * (pUpSpot - pUpEma) + pUpEma` with `spotLower.out` a `LessThan` bit (`:920-923`); `pUpSpotR`, `pUpEmaR = Range(64)` (`:300-303`) |
| `circuits/v4/lib/cap.circom:148` `LessEqThan(65)` | `winStart_s + winLen_s` | `< 2^64 + 2^32` | `startR = U64()` in `CapStep` (`cap.circom:134-135`); `winLen_s` is ranged by `CapParams.lenR = Range(32)` (`cap.circom:55-56`), and js4c wires the same signal into both (`circuits/v4/joinsplit/js4c.circom:213, 219`) |
| `cap.circom:157` `LessEqThan(64)` | `capAct` | `< 2^64` | `CapParams.actR = U64()` (`cap.circom:51-52`); same js4c signal (`js4c.circom:211, 217`) |
| `cap.circom:161` `LessEqThan(65)` | `totalNext`, `capWin` | `totalNext = carried + spend < 2^65`; `capWin < 2^64` | `totalR`, `spendR = U64()` in `CapStep` (`cap.circom:136-141`), `carried` is `total` or 0 (`:151`); `CapParams.winR = U64()` (`:53-54`), `js4c.circom:212, 218` |
| `cap.circom:165` `LessEqThan(65)` | `now_s + 120`, `expiry_s` | `< 2^65`; `< 2^64` | `nowR = U64()` (`cap.circom:138-139`); `CapParams.expR = U64()` (`:57-58`), `js4c.circom:214, 220` |

**A trap, not a defect today:** `CapStep` does not range `capAct`, `capWin`, `winLen_s` or `expiry_s` itself; it relies
on its one caller passing the same signals through `CapParams`. A second caller that skips `CapParams` would compare
unranged values. (`grep -rn "CapStep()" circuits/`: `js4c.circom:216` and the Picus wrapper only.)

The `loan_action` appendix of `streams/X-v4batch/ARG-RANGE64.md` (Dec 4) reached the same conclusions for the
loan_action comparators at that commit; the table above re-derives them at 3e196e06e.

## Values that are not ranged, and why that is correct

Field elements that only enter Poseidon, the EdDSA verifier, curve arithmetic or an equality (keys, blinds, salts,
tags, roots, path elements, nonces as hash inputs) need no range: no comparator or integer product reads them. The
generated table lists every value that **is** ranged; a value read by a comparator and absent from it would appear as
"see note" above, and there are no others.

## What this table does not cover

- Products and sums inside `DivRem`, `ValueAt`, `CollFor`, `Interest`, `FeeLane`, `FeeFlat` are argued in each file's
  header comment (for example `circuits/v3/lib/value.circom:30-43`, `circuits/v3/lib/fee_lane.circom:14-23`); they are
  not re-derived here.
- The Move side's integer types for each public value are listed for membership_v4 and loan_action in
  `ARG-RANGE64.md`; deposit, js4, js4c and funds_read are not re-checked against Move types here.
