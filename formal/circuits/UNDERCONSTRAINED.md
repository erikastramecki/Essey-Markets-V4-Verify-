# Underconstrained intermediates (`--strong`, P4.2.4 item 2)

Every piece was run in `--strong` mode (all signals unique given the inputs), cvc5 5 s, at its tier cap. Results per
piece: `verdicts/SUMMARY.md`. Picus reports **one** counterexample per run, so an `unsafe` row names the signals that
differ in that counterexample; it is not an inventory of every non-unique signal in the piece.

## `unsafe` in `--strong`: the signals that differ, and why each is harmless

| Piece | Signals that differ | Input of the counterexample | Why it is harmless |
|---|---|---|---|
| `iszero` (circomlib `IsZero`) | `inv` | `in = 0` | `out = 1 - in·inv` and `in·out = 0` (`comparators.circom:30-33`): at `in = 0`, `out = 1` whatever `inv` is. `inv` is a hint no output reads |
| `isequal` (`IsEqual`) | `isz.inv` | `in[0] = in[1] = 0` | the same `IsZero.inv` |
| `forceeq` (`ForceEqualIfEnabled`) | `isz.inv` | `in[0] - in[1] = 0` | the same `IsZero.inv` |
| `notidentity` (`NotIdentity`) | `zy.inv` | `x = 1, y = 1` | the same `IsZero.inv` (`circuits/v3/lib/ecdh_blind.circom:10-19`); the piece has no output |
| `pow10_18` (`Pow10(18)`) | `eq[17].isz.inv` | `e = 17` | the same `IsZero.inv` inside the `IsEqual` that matches `e` (`circuits/v3/lib/value.circom:8-30`); `out` is unique (default `safe`) |
| `e2m`, `m2e`, `mdouble` | outputs too (default `unsafe`) | the exceptional inputs `x = 0` / `v = 0` | GLUE.md §4-§5: unreachable from `EcdhBlind`'s checked points |
| `mem_domset` (R2 piece of membership_v4, GLUE.md §8) | `domainIsKeeper.inv` | `domain = 3` | the same `IsZero.inv`; `keeperOut` and `domainGapOut` are equal in both assignments (default `safe`) |
| `fr_nonzero` (R2 piece of funds_read, GLUE.md §8) | `zero.inv` | `amount = 0` | the same `IsZero.inv`; `zeroOut = 1` in both, and the main template then fails `zero.out === 0` |
| `maddsafe` (`MontgomeryAddSafe`) | `dbl.out[1]`, `dbl.lamda` | `in1 = (u, 0)`, `in2` different | the inner doubling at a 2-torsion `in1` (`circuits/v3/lib/escalarmul_safe.circom:36-41`); with `in2 ≠ in1` `sameX = 0` and `out` takes the addition, so `out` is unique; the doubling input is unreachable anyway (GLUE.md §5) |

Expected and not yet seen (strong runs that did not finish, so Picus did not report them):
`EcdhBlind.pPrimeX/pPrimeY` (`ecdh_blind.circom:52-53`), unique only up to an 8-torsion point; no output reads them
(`LINT.md`, and `ARG-GLUE-2-SIX` §6.4 in the audit packet).

## `--strong` not decided (`unknown` or `timeout`): no list from Picus

These pieces have no strong verdict, so this file cannot list their underconstrained intermediates from Picus. Their
default-mode (output) verdict is what the gate reads (GLUE.md §4).

`interest`, `joinsplit2`, `joinsplitc`, `capstep`, `valueat` (timeout 600 s), `collfor` (timeout 600 s),
`divrem64`, `divrem80`, `divrem96`, `ecdh_cut` (1,109 s), `feeflat_cut` (timeout 1,800 s), `feelane` (timeout 3,600 s),
`babyadd`, `bitmulsafe`, `pow10_36`, and, each `timeout` at 3,600 s, `babypbk`, `segmul105`, `segmul148`,
`escmulsafe253`, `ecdh`, `feeflat` (21 pieces).

`DivRem(nb)` has no outputs, so its default `safe` is vacuous; its only meaningful Picus check is `--strong`, and that
is `unknown` for all three widths. Its uniqueness of `q` and `r` (given `num`, `den`) rests on the range argument in
`circuits/v3/lib/divrem.circom:6-11` (both `< 2^nb`, `q·den + r < 2^(2nb) < p`, `r < den`), not on Picus.
