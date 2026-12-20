# Lint (P4.2, P4.2.4 item 5)

Sources: `main` 3e196e06e, on the build server. Raw output: `formal/logs/step5/lint/`.

- `circom <entry> --inspect --O0 -l circuits/v3/node_modules` (circom 2.2.2) on each of the six entries.
- circomspect **0.9.0** (`cargo install circomspect --version 0.9.0 --locked`; binary sha256 in
  `lint/circomspect.sha256`), `-L circuits/v3/node_modules -l WARNING`, run once per entry and once per project library
  file. circomspect reports only on the files it is given as inputs, so the library files are run one by one; the entry
  runs alone would miss them.

## Result against the three classes P4.2.4 item 5 names

| Class | Found | Status |
|---|---|---|
| unsafe `<--` | 3 sites: `circuits/v3/lib/ecdh_blind.circom:52-53` (`pPrimeX`, `pPrimeY`), `circuits/v3/lib/escalarmul_safe.circom:29` (`lamda`, with a division) | each is pinned by constraints (below); no unpinned `<--` |
| assigned but unconstrained | none from `--inspect` (no CA01 in any of the six); circomspect's "not constrained by the template" 3 times, all false positives (below) | clean |
| output not constrained | none (no tool reports one) | clean |

`grep -n '<--'` over the six entries, `circuits/v3/lib/*.circom` and `circuits/v4/lib/*.circom` prints exactly the three
sites above plus two comment lines (`ecdh_blind.circom:23`, `subgroup.circom:32`).

## Each finding

**`<--` sites**
- `ecdh_blind.circom:52-53`: `P' = [8^-1] Pub`, a hint. `BabyCheck(P')` and three Edwards doublings constrain
  `8·P' === Pub` (`ecdh_blind.circom:54-67`). `P'` is unique only up to an 8-torsion point, so it is underconstrained in
  `--strong` mode; no output reads it (`EcdhBlind`'s outputs are `Ex`, `Ey`, `Sx`; `:33-35`, set at `:69-86`). Listed in
  `UNDERCONSTRAINED.md`.
- `escalarmul_safe.circom:29`: `lamda <-- dy (1 - sameX) / (dx + sameX)`, pinned by `lamda * dx === dy` (`:30`) and
  `sameX.out * lamda === 0` (`:31`). The divisor `dx + sameX` is never 0: `dx = 0` forces `sameX = 1`. circomspect's
  "divisor needs to be constrained to be non-zero" is answered by the same two lines.

**circomspect, other warnings (all reviewed, none a defect)**

| File:line | Warning | Why it is not a defect |
|---|---|---|
| `circuits/v3/lib/divrem.circom:68` | `in` not constrained by the template (`Bool`) | `in * (in - 1) === 0` at `:69` is a constraint on `in`; the pass does not count a constraint whose only signal is the input |
| `circuits/v3/lib/fee_flat.circom:27-28` | `q`, `r` not constrained | `q === 0; r === 0;` (`fee_flat.circom:38-39`) pin both; same pattern as above |
| `circuits/v3/lib/divrem.circom:63`, `circuits/v3/lib/merkle.circom:16` | `Num2Bits` may alias | aliasing needs ≥ 254 bits; widths here are `nb ∈ {32, 64}` (`Range`) and `levels = 20` |
| `circuits/v3/lib/value.circom:18, 24` | value assigned to `sum` not used | `sum === 1` (`value.circom:26`) uses it; the pass misreads a `var` used only in a constraint |
| `circuits/v4/loan_action/loan_action.circom:217, 223` | value assigned to `selSum` not used | `selSum === 1` (`:225`) uses it; same false positive |
| `loan_action.circom:561, 894, 921, 925, 953` (9 inputs) | inputs to `LessThan` must be non-negative | each input is ranged at the comparator's width; see `RANGE-CHECKS.md` (the `:561 unlock_s`, `:925 low` rows) and section 2 of `loan_action.circom` (`:279-316`) |
| `circuits/v3/funds_read/funds_read.circom:73-74` | `bindLoSq`, `bindHiSq` in one constraint only | `bindLo`, `bindHi` (public, `:18-19`) appear in no other line (`grep -n bind funds_read.circom`: `:13, 18-19, 73-74, 77`); the squares put each public lane in a constraint so the proof is bound to it. INFERRED intent: the file carries no comment saying so |

**`circom --inspect`**: every warning is CA02, a subcomponent output the parent never reads (121 distinct sites over
the six circuits; list in `lint/*.warn.txt`). All are one of: `Num2Bits` / `Range` / `LessThan` bit outputs used only
as a range check; `EcdhBlind.mul.out[1]` (`S.y`, which the design does not publish: `ecdh_blind.circom:28`);
`segments[i].dbl` inside circomlib's `EscalarMulFix` / `EscalarMulAny` and the project's `EscalarMulSafe`. None is an
unconstrained signal.

## Not covered

circomspect's analysis of circomlib itself (it is passed as a library, not an input). circomlib 2.0.5 is relied on as
pinned (`circuits/v3/package-lock.json`), not linted here.
