# funds_read short mutant list (Z1, kind 31, scope §5.5)

Run: `node circuits/v3/joinsplit/mutants.run.mjs funds_read --only <ids>` (ids below; edits and checks are in `mutants.mjs` / `mutants.checks.mjs`). Each line: id | file | anchor -> replacement | expected result.
The scope's "restore the zero-amount skip" is `zero-skip-restored`: equivalent while `zero.out === 0` stands, so the zero-note kill is carried by `zero-check-off`.

- `floor-off` | funds_read/funds_read.circom | anchor "    atFloor.out === 1;\n" -> "" | killed by: refused: one unit under the floor
- `floor-strict` | funds_read/funds_read.circom | anchor "component atFloor = LessEqThan(68);" -> "component atFloor = LessThan(68);" | killed by: fixture: funds_exact_floor | accepted: a non-flat opening floors at 10 * fee_min
- `floor-reads-max` | funds_read/funds_read.circom | anchor "    atFloor.in[0] <== 10 * fee_min;\n" -> "    atFloor.in[0] <== 10 * fee_max;\n" | killed by: accepted: a non-flat opening floors at 10 * fee_min
- `fee-min-range-off` | funds_read/funds_read.circom | anchor "    minR.in <== fee_min;\n" -> "    minR.in <== 0;\n" | killed by: refused: fee_min 10^-1 mod r (the floor wraps to 1)
- `zero-check-off` | funds_read/funds_read.circom | anchor "    zero.out === 0;\n" -> "" | killed by: refused: zero note under a rate-0 opening
- `zero-skip-restored` | funds_read/funds_read.circom | anchor "    tree.root === root;\n" -> "    signal skip <== IsZero()(amount);\n    (1 - skip) * (tree.root - root) === 0;\n" | EQUIVALENT: zero.out === 0 (funds_read/funds_read.circom:51) refuses every zero amount, the only one the skip frees
- `root-unchecked` | funds_read/funds_read.circom | anchor "    tree.root === root;\n" -> "" | killed by: refused: note not under the root | refused: root + 1
- `commit-unchecked` | funds_read/funds_read.circom | anchor "    commit.out === fee_commit;\n" -> "" | killed by: refused: fee_min lowered under the same commit
- `commit-2-unbound` | funds_read/funds_read.circom | anchor "    commit.inputs[2] <== fee_min;\n" -> "    commit.inputs[2] <== 0;\n" | killed by: any check
- `bind-lo-unconstrained` | funds_read/funds_read.circom | anchor "    signal bindLoSq <== bindLo * bindLo;\n" -> "" | killed by: probe: 4 public signals, each in a constraint
- `bind-hi-unconstrained` | funds_read/funds_read.circom | anchor "    signal bindHiSq <== bindHi * bindHi;\n" -> "" | killed by: probe: 4 public signals, each in a constraint
- `bind-halves-declared-swapped` | funds_read/funds_read.circom | anchor "    signal input bindLo;\n    signal input bindHi;\n" -> "    signal input bindHi;\n    signal input bindLo;\n" | killed by: accepted: other note, index, bind and config
- `note-range-off` | lib/note.circom | anchor "    amt.in <== amount;\n" -> "    amt.in <== 0;\n" | killed by: refused: amount 2^64 in the tree
