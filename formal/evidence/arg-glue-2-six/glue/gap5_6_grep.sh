#!/bin/bash
# Gap 5a + 6: signal-use and instance evidence by grep. Read-only. Run: bash gap5_6_grep.sh <repo root>
# Paths print relative to the repo root. gap5_6_grep.out is this script's run on the current tree (Dec 16, LA sha256
# on its line 2). gap5_6_grep.dec4.out is the Dec 4 run on the V4A worktree whose LA line numbers ARG-GLUE-2.md cites,
# with its absolute worktree paths rewritten to the relative form; its header wording and order are that day's.
set -u
cd "${1:?usage: bash gap5_6_grep.sh <repo root>}" || exit 1
C=circuits
LA=$C/v4/loan_action/loan_action.circom
EB=$C/v3/lib/ecdh_blind.circom
CL=$C/v3/node_modules/circomlib/circuits
CLOSURE="$(mktemp)"
trap 'rm -f "$CLOSURE"' EXIT
echo "== snapshot: sha256 of LA working-tree file, and the circomlib it includes"
sha256sum "$LA"; ls -d "$C/v3/node_modules/circomlib"
echo "== include closure of LA (resolved paths)"
python3 -I -B - "$LA" "$C/v3/node_modules" "$CLOSURE" <<'PY'
import os, re, sys
la, nm, out = sys.argv[1:4]
real_nm = os.path.realpath(nm)
shown = lambda f: os.path.relpath(nm + f[len(real_nm):] if f.startswith(real_nm + os.sep) else f)
seen, todo = [], [os.path.realpath(la)]
while todo:
    f = todo.pop()
    if f in seen: continue
    seen.append(f)
    for inc in re.findall(r'^\s*include\s+"([^"]+)"', open(f).read(), re.M):
        cand = os.path.join(os.path.dirname(f), inc)
        if not os.path.exists(cand): cand = os.path.join(nm, inc)
        assert os.path.exists(cand), inc
        todo.append(os.path.realpath(cand))
seen = sorted(shown(f) for f in seen)
print("\n".join(seen)); print("files:", len(seen))
open(out, "w").write("\n".join(seen) + "\n")
PY
echo "== every BabyAdd()/BabyDbl() instantiation or definition in the include closure"
xargs grep -nE '(BabyAdd|BabyDbl)\(\)' < "$CLOSURE"
echo "== instantiations of the templates that hold one"
xargs grep -nE '= *(BabyDbl|BabyPbk|EscalarMulFix|SegmentMulFix|EscalarMulSafe|SegmentMulSafe|EcdhBlind|FeeFlat|FeeLane)\(' < "$CLOSURE"
echo "== LA lines feeding the four EcdhBlind Pub inputs"
grep -nE 'lane\.t[XY] <==|d[123]\.pub[XY] <==' "$LA"
echo "== gap 6: every use of pPrimeX / pPrimeY"
grep -n 'pPrime' "$EB" "$LA"; echo "(pPrime occurrences in LA, grep -c: $(grep -c pPrime "$LA"))"
echo "== gap 6: every use of d1/d2/d3 (the doubles fed by pPrime) inside EB"
grep -nE '\bd[123]\.' "$EB"
echo "== gap 6: EB outputs are assigned only from"
grep -nE '^\s*(Ex|Ey|Sx) <==' "$EB"
echo "== gap 6: IsZero inv (circomlib comparators.circom)"
grep -n 'inv' "$CL/comparators.circom" | sed -n 1,5p
echo "== gap 6: any '.inv' read in LA, EB, EMS, fee_flat (expect none)"
grep -n '\.inv' "$LA" "$EB" "$C/v3/lib/escalarmul_safe.circom" "$C/v3/lib/fee_flat.circom"; echo "grep rc=$?"
