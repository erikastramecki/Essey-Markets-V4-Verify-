#!/bin/bash
# One command for the GLUE gap evidence (D1).
# From the repo root, or from anywhere:
#   bash formal/evidence/arg-glue-2-six/rerun.sh
# Re-runs the pure-python checks and diffs them against the stored outputs.
# A trailing wall= line is ignored. sha256sum -c then checks every file in SHA256SUMS.
# -I ignores PYTHON* variables, so -B is what keeps __pycache__ out of this folder.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
strip() { grep -v '^wall=' "$1" || true; }
run() {
  local script="$1" out="$2" n="${3:-}"
  if [ -n "$n" ]; then python3 -I -B "$script" "$n" > "$TMP/out"
  else python3 -I -B "$script" > "$TMP/out"
  fi
  if ! diff -u <(strip "$out") <(strip "$TMP/out"); then
    echo "rerun: $out does not match $script" >&2
    exit 1
  fi
  echo "ok $out"
}
run six-check/facts.py six-check/facts.out
run glue/gap1_cofactor.py glue/gap1_cofactor.out
run glue/factor_probe.py glue/factor_probe.out 0
run glue/gap3_bitmulsafe.py glue/gap3_bitmulsafe.out 300
run glue/gap4_babypbk.py glue/gap4_babypbk.out 2000
L=2736030358979909402780800718157159386076813972158567259200215660948447373041
python3 -I -B x-batch3/verify_ecpp.py x-batch3/prime/l.primecert.gp "$L" > "$TMP/ecpp.out"
diff -u x-batch3/prime/py.out "$TMP/ecpp.out"
echo "ok x-batch3/prime/py.out"
sha256sum -c SHA256SUMS
echo "rerun: all stored outputs match"
