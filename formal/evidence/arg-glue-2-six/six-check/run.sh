#!/bin/bash
# witness + propagation for every input in in/; usage: bash run.sh <six-check dir>
cd "$1"
for f in in/*.json; do
  b=$(basename $f .json); t=${b%%.*}
  node build/${t}_js/generate_witness.js build/${t}_js/$t.wasm $f wtns/$b.wtns > wtns/$b.log 2>&1 || { echo "[$b] WITNESS FAIL: $(tail -2 wtns/$b.log)"; continue; }
  python3 -I r1cs_prop.py build/$t.r1cs wtns/$b.wtns build/$t.sym $b
done
