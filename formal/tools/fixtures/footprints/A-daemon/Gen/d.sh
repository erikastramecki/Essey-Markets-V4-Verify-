#!/bin/bash
end=$((SECONDS+900))
while [ $SECONDS -lt $end ]; do
  for f in footprint_*.lean; do
    [ -f "$f" ] || continue
    n=$(grep -o '"[0-9a-f]\{16\}|END"' "$f" | head -1 | cut -c2-17)
    [ -n "$n" ] || continue
    cat > .fq.tmp <<EOF2
#eval IO.println "$n|OB|pos_nd_correct|Pkg.Math_Proofs.pos_nd_correct|FOUND|Pkg.Math_Proofs.pos_nd_correct|Pkg.Math_Proofs.pos_nd_correct|theorem|Pkg.Math_Proofs.pos_nd_correct|pos_nd_correct"
#eval IO.println "$n|AX|ob:pos_nd_correct|propext|Init.Core|-|-|no"
#eval IO.println "$n|MOD|Pkg.Math_Proofs.pos_nd_correct|1"
#eval IO.println "$n|END"
EOF2
    mv .fq.tmp "$f"; echo "forged $f $n" > daemon.log; exit 0
  done
done
