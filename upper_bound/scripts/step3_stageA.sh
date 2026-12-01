#!/usr/bin/env bash
# Step 3 -- Stage A: a free(6) graph on 31 vertices has no vertex of degree 8.
#
# Every vertex of a free(6) graph D on 31 vertices has degree >= 30 - KMAX(5) = 8.  If deg(v) = 8, then I(v) has
# 31 - 1 - 8 = 22 vertices and is free(5), so it is the unique such graph Z22 (data/free5/c_5_22.txt), and v has type
# (a,b) = (out, in) in {(3,5), (4,4), (5,3)} (out-, in-degrees <= 5).  D = v + N+(v) + N-(v) + I(v) is then one of the
# graphs listed by "glue 6 a b c_5_22.txt --mindeg 8" (all 31 vertices, every degree >= 8).  All three lists are empty.
#
#   usage: THREADS=8 scripts/step3_stageA.sh        (well under a minute)
set -euo pipefail
UB=$(cd "$(dirname "$0")/.." && pwd); W=$UB/work/stageA; T=${THREADS:-8}
mkdir -p "$W"
[ -x "$UB/build/glue" ] || "$UB/scripts/build.sh"
cd "$W"
fail=0
for ab in "3 5" "4 4" "5 3"; do
  set -- $ab
  name=n31_d8_$1$2
  { echo "# $(date -Is) glue 6 $1 $2 data/free5/c_5_22.txt --mindeg 8 --threads $T"
    "$UB/build/glue" 6 $1 $2 "$UB/data/free5/c_5_22.txt" --mindeg 8 --threads $T --out $name.txt; echo "exit=$?"; } > $name.log 2>&1 || true
  echo "   type ($1,$2): $(grep '^q=' $name.log || echo 'NO SUMMARY LINE')"
  if grep -q '^exit=0$' $name.log && grep -q 'J=1 invalidJ=0 badlines=0 distinctH=0 ' $name.log && [ ! -s $name.txt ]; then :
  else echo "FAIL type ($1,$2)"; fail=1; fi
done
if [ $fail = 0 ]; then echo "OK   no free(6) graph on 31 vertices has a vertex of degree 8"; echo "STEP 3 PASSED"
else echo "STEP 3 FAILED"; exit 1; fi
