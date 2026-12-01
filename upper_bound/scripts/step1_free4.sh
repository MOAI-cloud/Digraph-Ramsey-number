#!/usr/bin/env bash
# Step 1 -- the free(4) catalogues, from scratch, and comparison with data/free4/.
#
#   ext 4 15 lists every free(4) graph (TT3-free oriented graph without an independent 4-set) on N = 1, ..., 15
#   vertices, one canonical code per isomorphism class, by one-vertex extension (every free(4) graph on N+1 vertices
#   minus a vertex is a free(4) graph on N vertices, and ext tries every way to add the vertex).
#   Expected counts for N = 1..15:  1 2 6 21 108 798 6982 58353 340754 942854 788364 120265 1786 1 0.
#   N = 15 is empty:  KMAX(4) = 14 (no free(4) graph on 15 or more vertices).
#   The proof uses N = 12, 13, 14 (inputs of step 2); they must be byte-identical to data/free4/.
#
#   CROSSCHECK=1 also rebuilds c_4_12 .. c_4_15 with the OTHER program, glue, from the free(3) catalogues
#   (minimum-degree apex gluing, the same method as step 2) and requires the same sets.
#
#   usage: THREADS=8 [CROSSCHECK=1] scripts/step1_free4.sh        (about 10-20 min with 8 threads)
set -euo pipefail
UB=$(cd "$(dirname "$0")/.." && pwd); W=$UB/work/free4; T=${THREADS:-8}
mkdir -p "$W"
[ -x "$UB/build/ext" ] && [ -x "$UB/build/glue" ] || "$UB/scripts/build.sh"
cd "$W"
echo "== step 1: ext 4 15 (threads $T), started $(date -Is)"
start=$(date +%s)
OMP_NUM_THREADS=$T "$UB/build/ext" 4 15 "$W/c" | tee ext_4_15.log
echo "ext finished in $(( $(date +%s) - start )) s"
fail=0
expected=(1 2 6 21 108 798 6982 58353 340754 942854 788364 120265 1786 1 0)
for N in $(seq 1 15); do
  got=$(grep -c . "c_4_$N.txt" || true)
  if [ "$got" != "${expected[$((N-1))]}" ]; then echo "FAIL N=$N: $got graphs, expected ${expected[$((N-1))]}"; fail=1; fi
done
for N in 12 13 14 15; do
  if cmp -s "c_4_$N.txt" "$UB/data/free4/c_4_$N.txt"; then echo "OK   work/free4/c_4_$N.txt == data/free4/c_4_$N.txt ($(grep -c . "c_4_$N.txt" || true) graphs)"
  else echo "FAIL work/free4/c_4_$N.txt differs from data/free4/c_4_$N.txt"; fail=1; fi
done

if [ "${CROSSCHECK:-0}" = 1 ]; then
  echo "== cross-check with glue: free(3) catalogues by ext, then free(4) on 12..15 vertices by apex gluing"
  OMP_NUM_THREADS=$T "$UB/build/ext" 3 9 "$W/c" > ext_3_9.log
  for M in 12 13 14 15; do
    : > "glue_4_$M.all"
    # a minimum-degree vertex w has degree d <= 2*3 = 6 and |I(w)| = M-1-d <= KMAX(3) = 8; out/in-degrees <= 3
    for d in $(seq $(( M - 9 > 0 ? M - 9 : 0 )) 6); do
      m=$(( M - 1 - d ))
      for a in $(seq 0 3); do b=$(( d - a )); [ $b -ge 0 ] && [ $b -le 3 ] || continue
        "$UB/build/glue" 4 $a $b "c_3_$m.txt" --mindeg-apex --threads $T --out g.tmp > g.log 2>&1 \
          || { echo "FAIL glue 4 $a $b c_3_$m.txt"; cat g.log; exit 1; }
        echo "   M=$M d=$d: $(tail -1 g.log)"
        cat g.tmp >> "glue_4_$M.all"
      done
    done
    LC_ALL=C sort -u "glue_4_$M.all" > "glue_4_$M.txt"; rm -f "glue_4_$M.all" g.tmp g.log
    if cmp -s "glue_4_$M.txt" "c_4_$M.txt"; then echo "OK   glue rebuilds c_4_$M exactly ($(grep -c . "glue_4_$M.txt" || true) graphs)"
    else echo "FAIL glue rebuild of c_4_$M differs"; fail=1; fi
  done
fi
if [ $fail = 0 ]; then echo "STEP 1 PASSED"; else echo "STEP 1 FAILED"; exit 1; fi
