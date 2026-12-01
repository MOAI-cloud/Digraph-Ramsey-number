#!/usr/bin/env bash
# Step 2 -- the free(5) catalogues used by the proof, rebuilt by minimum-degree apex gluing, and compared with
# data/free5/.
#
# Method (complete): let M be a free(5) graph and w a vertex of minimum degree d = a + b (a = out-, b = in-degree of w,
# both <= 4).  The non-neighbourhood I(w) is a free(4) graph on |M| - 1 - d vertices, so it is (a relabelling of) a
# graph J of the complete catalogue c_4_{|M|-1-d}.  "glue 5 a b J --mindeg-apex [--maxarcs K]" lists every free(5)
# graph obtained from J by adding w, an independent set A of a out-neighbours and an independent set B of b
# in-neighbours of w (all arcs A-B, A-J, B-J free), with every degree >= a + b [and at most K arcs].  M is one of them.
#
#   2a  no free(5) graph on 23 vertices (KMAX(5) = 22): there every degree is 8 (<= 2*4, and >= 23-1-14), so every
#       vertex has type (4,4) and I(w) is the unique free(4) graph on 14 vertices.          glue 5 4 4 c_4_14 -> 0
#   2b  the free(5) graphs on 22 vertices: d = 7 (I(w) in c_4_14, types (3,4), (4,3)) or d = 8 (I(w) in c_4_13,
#       type (4,4)).  The union must be data/free5/c_5_22.txt (ONE graph, the circulant Z22 with jumps 1, 4, 10, 17).
#   2c  the free(5) graphs on 20 vertices with at most 70 arcs: d <= 2*70/20 = 7 and d >= 20-1-14 = 5;
#       d = 5: c_4_14, types (1,4) (2,3) (3,2) (4,1);  d = 6: c_4_13, (2,4) (3,3) (4,2);  d = 7: c_4_12, (3,4) (4,3).
#       The union must be data/free5/s20_le70.txt (153,623 graphs).
#
#   usage: THREADS=8 [CAT4=work/free4] scripts/step2_free5.sh       (about 5 min with 6-8 threads)
#   CAT4 = directory of the free(4) catalogues to glue on (default data/free4; step 1 shows both are identical)
set -euo pipefail
UB=$(cd "$(dirname "$0")/.." && pwd); W=$UB/work/free5; T=${THREADS:-8}
C4=${CAT4:-$UB/data/free4}; case "$C4" in /*) ;; *) C4=$UB/$C4;; esac
mkdir -p "$W"
[ -x "$UB/build/glue" ] || "$UB/scripts/build.sh"
G=$UB/build/glue
cd "$W"
fail=0
run() {   # run <name> <glue args...>: runs glue, logs the command and its summary line, checks the exit code
  local name=$1; shift
  { echo "# $(date -Is) glue $*"; "$G" "$@" --threads $T --out "$name.txt"; echo "exit=$?"; } > "$name.log" 2>&1 || true
  echo "   $name: $(grep '^q=' "$name.log" || echo 'NO SUMMARY LINE')"
  grep -q '^exit=0$' "$name.log" || { echo "FAIL $name: glue did not exit 0"; fail=1; }
  grep -q 'invalidJ=0 badlines=0 ' "$name.log" || { echo "FAIL $name: invalid or unparsable catalogue lines"; fail=1; }
}
echo "== step 2a: free(5) graphs on 23 vertices (catalogue c_4_14 from $C4)"
run m23_44 5 4 4 "$C4/c_4_14.txt"
if [ -s m23_44.txt ] || ! grep -q 'distinctH=0 ' m23_44.log; then echo "FAIL 2a: a free(5) graph on 23 vertices"; fail=1
else echo "OK   no free(5) graph on 23 vertices, so KMAX(5) = 22"; fi

echo "== step 2b: free(5) graphs on 22 vertices"
run m22_34 5 3 4 "$C4/c_4_14.txt" --mindeg-apex
run m22_43 5 4 3 "$C4/c_4_14.txt" --mindeg-apex
run m22_44 5 4 4 "$C4/c_4_13.txt" --mindeg-apex
cat m22_34.txt m22_43.txt m22_44.txt | LC_ALL=C sort -u > c_5_22.txt
if cmp -s c_5_22.txt "$UB/data/free5/c_5_22.txt"; then echo "OK   union == data/free5/c_5_22.txt ($(grep -c . c_5_22.txt || true) graph)"
else echo "FAIL 2b: union differs from data/free5/c_5_22.txt"; fail=1; fi

echo "== step 2c: free(5) graphs on 20 vertices with at most 70 arcs"
for t in "1 4 14" "2 3 14" "3 2 14" "4 1 14" "2 4 13" "3 3 13" "4 2 13" "3 4 12" "4 3 12"; do
  set -- $t
  run "s20_$1$2" 5 $1 $2 "$C4/c_4_$3.txt" --mindeg-apex --maxarcs 70
done
cat s20_??.txt | LC_ALL=C sort -u > s20_le70.txt
if cmp -s s20_le70.txt "$UB/data/free5/s20_le70.txt"; then echo "OK   union == data/free5/s20_le70.txt ($(grep -c . s20_le70.txt || true) graphs)"
else echo "FAIL 2c: union differs from data/free5/s20_le70.txt"; fail=1; fi
if [ $fail = 0 ]; then echo "STEP 2 PASSED"; else echo "STEP 2 FAILED"; exit 1; fi
