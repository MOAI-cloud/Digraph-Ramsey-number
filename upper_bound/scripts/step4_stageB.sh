#!/usr/bin/env bash
# Step 4 -- Stage B: no free(6) graph on 31 vertices has a vertex of degree 10.
#
# After step 3 every degree is 9 or 10, and not all are 9 (31 * 9 is odd), so some v has degree 10, type (5,5).
# Then |I(v)| = 20 and I(v) has at most 70 arcs (README, Lemma 2), so I(v) is one of the 153,623 graphs of
# data/free5/s20_le70.txt.  "glue 6 5 5 s20_le70.txt --mindeg 9" lists every free(6) graph v + N+(v) + N-(v) + I(v)
# on 31 vertices with all degrees >= 9 built on each of them.  It finds none.
#
# This is the long step: about 110 thread-hours (the original run: 103 slices of 1,500 graphs, 4 threads each,
# 21-34 minutes per slice, 27.9 hours of glue wall time in all).  Slices are resumable; a slice is finished when its
# log has glue's summary line.
#
#   usage: PAR=6 THR=4 scripts/step4_stageB.sh               all 103 slices (PAR slices at a time, THR threads each)
#          SLICES="0 76500" THR=8 scripts/step4_stageB.sh     only the slices that start at these offsets
#   The logs go to work/stageB/; the check at the end is scripts/check_stageB_logs.py.
set -euo pipefail
UB=$(cd "$(dirname "$0")/.." && pwd); W=$UB/work/stageB
CAT=$UB/data/free5/s20_le70.txt; STEP=1500; PAR=${PAR:-1}; THR=${THR:-4}
mkdir -p "$W"
[ -x "$UB/build/glue" ] || "$UB/scripts/build.sh"
TOTAL=$(grep -c . "$CAT")
OFFSETS=${SLICES:-$(seq 0 $STEP $((TOTAL - 1)))}
export UB W CAT STEP THR
printf '%s\n' $OFFSETS | xargs -P "$PAR" -I{} bash -c '
  f=$W/slice_{}.log
  if grep -q "^q=6" "$f" 2>/dev/null; then exit 0; fi
  { echo "# $(date -Is) glue 6 5 5 data/free5/s20_le70.txt --mindeg 9 --from {} --count $STEP --threads $THR"
    "$UB/build/glue" 6 5 5 "$CAT" --mindeg 9 --threads $THR --from {} --count $STEP --out "$W/slice_{}.out"
    echo "exit=$?"; } > "$f" 2>&1'
if [ -n "${SLICES:-}" ]; then python3 "$UB/scripts/check_stageB_logs.py" "$W" --partial
else python3 "$UB/scripts/check_stageB_logs.py" "$W"; fi
