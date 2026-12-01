#!/bin/bash
# Independent 31-vertex check (Method 2): for every free(5) graph C on 20 vertices with <= 70 arcs (mine/s20_all.txt),
# try to attach an apex v of type (5,5) with N+(v), N-(v).  Degrees >= 9: Stage A (final/n31_d8_*.txt, glue on the
# unique 22-vertex graph) shows no 31-vertex free(6) graph has a degree-8 vertex.  (Slices finished earlier used
# --mindeg 8, a weaker filter, which is also valid.)  Slices of STEP graphs, resumable:
# a slice is complete when its log contains the summary line starting with "q=6".
cd /home/moai/Desktop/Ramsey/method2
TOTAL=$(wc -l < mine/s20_all.txt); STEP=1500; PAR=${1:-6}; THR=${2:-4}
mkdir -p mine/n31
seq 0 $STEP $((TOTAL-1)) | xargs -P $PAR -I{} bash -c '
  f=mine/n31/slice_{}.log
  if grep -q "^q=6" $f 2>/dev/null; then exit 0; fi
  ./glue 6 5 5 mine/s20_all.txt --mindeg 9 --threads '$THR' --from {} --count '$STEP' --out mine/n31/slice_{}.out > $f 2>&1'
echo ALL_SLICES_DONE
