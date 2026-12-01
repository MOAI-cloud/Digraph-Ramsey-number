#!/usr/bin/env bash
# Checks everything in this folder except the full Stage B re-run.  About 5 minutes with 8 threads.
#   THREADS=8 ./verify_all.sh                 threads for ext / glue (default 8)
#   STAGEB_SAMPLE=1 ./verify_all.sh           also re-run one random Stage B slice (1,500 graphs; ~15-30 min)
#   SKIP_FIGURES=1 ./verify_all.sh            do not redraw the figures (step 8 needs pdflatex with TikZ)
#   LEAN=1 ./verify_all.sh                    also compile and check the Lean development (lean/check.sh; needs elan,
#                                             and downloads about 7 GB the first time)
# The full Stage B re-run is separate:  PAR=6 THR=4 upper_bound/scripts/step4_stageB.sh   (~110 thread-hours)
set -euo pipefail
cd "$(dirname "$0")"
export THREADS=${THREADS:-8}
UB=upper_bound

echo "### 0. integrity of the shipped files"
if sha256sum -c --quiet SHA256SUMS; then echo "OK   every file matches SHA256SUMS"; else echo "FAIL SHA256SUMS"; exit 1; fi

echo; echo "### 1. lower bound k(6,3) >= 30: the 29-vertex witness"
python3 lower_bound/verify_witness.py

echo; echo "### 2. build ext and glue"
$UB/scripts/build.sh

echo; echo "### 3. step 1: free(4) catalogues from scratch, cross-checked with glue"
CROSSCHECK=1 $UB/scripts/step1_free4.sh | grep -E '^(OK|FAIL|STEP|ext finished)'

echo; echo "### 4. step 2: KMAX(5) = 22, the unique 22-vertex free(5) graph, the 20-vertex catalogue"
$UB/scripts/step2_free5.sh | grep -E '^(OK|FAIL|STEP)'

echo; echo "### 5. step 3 (Stage A): no vertex of degree 8 in a free(6) graph on 31 vertices"
$UB/scripts/step3_stageA.sh | grep -E '^(OK|FAIL|STEP)'

echo; echo "### 6. step 4 (Stage B): the logs of the original run cover all 153,623 graphs and found nothing"
python3 $UB/scripts/check_stageB_logs.py $UB/logs/original_stageB/slices

echo; echo "### 7. the original project files (original/): copies identical, derivations, witnesses, re-runs"
python3 original/check_originals.py

echo; echo "### 8. the figures, redrawn from the data in a temporary directory (needs pdflatex/TikZ and poppler)"
if [ -n "${SKIP_FIGURES:-}" ]; then
  echo "     (SKIP_FIGURES set: figures not redrawn)"
elif command -v pdflatex >/dev/null && command -v pdftoppm >/dev/null && command -v pdftocairo >/dev/null; then
  T=$(mktemp -d)
  mkdir "$T/figures" && cp figures/make_figures.py "$T/figures/" && ln -s "$PWD/lower_bound" "$T/lower_bound" && ln -s "$PWD/upper_bound" "$T/upper_bound"
  python3 "$T/figures/make_figures.py" > /dev/null
  n=0; m=0
  for f in figures/*.pdf figures/*.svg figures/*.png; do m=$((m+1)); cmp -s "$f" "$T/$f" || n=$((n+1)); done
  rm -rf "$T"
  echo "OK   make_figures.py redrew every figure from the data, asserting that the drawn graphs are the data's graphs;"
  echo "     $n of $m image files differ in bytes from the shipped ones (0 expected with the same TeX and poppler)"
else
  echo "     (pdflatex, pdftoppm or pdftocairo not found: figures not redrawn; SKIP_FIGURES=1 silences this step)"
fi

echo; echo "### 9. the formal proof (lean/)"
if [ -n "${LEAN:-}" ]; then
  lean/check.sh
else
  python3 lean/check_data.py
  echo "     (only the graphs in the Lean files were compared with the data; LEAN=1 or lean/check.sh compiles and"
  echo "     checks the Lean development)"
fi

if [ -n "${STAGEB_SAMPLE:-}" ]; then
  off=$(( $(shuf -i 0-102 -n 1) * 1500 ))
  echo; echo "### 10. re-run of the Stage B slice starting at $off (threads $THREADS)"
  SLICES="$off" THR=$THREADS $UB/scripts/step4_stageB.sh
fi

echo; echo "ALL CHECKS PASSED: k(6,3) >= 30 (witness verified); k(6,3) <= 31 (catalogues rebuilt and matched,"
echo "Stage A re-run, Stage B logs complete, all agreeing with the original files; re-run Stage B in full with"
echo "upper_bound/scripts/step4_stageB.sh)."
