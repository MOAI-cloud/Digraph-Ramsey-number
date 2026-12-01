#!/bin/bash
# run_tests.sh -- oracle tests for glue.   usage: ./run_tests.sh     (output is copied to tests.log)
# Oracles: complete catalogues /home/moai/Desktop/Ramsey/explore/cat/c_<q>_<M>.txt produced by the independent
# one-vertex-extension program ext.cpp; certified minimum arc numbers for q=5; a known 29-vertex free(6) graph.
cd "$(dirname "$0")" || exit 1
exec > >(tee tests.log) 2>&1
CAT=/home/moai/Desktop/Ramsey/explore/cat
THREADS=${THREADS:-6}
T=$(pwd)/tmp_tests_$$; mkdir -p "$T"; trap 'rm -rf "$T"' EXIT
NFAIL=0; NPASS=0; GLUE=./glue; VARIANT=""
pass() { echo "PASS  $*"; NPASS=$((NPASS+1)); }
fail() { echo "FAIL  $*"; NFAIL=$((NFAIL+1)); }
T0=$(date +%s)
echo "=== build ($(date))"
g++-13 -O3 -march=native -fopenmp -o glue glue.cpp 2> "$T/build.log" && pass "build glue" || { fail "build glue"; cat "$T/build.log"; exit 1; }
g++-13 -O2 -o tool tool.cpp 2> "$T/build.log" && pass "build tool" || { fail "build tool"; exit 1; }

# union over all degrees d = a+b and all J in c_<q-1>_<M-1-d> of the glue outputs  ->  $T/u.txt
# usage: union q M [glue options]
union() {
  local q=$1 M=$2; shift 2
  : > "$T/all.txt"
  for ((d=0; d<M; d++)); do
    local m=$((M-1-d))
    if [ $m -eq 0 ]; then echo EMPTY > "$T/J.txt"; else
      [ -s $CAT/c_$((q-1))_$m.txt ] || continue          # no free(q-1) graph on m vertices
      cp $CAT/c_$((q-1))_$m.txt "$T/J.txt"
    fi
    for ((a=0; a<=d; a++)); do local b=$((d-a))
      $GLUE $q $a $b "$T/J.txt" --threads $THREADS --out "$T/o.txt" "$@" > "$T/log.txt" 2>&1 || { echo "   glue FAILED: q=$q a=$a b=$b m=$m $*"; cat "$T/log.txt"; return 1; }
      cat "$T/o.txt" >> "$T/all.txt"
    done
  done
  LC_ALL=C sort -u "$T/all.txt" > "$T/u.txt"
}
# usage: oracle_test label q M [glue options]   -- the union must equal the oracle catalogue as a set
oracle_test() {
  local label=$1 q=$2 M=$3; shift 3
  if [ -f $CAT/c_${q}_$M.txt ]; then LC_ALL=C sort $CAT/c_${q}_$M.txt > "$T/or.txt"; else : > "$T/or.txt"; fi
  if union $q $M "$@" && cmp -s "$T/u.txt" "$T/or.txt"; then pass "$label q=$q M=$M opts='$*'$VARIANT graphs=$(wc -l < "$T/u.txt") (= oracle)"
  else fail "$label q=$q M=$M opts='$*' glue=$(wc -l < "$T/u.txt") oracle=$(wc -l < "$T/or.txt")"; fi
}

echo "=== TEST 1: union over all (a,b,J) without options = complete catalogue"
for M in 1 2 3 4 5 6 7 8 9; do oracle_test T1 3 $M; done
for M in 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15; do oracle_test T1 4 $M; done
echo "    (elapsed $(( $(date +%s) - T0 )) s)"

echo "=== TEST 2: the same with --mindeg-apex (every graph has a minimum-degree vertex)"
for M in 1 2 3 4 5 6 7 8 9; do oracle_test T2 3 $M --mindeg-apex; done
for M in 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15; do oracle_test T2 4 $M --mindeg-apex; done
echo "    (elapsed $(( $(date +%s) - T0 )) s)"

echo "=== TEST 2b (extra): --maxdeg-apex, and the engine variants (scalar filters, both orders, no transposition, raw checks)"
for M in 5 8 9 12 13 14 15; do oracle_test T2b 4 $M --maxdeg-apex; done
for M in 4 6 8 9; do oracle_test T2b 3 $M --scalar --order dlx --check-raw; oracle_test T2b 3 $M --order afirst --no-swap --mindeg-apex; done
for M in 7 9 12 13; do
  oracle_test T2b 4 $M --scalar
  oracle_test T2b 4 $M --order dlx --check-raw
  oracle_test T2b 4 $M --order afirst --mindeg-apex --check-raw
  oracle_test T2b 4 $M --scalar --order dlx --mindeg-apex --no-swap
  oracle_test T2b 4 $M --order afirst --no-swap --maxdeg-apex
done
oracle_test T2b 4 11 --scalar --order dlx --mindeg-apex
# a build in which the probe lists are used for every list (GLUE_PROBE_MIN=1), to exercise that code on small cases
if g++-13 -O3 -march=native -fopenmp -DGLUE_PROBE_MIN=1 -o "$T/glue_probe1" glue.cpp 2> "$T/build.log"; then
  GLUE="$T/glue_probe1"; VARIANT=" [probe-min=1 build]"
  for M in 6 8 9; do oracle_test T2b 3 $M; oracle_test T2b 3 $M --order dlx --mindeg-apex; done
  for M in 7 8 12 13 14; do oracle_test T2b 4 $M; oracle_test T2b 4 $M --order dlx --mindeg-apex; oracle_test T2b 4 $M --scalar --order afirst --maxdeg-apex; done
  GLUE=./glue; VARIANT=""
else fail "build probe-min=1 variant"; fi
echo "    (elapsed $(( $(date +%s) - T0 )) s)"

echo "=== TEST 3: q=5 minimum arc numbers via --mindeg-apex --maxarcs (e_min(5,17)=41, e_min(5,18)=50, e_min(5,19)=57)"
# A graph on M vertices with <= K arcs has minimum degree d <= floor(2K/M); with w a minimum-degree vertex, J = H - N[w]
# is free(4) on M-1-d vertices.  So the union over d <= floor(2K/M) with --mindeg-apex --maxarcs K is complete.
minarcs() {   # usage: minarcs M K   -> $T/u.txt
  local M=$1 K=$2 dmax=$((2*$2/$1)); : > "$T/all.txt"
  for ((d=0; d<=dmax; d++)); do
    local m=$((M-1-d)); [ $m -ge 0 ] || continue
    if [ $m -eq 0 ]; then echo EMPTY > "$T/J.txt"; else [ -s $CAT/c_4_$m.txt ] || continue; cp $CAT/c_4_$m.txt "$T/J.txt"; fi
    for ((a=0; a<=d; a++)); do local b=$((d-a))
      ./glue 5 $a $b "$T/J.txt" --mindeg-apex --maxarcs $K --threads $THREADS --out "$T/o.txt" > "$T/log.txt" 2>&1 || { echo "   glue FAILED"; cat "$T/log.txt"; return 1; }
      cat "$T/o.txt" >> "$T/all.txt"
    done
  done
  LC_ALL=C sort -u "$T/all.txt" > "$T/u.txt"
}
for mk in "17 41" "18 50" "19 57"; do
  set -- $mk; M=$1; K=$2
  t1=$(date +%s); minarcs $M $K; n1=$(wc -l < "$T/u.txt"); cp "$T/u.txt" "$T/min_$M.txt"
  minarcs $M $((K-1)); n0=$(wc -l < "$T/u.txt"); t2=$(date +%s)
  if [ "$n1" -ge 1 ] && [ "$n0" -eq 0 ]; then pass "T3 q=5 M=$M: $n1 graph(s) with <= $K arcs, none with <= $((K-1))  ($((t2-t1)) s)"
  else fail "T3 q=5 M=$M: $n1 graphs with <= $K arcs, $n0 with <= $((K-1))"; fi
done
info=$(./tool hexinfo 5 < "$T/min_19.txt" | sort -u)
if [ "$info" = "N=19 arcs=57 mindeg=6 maxdeg=6 valid=1" ]; then pass "T3 the 19-vertex 57-arc graph(s) are 6-regular and valid: $info"; else fail "T3 19-vertex graphs: $info"; fi
echo "    (elapsed $(( $(date +%s) - T0 )) s)"

echo "=== TEST 4: q=6 regeneration of a known 29-vertex free(6) graph G from J = G - N[w]   (no pruning options used)"
if [ ! -s g29.txt ]; then
  ( cd /home/moai/Desktop/Ramsey/explore && OMP_NUM_THREADS=4 ./sa 29 6 100 3 1.0 0.15 40000000 7 2>/dev/null | grep ARCS | head -1 | sed 's/^ARCS/29/' ) > g29.txt
fi
ginfo=$(./tool info 6 < g29.txt | head -1); echo "    G: $ginfo"
case "$ginfo" in *"N=29"*"valid(q=6)=1"*) pass "T4 g29.txt is a valid free(6) graph on 29 vertices";; *) fail "T4 g29.txt invalid: $ginfo";; esac
CG=$(./tool canon < g29.txt)
for w in 3 13 0; do
  read a b hex < <(./tool nbhd $w < g29.txt)
  echo "$hex" > "$T/Jw.txt"
  t1=$(date +%s)
  out=$(./glue 6 $a $b "$T/Jw.txt" --threads $THREADS --out "$T/ow.txt" 2>&1 | tail -1); t2=$(date +%s)
  if grep -qx "$CG" "$T/ow.txt"; then pass "T4 w=$w (a=$a b=$b m=$(( ${#hex} / 8 ))): canonical(G) is among the $(wc -l < "$T/ow.txt") outputs  ($((t2-t1)) s)"
  else fail "T4 w=$w (a=$a b=$b): canonical(G) NOT found; $out"; fi
done
# the same with the pruning options that G satisfies (min degree 9, 141 arcs)
for w in 3 0; do
  read a b hex < <(./tool nbhd $w < g29.txt)
  echo "$hex" > "$T/Jw.txt"
  ./glue 6 $a $b "$T/Jw.txt" --threads $THREADS --mindeg 9 --maxarcs 141 --out "$T/ow.txt" > "$T/log.txt" 2>&1
  if grep -qx "$CG" "$T/ow.txt"; then pass "T4 w=$w (a=$a b=$b) with --mindeg 9 --maxarcs 141: canonical(G) is among the $(wc -l < "$T/ow.txt") outputs"
  else fail "T4 w=$w with --mindeg 9 --maxarcs 141: canonical(G) NOT found"; fi
done
echo "    (elapsed $(( $(date +%s) - T0 )) s)"

echo "=== TEST 6 (extra): regeneration from EVERY vertex (completeness principle: H arises from each of its vertices)"
# usage: regen q hexH  -> for every vertex w of H with deg(w) <= mindeg(H)+2: J = H - N[w]; glue (restricted to the
# minimum degree and the number of arcs of H, which keeps the runs short) must output H again.
# (Apex vertices of much larger degree are skipped only because those runs take minutes with an arc bound alone.)
regen() {
  local q=$1 H=$2
  local n=$(echo "$H" | ./tool hexn) w a b hex bad=0 e dmin
  read e dmin < <(echo "$H" | ./tool hexinfo $q | sed 's/.*arcs=\([0-9]*\) mindeg=\([0-9]*\).*/\1 \2/')
  for ((w=0; w<n; w++)); do
    read a b hex < <(echo "$H" | ./tool hexnbhd $w)
    [ $((a+b)) -le $((dmin+2)) ] || continue
    NREGEN=$((NREGEN+1))
    echo "$hex" > "$T/Jw.txt"
    ./glue $q $a $b "$T/Jw.txt" --threads $THREADS --out "$T/ow.txt" --mindeg $dmin --maxarcs $e < /dev/null > "$T/log.txt" 2>&1 || { bad=$((bad+1)); continue; }
    grep -qx "$H" "$T/ow.txt" || bad=$((bad+1))
  done
  return $bad
}
regen_file() {   # usage: regen_file label q file
  local bad=0 cnt=0 H t1=$(date +%s); NREGEN=0
  while read H; do regen $2 "$H" || bad=$((bad+1)); cnt=$((cnt+1)); done < "$3"
  [ $bad -eq 0 ] && [ $cnt -ge 1 ] && pass "T6 q=$2: $1: $cnt graph(s), regenerated from each vertex of degree <= mindeg+2 ($NREGEN apex vertices in total)  ($(( $(date +%s) - t1 )) s)" || fail "T6 q=$2: $1: $bad of $cnt graphs NOT regenerated from some vertex"
}
sed -n '1~3p' "$T/min_17.txt" > "$T/s17.txt";   regen_file "17 vertices, 41 arcs (every 3rd graph)" 5 "$T/s17.txt"
sed -n '1~600p' "$T/min_18.txt" > "$T/s18.txt"; regen_file "18 vertices, 50 arcs (every 600th graph)" 5 "$T/s18.txt"
regen_file "19 vertices, 57 arcs" 5 "$T/min_19.txt"
./glue 5 4 4 $CAT/c_4_13.txt --mindeg-apex --threads $THREADS --out "$T/h22.txt" > "$T/log.txt" 2>&1
regen_file "22 vertices, 8-regular" 5 "$T/h22.txt"
t1=$(date +%s); bad=0
for w in 5 12 20 27; do
  read a b hex < <(./tool nbhd $w < g29.txt); echo "$hex" > "$T/Jw.txt"
  ./glue 6 $a $b "$T/Jw.txt" --threads $THREADS --mindeg 9 --maxarcs 141 --out "$T/ow.txt" > "$T/log.txt" 2>&1 || bad=$((bad+1))
  grep -qx "$CG" "$T/ow.txt" || bad=$((bad+1))
done
[ $bad -eq 0 ] && pass "T6 q=6: G (29 vertices) regenerated from 4 further vertices w with --mindeg 9 --maxarcs 141  ($(( $(date +%s) - t1 )) s)" || fail "T6 q=6: $bad failures"
echo "    (elapsed $(( $(date +%s) - T0 )) s)"

echo "=== TEST 5 (extra): --exists, memory guard, input conventions"
out=$(./glue 5 4 4 $CAT/c_4_13.txt --mindeg-apex --exists --threads $THREADS 2>&1)
case "$out" in *"FOUND "*"exists=YES"*) pass "T5 --exists finds the 8-regular 22-vertex free(5) graph";; *) fail "T5 --exists: $out";; esac
out=$(./glue 5 4 4 $CAT/c_4_14.txt --exists --threads $THREADS 2>&1)
case "$out" in *"exists=NO"*) pass "T5 --exists reports NO for q=5, a=b=4, J = the free(4) graph on 14 vertices (no free(5) graph on 23 vertices of this shape)";; *) fail "T5 --exists NO: $out";; esac
./glue 4 2 2 $CAT/c_3_6.txt --max-results 5 --threads $THREADS > "$T/log.txt" 2>&1; rc=$?
[ $rc -eq 5 ] && pass "T5 memory guard aborts with exit code 5 (no silent truncation)" || fail "T5 memory guard: exit code $rc"
printf 'EMPTY\n\n# comment\n-\n' > "$T/J.txt"
out=$(./glue 3 1 1 "$T/J.txt" --threads 1 --out "$T/o.txt" 2>&1 | tail -1)
case "$out" in *"J=2 "*"distinctH=2 "*) pass "T5 EMPTY / '-' / blank / comment lines";; *) fail "T5 EMPTY handling: $out";; esac
out=$(./glue 4 4 0 $CAT/c_3_5.txt --threads 1 2>&1 | tail -1)
case "$out" in *"distinctH=0 "*) pass "T5 a > q-1 gives no graph";; *) fail "T5 a > q-1: $out";; esac

echo "=== SUMMARY: $NPASS passed, $NFAIL failed, total time $(( $(date +%s) - T0 )) s  ($(date))"
[ $NFAIL -eq 0 ] && echo "ALL TESTS PASSED" || echo "SOME TESTS FAILED"
exit $NFAIL
