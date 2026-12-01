#!/usr/bin/env bash
# Build the two programs of the upper-bound computation into upper_bound/build/.
#   ext   : complete catalogues of free(n) graphs by one-vertex extension      (src/ext.cpp + src/og.hpp)
#   glue  : complete apex gluing (all free(q) graphs with a given vertex type)  (src/glue.cpp + src/og.hpp)
# Needs GCC with OpenMP (glue uses libstdc++ parallel mode).  CXX=g++-13 ./build.sh to choose the compiler.
#
# src/glue.cpp is kept byte-for-byte as it was run.  It includes og.hpp through an absolute path of the original
# machine, so the build copies it to build/glue.cpp with that one #include line replaced by '#include "og.hpp"'
# (the script checks that nothing else differs).  On the original machine (g++-13 13.3.0, Ryzen 9 7950X3D) the build
# below reproduces the original binaries byte for byte: glue md5 f748f9b9a1079444251520b14ca67dc5, ext md5
# 4b30ab198990279e2f92d20f86edafd9.  On other machines (-march=native) the md5s differ, the code does not.
set -euo pipefail
UB=$(cd "$(dirname "$0")/.." && pwd)
B=$UB/build
mkdir -p "$B"
cp "$UB/src/og.hpp" "$UB/src/ext.cpp" "$B/"
sed 's#^\#include "/home/moai/Desktop/Ramsey/explore/og.hpp"$#\#include "og.hpp"#' "$UB/src/glue.cpp" > "$B/glue.cpp"
ndiff=$(diff "$UB/src/glue.cpp" "$B/glue.cpp" | grep -c '^[<>]' || true)
if [ "$ndiff" -ne 2 ]; then echo "build.sh: unexpected difference between src/glue.cpp and build/glue.cpp" >&2; exit 1; fi
CXX=${CXX:-$(command -v g++-13 || command -v g++)}
FLAGS="-O3 -march=native -fopenmp"
cd "$B"
"$CXX" $FLAGS -o ext ext.cpp
"$CXX" $FLAGS -o glue glue.cpp
echo "built with $("$CXX" --version | head -1)"
md5sum ext glue
