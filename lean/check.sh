#!/usr/bin/env bash
# Builds the Lean development of this directory and checks it again with other tools.
#
#   lean/check.sh
#
# Needs elan, the installer of Lean (https://lean-lang.org/install).  The first run downloads Lean 4.36.0 and the
# compiled Mathlib library, about 7 GB, into lean/.lake.  After that a run takes about five minutes.
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
MODULES="Defs Basic Forces Directed Lemmas Check Witness Small Known Upper Main Audit"
command -v lake > /dev/null || { echo "FAIL lake not found: install elan first (https://lean-lang.org/install)"; exit 1; }

echo "### 1. the graphs in the Lean files are those of the data files"
python3 check_data.py

echo; echo "### 2. the Lean files contain no unfinished proof, no additional axiom, no evaluation by compiled code"
WORDS='sorry|admit|axiom|native_decide|ofReduceBool|unsafe|partial|opaque|implemented_by|extern|csimp'
if grep -nwE "$WORDS" K63.lean K63/*.lean; then
  echo "FAIL"; exit 1
fi
echo "OK   none of the words $WORDS"

echo; echo "### 3. build: every proof is checked by the kernel of Lean; K63/Audit.lean checks the axioms used"
lean --version
lake exe cache get > /dev/null 2>&1 || { echo "FAIL could not fetch the compiled Mathlib"; exit 1; }
lake build
echo "OK   lake build"

echo; echo "### 4. leanchecker: the compiled declarations of each file are replayed through the kernel"
for m in $MODULES; do
  lake env leanchecker "K63.$m"
  echo "OK   K63.$m"
done

echo; echo "### 5. export of all declarations with everything they depend on; nanoda, then the kernel again"
BIN="$(lean --print-prefix)/bin"
DECLS=$(lake env lean Decls.lean)
echo "     $(echo "$DECLS" | wc -l) declarations of this development"
# shellcheck disable=SC2086
lake env "$BIN/leanexport" K63 -- $DECLS > .lake/k63.export
echo "     export file: $(wc -l < .lake/k63.export) lines"
"$BIN/nanoda_bin" nanoda.json
echo "OK   nanoda"
lake env leanchecker --from-export .lake/k63.export
echo "OK   leanchecker --from-export"

echo; echo "ALL LEAN CHECKS PASSED"
