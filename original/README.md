# Original files

This directory contains unmodified copies of the files produced by the original computation, under the paths they
had there. Version control does not keep modification times, so theirs are recorded in `modification_times.txt`. The
rest of the directory uses working copies of some of them; `check_originals.py` verifies that each working copy is
identical to its original here, and that the derived files follow from the originals:

```
python3 original/check_originals.py
```

| Path | Content |
|---|---|
| `method2/glue.cpp`, `method2/glue` | the gluing program and the binary that ran all gluing computations (md5 `f748f9b9a1079444251520b14ca67dc5`) |
| `method2/tool.cpp`, `method2/run_tests.sh`, `method2/tests.log` | the test suite of `glue` (comparison with catalogues produced by `ext`, among others) and its log: 127 tests passed |
| `method2/g29.txt` | a second free(6) graph on 29 vertices, as an arc list `i>j` |
| `method2/final/c_5_22.txt` | the free(5) graph on 22 vertices |
| `method2/final/n31_d8_35.txt`, `n31_d8_44.txt`, `n31_d8_53.txt` | the outputs of Step 3 (Stage A) for the types (3,5), (4,4), (5,3); all empty |
| `method2/mine/s20_14.txt`, …, `s20_43.txt` | the nine outputs of Step 2c, one for each type (a,b) |
| `method2/mine/s20_all.txt` | their union: the 153,623 free(5) graphs on 20 vertices with at most 70 arcs |
| `method2/mine/run_n31_slices.sh`, `n31_driver.log` | the script that ran Step 4 (Stage B), and its final line |
| `method2/mine/n31/slice_*.log`, `slice_*.out` | the 103 logs of Step 4 and the corresponding output files, all empty |
| `method2/mine/n31_stage2.log` | progress log of an earlier attempt at Step 4 in a single run, which was replaced by the slices |
| `explore/ext.cpp`, `explore/og.hpp`, `explore/ext` | the extension program, the graph library and the binary that built the free(4) catalogues (md5 `4b30ab198990279e2f92d20f86edafd9`) |
| `explore/cat/c_4_12.txt`, …, `c_4_15.txt` | the free(4) catalogues used in Step 2 |
| `explore/pop29/all29.txt` | 2,716 pairwise non-isomorphic free(6) graphs on 29 vertices; the graph of Figure 1 is line 2573 |
| `explore/cert_cat_4.jsonl` | records of the SAT runs (CaDiCaL, with LRAT proofs checked by cake_lpr) behind the completeness of `c_4_13.txt` and `c_4_14.txt`: the hash of each formula and the verdict of the checker; the proofs themselves were not kept |
| `explore/cert_aux.jsonl` | records of the same kind; the rows of kind `kmax` are the refutations behind KMAX(4) = 14 and KMAX(5) = 22 |
| `explore/xcheck31_sat.jsonl`, `.log` | 300 randomly chosen cases of Step 4, each refuted by a SAT solver |
| `explore/prod_31.jsonl`, `.log` | a direct SAT attack on 31 vertices: 249 of 272 cases refuted, 23 left open (not used in the proof) |

Not included: the free(4) catalogues on 1 to 11 vertices (176 MB). Step 1 regenerates them in under a minute, and
`check_originals.py` compares the regenerated files with the sha256 of the originals, which are listed in it.
