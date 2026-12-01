# Repetition of the computation, 2026-12-01

These logs come from running the scripts in `upper_bound/scripts/` from this directory, with `ext` and `glue` built
by `build.sh`. The machine was an AMD Ryzen 9 7950X3D (16 cores) under Linux, with g++ 13.3.0; the binaries came out
identical to those of the original computation (`ext` md5 `4b30ab198990279e2f92d20f86edafd9`, `glue` md5
`f748f9b9a1079444251520b14ca67dc5`). Other jobs were running at the same time, so the timings are only indicative.

`step1_free4/`: `THREADS=4 CROSSCHECK=1 scripts/step1_free4.sh`. `ext` produced the free(4) graphs on 1 to 15
vertices in 42 seconds, with the counts given in Section 3 of the README. The lists on 12 to 15 vertices are
identical to those in `data/free4/`, and `glue` rebuilt them from the free(3) graphs with the same result.

`step2_free5/`: `THREADS=4 scripts/step2_free5.sh`. There is no free(5) graph on 23 vertices; on 22 vertices there is
only the graph of `data/free5/c_5_22.txt`; on 20 vertices with at most 70 arcs there are exactly the 153,623 graphs of
`data/free5/s20_le70.txt`, and the rebuilt file is identical to it.

`step3_stageA/`: `THREADS=4 scripts/step3_stageA.sh`. No graph for any of the types (3,5), (4,4), (5,3).

`step4_stageB_sample/`: `SLICES=31500 THR=6 scripts/step4_stageB.sh`, for a slice chosen at random (graphs 31,500 to
32,999 of `s20_le70.txt`). No graph, in 406 seconds on six threads, as in the original log of the same slice. The
script was edited while this run was in progress, so its last line failed to parse after `glue` had finished;
`step4.out` records this and the second invocation, which only checked the log.

Each `glue` log starts with the command line and ends with the exit code; the `.out` files contain the output of
the step scripts.
