# 30 ≤ k(6,3) ≤ 31

For n ≥ 2, let k(n,3) be the digraph Ramsey number r(I_n, L_3): the least integer k such that every oriented graph
on k vertices contains a transitive triangle or an independent set of n vertices. Here an oriented graph has no
loops and at most one arc between any two vertices, and a transitive triangle consists of three vertices s, m, t
with arcs s → m, m → t and s → t. An oriented graph with neither a transitive triangle nor an independent set of n
vertices is called free(n) below; in [4] such graphs are called {I_n, L_3}-free. Induced subgraphs of free(n) graphs
are free(n), so k(n,3) is one more than the largest number of vertices of a free(n) graph.

In r(I_n, L_3), I_n stands for an independent set of n vertices and L_3 for the transitive tournament on three
vertices. The name digraph Ramsey number is the one used by Larson and Mitchell [3], who write r(K\*\_n, L_3);
Ihringer, Rajendraprasad and Weinert [4] write r(I_n, L_3) and speak of oriented Ramsey numbers, and Orden [6] calls
k(6,3) the Erdős–Rado number. The notation k(n,m) is that of Erdős Problem #112 [5], a problem of Erdős and Rado [1]
in which the transitive triangle is replaced by a transitive tournament on m vertices; k(n,3) is the case m = 3. In
[3] and [5] the graphs are directed graphs, in which two vertices may be joined by arcs in both directions. This
gives the same number, because deleting one arc from each such pair changes no independent set and creates no
transitive triangle. The values k(3,3) = 9 [2], k(4,3) = 15 and k(5,3) = 23 [4] are known.

**Theorem.** 30 ≤ k(6,3) ≤ 31.

Orden [6] proved 30 ≤ k(6,3) ≤ 32. The lower bound is shown here by another free(6) graph on 29 vertices, with
142 arcs where the graph of [6] has 140 (Section 1). The upper bound improves the previous bound k(6,3) ≤ 32 of [6]:
there is no free(6) graph on 31 vertices. Its proof (Section 2) combines two elementary lemmas with an exhaustive
computer search, described in Section 3. Section 4 explains how to repeat the computation. Section 5 describes a
formalization of the proof in Lean, in which the results of the computation are hypotheses: it checks the reasoning
of Section 2, not the computation.

## 1. The lower bound

![Figure 1](figures/witness29.png)

*Figure 1. A free(6) graph on 29 vertices. Vertex i is drawn at position 12i (mod 29), counted clockwise from the
top; in this order every arc is a chord between vertices at least four positions apart. The ten arcs drawn in red
are the exceptions to the circulant pattern described below. The adjacency matrix, with the vertices in their
natural order, is in `figures/witness29_matrix.pdf`.*

The file `lower_bound/witness29.txt` lists the 142 arcs of a graph D on the vertices 0, 1, …, 28. With indices
taken modulo 29, D consists of

- the arcs i → i+1, i+8, i+20 and i+27 for all i, except the eleven arcs 24 → 25, 13 → 21, 14 → 22, 15 → 23,
  16 → 24, 22 → 13, 23 → 14, 24 → 15, 14 → 12, 25 → 23, 26 → 24;
- the arcs i → i+13 for 0 ≤ i ≤ 12 and i → i+15 for 13 ≤ i ≤ 26;
- the ten arcs 13 → 23, 14 → 24, 22 → 25, 23 → 26, 24 → 27, 24 → 13, 25 → 21, 26 → 22, 27 → 23, 28 → 24.

So D is close to the circulant on Z₂₉ with connection set {1, 8, 13, 20, 27}, which contains no transitive triangle
but does contain independent sets of six vertices; D shares 118 of its 145 arcs.

The script `lower_bound/verify_witness.py` checks, by exhaustive enumeration and with nothing but the Python standard
library, that D is an oriented graph, that none of the 29·28·27 ordered triples of vertices forms a transitive
triangle, and that none of the C(29,6) = 475,020 sets of six vertices is independent:

```
python3 lower_bound/verify_witness.py
```

It runs in under a second. The independence number of D is exactly 5, and every vertex has out-degree and
in-degree 4 or 5. The same files describe D as an adjacency matrix (`witness29_adjacency.txt`) and in the hexadecimal
format of the catalogues below (`witness29.hex`).

## 2. The upper bound

![Figure 2](figures/upper_bound31.png)

*Figure 2. The objects in the proof that there is no free(6) graph on 31 vertices. In (a), the arcs between N⁺(v)
and N⁻(v) all point from N⁺(v) to N⁻(v) (thick arrow), and grey lines stand for arcs, in either direction, between
the neighbours of v and I(v). The graphs in (b) and (c) are drawn with vertex i at position 7i (mod 22) and 3i
(mod 20); the graph in (c) is line 69,168 of `upper_bound/data/free5/s20_le70.txt`.*

For a vertex v of an oriented graph D, let N⁺(v) and N⁻(v) be its out- and in-neighbourhood,
N(v) = N⁺(v) ∪ N⁻(v), and let I(v) = V(D) ∖ ({v} ∪ N(v)) be the set of its non-neighbours. The degree of v is
|N(v)| = |N⁺(v)| + |N⁻(v)|. For sets X, Y of vertices, e(X) is the number of arcs inside X and e(X, Y) the number of
arcs between X and Y. Let KMAX(q) be the largest number of vertices of a free(q) graph, so that
k(q,3) = KMAX(q) + 1.

Lemma 2 is due to Ihringer, Rajendraprasad and Weinert (Lemma 3.3 in the arXiv version of [4]), where the first
assertion of Lemma 1 is also noted. Both proofs are short and are given here to keep the argument self-contained.

**Lemma 1.** Let D be free(n) and let v be a vertex of D. Then N⁺(v) and N⁻(v) are independent, so v has at most
n − 1 out-neighbours and at most n − 1 in-neighbours; every arc between N⁺(v) and N⁻(v) goes from N⁺(v) to N⁻(v);
and D[I(v)] is free(n − 1), so |I(v)| ≤ KMAX(n − 1).

*Proof.* If x, y ∈ N⁺(v) and x → y, then v → x, x → y, v → y is a transitive triangle, and similarly for N⁻(v).
If x ∈ N⁺(v), y ∈ N⁻(v) and y → x, then y → v, v → x, y → x is a transitive triangle. An independent set of n − 1
vertices in I(v), together with v, would be an independent set of n vertices. ∎

**Lemma 2** ([4])**.** Let D be free(n), let v be a vertex of D, and let S be N⁺(v) or N⁻(v), with |S| = n − 1. Then
e(S, I(v)) ≥ 2|I(v)| − 2(n − 1).

*Proof.* S is independent by Lemma 1, so every y ∈ I(v) has a neighbour in S, for otherwise S ∪ {y} would be an
independent set of n vertices. For u ∈ S, let P_u be the set of vertices of I(v) whose only neighbour in S is u. If
y, y′ ∈ P_u were not adjacent, (S ∖ {u}) ∪ {y, y′} would be an independent set of n vertices; so any two vertices of
P_u are adjacent, and P_u ∪ {u} induces a tournament. Every tournament on four vertices has a vertex with two
out-neighbours, which are adjacent, and so contains a transitive triangle. Hence |P_u| ≤ 2, at most 2(n − 1)
vertices of I(v) have exactly one neighbour in S, and all others have at least two. ∎

The remaining ingredients are computational; Section 3 explains how they were obtained.

**Lemma 3.**

(a) KMAX(4) = 14 and KMAX(5) = 22.

(b) Up to isomorphism, the only free(5) graph on 22 vertices is the circulant Z₂₂ with arcs i → i+1, i+4, i+10, i+17
(mod 22).

(c) Up to isomorphism, the free(5) graphs on 20 vertices with at most 70 arcs are the 153,623 graphs listed in
`upper_bound/data/free5/s20_le70.txt`.

Part (a) is known: it says that k(4,3) = 15 and k(5,3) = 23, which [4] proves by hand. Parts (b) and (c) are results
of the computation of Section 3, and no proof of them without a computer is known. The graph Z₂₂ is the one given in
[4] to show that k(5,3) > 22, but [4] does not show that it is the only one; part (b) is listed in [6] among side
facts found by a SAT enumeration that is not certified there. Part (c) is new.

**Lemma 4.** Let D be a free(6) graph on 31 vertices in which every vertex has degree at least 8.

(a) No vertex of D has degree 8.

(b) If every vertex of D has degree at least 9, then no vertex v of D with degree 10 has e(I(v)) ≤ 70.

Lemma 4 is also a result of the computation. Part (a) is among the same side facts of [6]: there, too, degree 8 is
excluded by gluing onto Z₂₂ (as in Step 3 below), and it is noted that a free(6) graph on 31 vertices would then have
every degree 9 or 10 and a vertex of degree 10, as in the proof below. Part (b) is new.

*Proof of the upper bound.* Let D be a free(6) graph on 31 vertices and v a vertex of D. By Lemma 1, v has at most
five out-neighbours and five in-neighbours, so its degree is at most 10, and |I(v)| ≤ 22 by Lemma 3(a), so its degree
is at least 30 − 22 = 8. By Lemma 4(a) no vertex has degree 8. The degrees cannot all be 9, since 31 · 9 is odd, so
some vertex v has degree 10; then |N⁺(v)| = |N⁻(v)| = 5 and |I(v)| = 20. There is no arc between v and I(v), and
every degree is at most 10, so

  2 e(I(v)) + e(N(v), I(v)) = Σ_{y ∈ I(v)} deg(y) ≤ 200,

while Lemma 2, applied to N⁺(v) and to N⁻(v), gives e(N(v), I(v)) ≥ 2(2 · 20 − 10) = 60. Hence e(I(v)) ≤ 70,
which contradicts Lemma 4(b). So there is no free(6) graph on 31 vertices, and k(6,3) ≤ 31. ∎

## 3. The computation

Two programs do the work.

`ext` (`upper_bound/src/ext.cpp`, with the graph library `og.hpp`) lists the free(n) graphs of each order. It adds
a new vertex in every admissible way to every graph of the previous order and keeps one copy of each isomorphism
class. Since deleting a vertex from a free(n) graph leaves a free(n) graph, the lists are complete.

`glue` (`upper_bound/src/glue.cpp`) solves the following problem exactly. Given q, a, b and a labelled free(q − 1)
graph J, it lists all free(q) graphs obtained from J by adding a vertex w, a set A of a out-neighbours and a set B
of b in-neighbours of w, with no arcs between w and J. Optionally, it requires every degree to be at least a given
number (`--mindeg d`), or at least a + b (`--mindeg-apex`), or at most a given number of arcs (`--maxarcs K`). The
comment at the head of `glue.cpp` derives the conditions it uses. In both programs canonical forms serve only to
discard duplicates; an error there could repeat a graph in a list, but not lose one.

A free(q) graph M with a vertex w of minimum degree d = a + b, with a out- and b in-neighbours, is found by
`glue q a b J --mindeg-apex` when J is (a relabelling of) M[I(w)], which is free(q − 1) on |M| − 1 − d vertices.
The computation consists of four steps.

1. **Free(4) graphs.** `ext 4 15` finds 1, 2, 6, 21, 108, 798, 6982, 58353, 340754, 942854, 788364, 120265, 1786,
   1 and 0 free(4) graphs on 1, …, 15 vertices; in particular KMAX(4) = 14. As a check, `glue` rebuilds the lists on
   12 to 15 vertices from the free(3) graphs, with the same result.
2. **Free(5) graphs** (Lemma 3). In a free(5) graph on 23 vertices every degree would be 8 (Lemma 1), so every
   vertex would have type (4,4) and non-neighbourhood the free(4) graph on 14 vertices; `glue 5 4 4` finds nothing,
   so KMAX(5) = 22. On 22 vertices the minimum degree is 7 or 8, and the runs for the types (3,4), (4,3) over the
   graphs on 14 vertices and (4,4) over those on 13 vertices give Z₂₂ only. A free(5) graph on 20 vertices with at
   most 70 arcs has minimum degree 5, 6 or 7; the nine runs with `--maxarcs 70` over the graphs on 14, 13 and
   12 vertices give the 153,623 graphs of Lemma 3(c).
3. **Stage A** (Lemma 4(a)). If v has degree 8, then D[I(v)] ≅ Z₂₂ and v has type (3,5), (4,4) or (5,3).
   `glue 6 a b c_5_22.txt --mindeg 8` finds nothing for each of the three types.
4. **Stage B** (Lemma 4(b)). `glue 6 5 5 s20_le70.txt --mindeg 9` finds nothing for any of the 153,623 graphs.
   The run took 112 thread-hours, in 103 slices of 1,500 graphs; the first 30 slices used the weaker condition
   `--mindeg 8`. The logs are in `upper_bound/logs/original_stageB/`, and `check_stageB_logs.py` checks that they
   cover the catalogue exactly once, with no output.

Steps 1 to 3 take a few minutes. They were repeated from this directory on 2026-12-01 and reproduced every
catalogue exactly; one slice of Step 4, chosen at random, was repeated as well (`upper_bound/logs/rerun_2026-12-01/`).

The results were also checked by independent means. SAT solving with LRAT proofs checked by the verified checker
cake_lpr confirms KMAX(4) = 14, KMAX(5) = 22 and the completeness of the free(4) catalogues on 13 and 14 vertices,
and 300 randomly chosen cases of Step 4 were refuted by a SAT solver. The records of these runs are in
`original/explore/`. They give the hash of each formula and the verdict of the checker, but the program that wrote
the formulas is not part of this directory, so these checks cannot be repeated from it.

## 4. Repeating the computation

The checks need Python 3 and GCC with OpenMP; redrawing the figures needs pdflatex with TikZ and the poppler
utilities `pdftoppm` and `pdftocairo`.

```
./verify_all.sh
```

checks the file checksums (`SHA256SUMS`), verifies the 29-vertex graph, builds `ext` and `glue`, repeats Steps 1
to 3 and compares the results with the files in `upper_bound/data/`, checks the logs of Step 4, compares the
working files with the original files (`original/check_originals.py`), redraws the figures and compares the graphs
written in the Lean files with the data. It takes about five minutes with eight threads. Step 4 itself is repeated
with

```
PAR=6 THR=4 upper_bound/scripts/step4_stageB.sh
```

which runs PAR slices at a time with THR threads each, can be interrupted and resumed, and takes about 110
thread-hours in total.

## 5. The proof in Lean

The directory `lean/` contains a formalization of the proof in Lean 4 with the library Mathlib. With `kn3 n`
standing for k(n,3), it proves

```lean
theorem lower_bound : 30 ≤ kn3 6

theorem upper_bound (h4a : Lemma4a) (h4b : Lemma4b) : kn3 6 ≤ 31
```

where `Lemma4a` and `Lemma4b` are the statements of Lemma 4 (a) and (b). Lean does not repeat the computation of
Section 3, so its results are hypotheses of the formal upper bound. The development also proves that k(6,3) ≤ 31 is
equivalent to the conjunction of `Lemma4a` and `Lemma4b`. The two hypotheses therefore assert nothing beyond the
upper bound, but for the same reason the formalization adds nothing to the reliability of the computation: the
formal upper bound rests on Section 3 exactly as the proof of Section 2 does.

What Lean checks is the rest: that the graph D of Section 1 is free(6), by evaluation in the kernel of Lean; Lemmas 1
and 2; Lemma 3 (a), which is proved there from Lemmas 1 and 2 without the programs `ext` and `glue`; and the proof of
the upper bound from Lemma 4. Lemma 4 (a) is derived in Lean from Lemma 3 (b) and the result of Stage A, as in
Step 3, so that k(6,3) ≤ 31 is also proved from these two statements and Lemma 4 (b). The corresponding derivation
of Lemma 4 (b) from Lemma 3 (c) and the result of Stage B is not formalized, because the catalogue of Lemma 3 (c) is
not part of the Lean development. The development also recovers k(3,3) = 9, k(4,3) = 15, k(5,3) = 23 and
k(6,3) ≤ 33 without hypotheses.

No proof is left unfinished, no axiom is added to the three axioms of classical logic in Lean, and no compiled code
is trusted. Besides the kernel of Lean, the proofs were checked with `leanchecker` and, after export together with
everything they depend on in the libraries, with the independent type checker `nanoda`. The file `lean/README.md`
gives the definitions, the correspondence with the lemmas above and the details of these checks, and

```
lean/check.sh
```

repeats them. This needs `elan`, the installer of Lean, and downloads about 7 GB the first time.

## 6. Files

```
lower_bound/          the 29-vertex graph: witness29.txt (arcs), witness29_adjacency.txt, witness29.hex,
                      verify_witness.py, and witness29_provenance.txt (its relabelling from original/)
upper_bound/src/      ext.cpp, glue.cpp, og.hpp
upper_bound/data/     free4/c_4_12.txt ... c_4_15.txt, free5/c_5_22.txt (Z22), free5/s20_le70.txt
upper_bound/scripts/  build.sh, step1_free4.sh ... step4_stageB.sh, check_stageB_logs.py
upper_bound/logs/     the logs of Step 4, and those of the repetition on 2026-12-01
original/             the original files of the computation, with a description in original/README.md
figures/              witness29, witness29_matrix, upper_bound31 (pdf, svg, png) and make_figures.py
lean/                 the proof in Lean (Section 5), with a description in lean/README.md
verify_all.sh, SHA256SUMS
```

The catalogue files contain one graph per line: a graph on the vertices 0, …, n − 1 is written as n blocks of eight
hexadecimal digits, the block of vertex i being the bit mask of its out-neighbours, in which the bit of value 2^j
stands for vertex j.

## References

1. P. Erdős and R. Rado, Partition relations and transitivity domains of binary relations, J. London Math. Soc. 42
   (1967), 624–633.
2. J.-C. Bermond, Some Ramsey numbers for directed graphs, Discrete Math. 9 (1974), 313–321.
3. J. A. Larson and W. J. Mitchell, On a problem of Erdős and Rado, Ann. Comb. 1 (1997), 245–252.
4. F. Ihringer, D. Rajendraprasad and T. Weinert, New bounds on the Ramsey number r(I_m, L_n), Discrete Math. 344
   (2021), no. 3, 112268; arXiv:1707.09556.
5. T. F. Bloom, Erdős Problem #112, https://www.erdosproblems.com/112, accessed 2026-12-01.
6. T. S. Orden, New bounds on the Erdős-Rado number k(6,3): 30 <= k(6,3) <= 32, Zenodo (2026),
   https://doi.org/10.5281/zenodo.24064870.
