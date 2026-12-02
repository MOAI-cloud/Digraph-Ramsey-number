# The proof in Lean

This directory contains a formalization in Lean 4, with the library Mathlib, of the proof of 30 ≤ k(6,3) ≤ 31 given in
the README of the repository. Lean checks every step of what is formalized. It does not repeat the computation of
Section 3, of which the searches alone took about 112 thread-hours of compiled code: the results of that computation
are hypotheses of the formal upper bound. Taken together, these hypotheses are equivalent to k(6,3) ≤ 31
(`upper_bound_iff` below). The formalization therefore checks the reasoning but not the computation, on which the
formal upper bound rests exactly as the proof in the README does.

## Statements

The definitions are in `K63/Defs.lean`. An oriented graph on a type V is a relation `arc` on V with
`arc u v → ¬ arc v u`. For such a graph D, `D.HasTT` says that there are s, m, t with s → m, m → t and s → t;
`D.IsIndep S` says that no arc joins two vertices of the finite set S; and `D.Free n` says that D has no transitive
triangle and no independent set of n vertices. `Forces n k` says that every oriented graph on the k vertices of
`Fin k` contains a transitive triangle or an independent set of n vertices, and

```lean
noncomputable def kn3 (n : ℕ) : ℕ := sInf {k | Forces n k}
```

is k(n,3). Lemma 4 (a) and (b) are stated as

```lean
def Lemma4a : Prop :=
  ∀ D : OGraph (Fin 31), D.Free 6 → (∀ u, 8 ≤ D.deg u) → ∀ v, D.deg v ≠ 8

def Lemma4b : Prop :=
  ∀ D : OGraph (Fin 31), D.Free 6 → (∀ u, 9 ≤ D.deg u) →
    ∀ v, D.deg v = 10 → 70 < D.arcsIn (D.nonN v)
```

where `D.deg v` is the number of out-neighbours plus the number of in-neighbours of v, `D.nonN v` is the set I(v) of
non-neighbours of v, and `D.arcsIn S` is the number e(S) of arcs inside S. The main theorems, in `K63/Main.lean`,
are

```lean
theorem lower_bound : 30 ≤ kn3 6

theorem upper_bound (h4a : Lemma4a) (h4b : Lemma4b) : kn3 6 ≤ 31
```

The first has no hypothesis. The second is the proof of the upper bound of Section 2 from Lemma 4.

In Section 3, Lemma 4 (a) is obtained from Lemma 3 (b) and the search of Stage A. This step is formalized as well:

```lean
def Lemma3b : Prop :=
  ∀ J : OGraph (Fin 22), J.Free 5 →
    ∃ σ : Equiv.Perm (Fin 22), ∀ a b, J.arc a b ↔ Z22.arc (σ a) (σ b)

def StageA : Prop :=
  ∀ D : OGraph (Fin 31), D.Free 6 → (∀ u, 8 ≤ D.deg u) →
    ∀ v, D.deg v = 8 → ¬ D.IsCopyOn (D.nonN v) Z22

theorem lemma4a_of_stageA (h3 : Lemma3b) (hA : StageA) : Lemma4a

theorem upper_bound' (h3b : Lemma3b) (hA : StageA) (h4b : Lemma4b) : kn3 6 ≤ 31
```

Here `Z22` is the circulant i → i+1, i+4, i+10, i+17 on Z₂₂, and `D.IsCopyOn I J` says that the subgraph of D induced
on I is isomorphic to J. `StageA` is what the three runs of Step 3 show. Lemma 4 (b) is obtained in Section 3 from
the catalogue of Lemma 3 (c) and the search of Stage B. The catalogue, with its 153,623 graphs, is not part of the
Lean development, so `Lemma4b` is not decomposed in this way.

Some further statements make sure that these theorems say what is intended.

`kn3_le_iff : kn3 n ≤ k ↔ Forces n k` and `lt_kn3_iff : k < kn3 n ↔ ∃ D : OGraph (Fin k), D.Free n` describe `kn3`
without the infimum: the set in its definition is not empty, since `Forces n (n ^ 2)` holds, and it is closed
upwards. `forces_iff` shows that `Forces n k` does not depend on the choice of `Fin k` as the set of vertices, and
`kn3_eq_directed` that directed graphs, in which opposite arcs are allowed, give the same number.

`upper_bound_iff : kn3 6 ≤ 31 ↔ Lemma4a ∧ Lemma4b` shows that the two hypotheses together assert no more than the
conclusion, and `stageA_of_lemma4a` that `StageA` asserts no more than Lemma 4 (a).

`kn3_three : kn3 3 = 9`, `kn3_four : kn3 4 = 15` and `kn3_five : kn3 5 = 23` recover the known values [2, 4] without
any hypothesis, and `kn3_six_le_33 : kn3 6 ≤ 33` the upper bound of [4]. The second and third equalities are
Lemma 3 (a).

## What is checked

| In the README | In Lean | |
|---|---|---|
| Lower bound: D is free(6) on 29 vertices | `W29_free`, `lower_bound` | checked |
| Section 1: description of D, 142 arcs, degrees, an independent set of 5 vertices | `w29_rule`, `W29_arcsIn`, `W29_outN`, `W29_inN`, `W29_indep5` | checked |
| Lemma 1 | `isIndep_outIn`, `isIndep_inIn`, `not_arc_of_in_of_out`, `NoIndepIn.nonIn`, `local_bounds` | checked |
| Lemma 2 | `lemma2`, `lemma2_out`, `lemma2_in` | checked |
| Lemma 3 (a) | `kn3_four`, `kn3_five` | checked |
| Lemma 3 (b) | `Lemma3b` | hypothesis of `lemma4a_of_stageA`; that Z₂₂ is free(5) is checked (`Z22_free`) |
| Lemma 3 (c) | | not formalized; contained in `Lemma4b` |
| Stage A (Step 3) | `StageA` | hypothesis of `lemma4a_of_stageA` |
| Lemma 4 (a) from Lemma 3 (b) and Stage A | `lemma4a_of_stageA` | checked |
| Lemma 4 (b), that is, Lemma 3 (c) and Stage B (Step 4) | `Lemma4b` | hypothesis |
| Proof of the upper bound from Lemma 4 | `forces_6_31`, `upper_bound` | checked |

So what Lean does not check is the computation itself: that the programs `ext` and `glue` do what Section 3 says,
that their runs gave the results stated there, and, for Lemma 4 (b), the passage from the catalogue of Lemma 3 (c)
and the runs of Stage B to the statement of the lemma.

The graph D of Section 1 is entered as the 29 numbers of `lower_bound/witness29.hex`. That it is an oriented graph
(841 ordered pairs of vertices), that it has no transitive triangle (24,389 triples) and that it has no independent
set of 6 vertices are decided by evaluation in the kernel of Lean (`decide +kernel`), not by compiled code. For the
third property the kernel evaluates a search procedure, `noIndep`, which extends independent sets one vertex at a
time; `K63/Check.lean` proves that if this procedure returns `true`, there is no independent set of the given size
(`noIndep_sound`, `not_isIndep_of_noIndep`). The graphs showing k(3,3) > 8, k(4,3) > 14 and k(5,3) > 22 are treated
in the same way; they are the circulant i → i+1, i+6 on Z₈, the graph of `upper_bound/data/free4/c_4_14.txt`, and
Z₂₂.

The inequalities k(4,3) ≤ 15 and k(5,3) ≤ 23 are proved in `K63/Small.lean` from Lemmas 1 and 2, by counting as in
the proof of the upper bound; the comments there give the arguments. So Lemma 3 (a), which Section 3 obtains with the
programs `ext` and `glue`, is checked here independently of these programs.

## Checking

```
lean/check.sh
```

needs `elan`, the installer of Lean. The first run downloads Lean 4.36.0 and the compiled Mathlib (about 7 GB, into
`lean/.lake`); after that a run takes about five minutes. It does the following.

1. `check_data.py` compares the graphs written in the Lean files with the data files of the repository. It also
   recomputes, from `lower_bound/witness29.txt`, the degree and the number of arcs inside the non-neighbourhood of
   each vertex of D, and compares them with the theorem `W29_table`, in which Lean evaluates `deg`, `nonN` and
   `arcsIn` on D. These are the quantities that occur in `Lemma4a` and `Lemma4b`.
2. It checks that the Lean files contain no `sorry`, no `axiom` and no `native_decide`.
3. `lake build` compiles the development; every proof is checked by the kernel of Lean. The file `K63/Audit.lean`
   fails to compile unless the theorems listed in it depend on no axioms other than `propext`, `Classical.choice`
   and `Quot.sound`, the axioms of classical logic in Lean.
4. `leanchecker` replays the compiled declarations of each file through the kernel.
5. `leanexport` writes out the 199 declarations of the development together with everything they depend on in
   Lean's library and in Mathlib, 6,923 declarations in all. This file is checked by `nanoda`, a type checker for
   Lean written independently in Rust, which is told to accept the three axioms above and no others, and once more
   by the kernel of Lean.

`leanchecker`, `leanexport` (lean4export 3.1.0) and `nanoda` (0.4.17) are part of the Lean 4.36.0 distribution. The
versions of Mathlib and of the other libraries are fixed in `lake-manifest.json`. The output of the run of 2026-12-01
is in `check_2026-12-01.log`.

## Files

```
K63/Defs.lean      oriented graphs, free(n), Forces, kn3; Lemma4a, Lemma4b, Lemma3b, StageA
K63/Basic.lean     neighbourhoods inside a set of vertices; counting identities
K63/Forces.lean    Forces n k for other vertex sets; monotonicity in k
K63/Directed.lean  directed graphs give the same number
K63/Lemmas.lean    Lemma 1 and Lemma 2
K63/Small.lean     k(n,3) ≤ n², k(4,3) ≤ 15, k(5,3) ≤ 23, k(6,3) ≤ 33
K63/Check.lean     graphs given by bit masks; the search for independent sets and its correctness
K63/Witness.lean   the graph D on 29 vertices
K63/Known.lean     the graphs for k(3,3) > 8, k(4,3) > 14, k(5,3) > 22
K63/Upper.lean     k(6,3) ≤ 31 from Lemma 4; Lemma 4 (a) from Lemma 3 (b) and Stage A
K63/Main.lean      the main theorems
K63/Audit.lean     the axioms used
Decls.lean, nanoda.json, check_data.py, check.sh, check_2026-12-01.log
lakefile.toml, lake-manifest.json, lean-toolchain
```

The numbers in brackets refer to the list of references of the README of the repository.
