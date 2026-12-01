/-
Definitions: oriented graphs, transitive triangles, independent sets, free(n) graphs and the
numbers k(n,3).

Everything a reader has to trust in order to understand the statements of this development is in
this file (and in the statements of the theorems in `K63/Main.lean`).  The last section states
the results of the computation that are used as hypotheses.
-/
import Mathlib

namespace K63

/-- An oriented graph on the vertex type `V`.  `arc u v` means that there is an arc `u → v`.
The relation is asymmetric: there are no loops and never arcs in both directions between two
vertices. -/
structure OGraph (V : Type*) where
  /-- `arc u v`: there is an arc from `u` to `v`. -/
  arc : V → V → Prop
  /-- No loops and no two opposite arcs. -/
  asymm : ∀ u v, arc u v → ¬ arc v u

namespace OGraph

variable {V : Type*} (D : OGraph V)

/-- Two vertices are adjacent when there is an arc between them, in one direction or the other. -/
def Adj (u v : V) : Prop := D.arc u v ∨ D.arc v u

/-- `D` contains a transitive triangle: three vertices `s`, `m`, `t` with arcs `s → m`, `m → t`
and `s → t`.  (The three vertices are automatically distinct, since `arc` is asymmetric.) -/
def HasTT : Prop := ∃ s m t, D.arc s m ∧ D.arc m t ∧ D.arc s t

/-- The set `S` of vertices is independent: there is no arc between two of its vertices. -/
def IsIndep (S : Finset V) : Prop := ∀ u ∈ S, ∀ v ∈ S, ¬ D.arc u v

/-- `D` is free(`n`): it has no transitive triangle and no independent set of `n` vertices. -/
def Free (n : ℕ) : Prop := ¬ D.HasTT ∧ ∀ S : Finset V, S.card = n → ¬ D.IsIndep S

section Fintype

variable [Fintype V]

open scoped Classical in
/-- The out-neighbourhood `N⁺(v)`. -/
noncomputable def outN (v : V) : Finset V := Finset.univ.filter fun u => D.arc v u

open scoped Classical in
/-- The in-neighbourhood `N⁻(v)`. -/
noncomputable def inN (v : V) : Finset V := Finset.univ.filter fun u => D.arc u v

open scoped Classical in
/-- The non-neighbourhood `I(v)`: the vertices other than `v` that are not adjacent to `v`. -/
noncomputable def nonN (v : V) : Finset V := Finset.univ.filter fun u => u ≠ v ∧ ¬ D.Adj u v

/-- The degree of `v`: the number of its out-neighbours plus the number of its in-neighbours. -/
noncomputable def deg (v : V) : ℕ := (D.outN v).card + (D.inN v).card

end Fintype

open scoped Classical in
/-- `e(S)`: the number of arcs with both ends in `S`, counted as ordered pairs `(a, b)` of
vertices of `S` with `a → b`. -/
noncomputable def arcsIn (S : Finset V) : ℕ :=
  ((S ×ˢ S).filter fun p => D.arc p.1 p.2).card

end OGraph

/-- `Forces n k`: every oriented graph on `k` vertices contains a transitive triangle or an
independent set of `n` vertices.  (Equivalently: there is no free(`n`) graph on `k` vertices.) -/
def Forces (n k : ℕ) : Prop :=
  ∀ D : OGraph (Fin k), D.HasTT ∨ ∃ S : Finset (Fin k), S.card = n ∧ D.IsIndep S

/-- `k(n,3)`: the least `k` such that every oriented graph on `k` vertices contains a transitive
triangle or an independent set of `n` vertices.

`sInf` of the empty set of natural numbers is `0`, so this definition is only meaningful once the
set is known to be non-empty; `K63.forces_sq` proves that `n ^ 2` belongs to it, and
`K63.kn3_le_iff` that `kn3 n ≤ k` if and only if `Forces n k`. -/
noncomputable def kn3 (n : ℕ) : ℕ := sInf {k | Forces n k}

/-! ### The results of the computation

The proof of `k(6,3) ≤ 31` uses the computation described in Section 3 of the README: the
catalogues of Lemma 3 and the two searches, Stage A and Stage B.  Lean does not repeat it.  Its
results enter the formal development as the explicit hypotheses below.

The upper bound is proved from `Lemma4a` and `Lemma4b`, which are Lemma 4 (a) and (b) of the
README.  `Lemma4a` is in turn proved from `Lemma3b` and `StageA`.  `Lemma4b` combines the
catalogue of Lemma 3 (c) with the search of Stage B; the catalogue is not part of this
development, so `Lemma4b` is not decomposed further. -/

/-- **Lemma 4 (a).**  A free(6) graph on 31 vertices in which every vertex has degree at least 8
has no vertex of degree 8. -/
def Lemma4a : Prop :=
  ∀ D : OGraph (Fin 31), D.Free 6 → (∀ u, 8 ≤ D.deg u) → ∀ v, D.deg v ≠ 8

/-- **Lemma 4 (b).**  In a free(6) graph on 31 vertices in which every vertex has degree at least
9, the non-neighbourhood of a vertex of degree 10 spans more than 70 arcs. -/
def Lemma4b : Prop :=
  ∀ D : OGraph (Fin 31), D.Free 6 → (∀ u, 9 ≤ D.deg u) →
    ∀ v, D.deg v = 10 → 70 < D.arcsIn (D.nonN v)

/-- The subgraph of `D` induced on the set `I` of vertices is isomorphic to `J`: some injective
map `f` from the vertices of `J` has image `I`, and `a → b` in `J` if and only if `f a → f b` in
`D`. -/
def OGraph.IsCopyOn {V W : Type*} (D : OGraph V) (I : Finset V) (J : OGraph W) : Prop :=
  ∃ f : W → V, Function.Injective f ∧ (∀ y, y ∈ I ↔ ∃ x, f x = y) ∧
    ∀ a b, J.arc a b ↔ D.arc (f a) (f b)

/-- The circulant `Z₂₂`: the arcs `i → i + 1, i + 4, i + 10, i + 17` on `ℤ/22`. -/
def Z22 : OGraph (Fin 22) where
  arc i j := j = i + 1 ∨ j = i + 4 ∨ j = i + 10 ∨ j = i + 17
  asymm := by decide +kernel

/-- **Lemma 3 (b).**  Every free(5) graph on 22 vertices is isomorphic to `Z₂₂`. -/
def Lemma3b : Prop :=
  ∀ J : OGraph (Fin 22), J.Free 5 →
    ∃ σ : Equiv.Perm (Fin 22), ∀ a b, J.arc a b ↔ Z22.arc (σ a) (σ b)

/-- **Stage A**, the result of the search of Step 3 of the README.  No free(6) graph on 31
vertices in which every vertex has degree at least 8 has a vertex of degree 8 whose
non-neighbours induce a copy of `Z₂₂`. -/
def StageA : Prop :=
  ∀ D : OGraph (Fin 31), D.Free 6 → (∀ u, 8 ≤ D.deg u) →
    ∀ v, D.deg v = 8 → ¬ D.IsCopyOn (D.nonN v) Z22

end K63
