/-
Elementary facts about oriented graphs, neighbourhoods inside a set of vertices, and the counting
identities used later.
-/
import K63.Defs

namespace K63
namespace OGraph

open Finset
open scoped Classical

variable {V : Type*} (D : OGraph V)

/-! ### Arcs and adjacency -/

theorem irrefl (v : V) : ¬ D.arc v v := fun h => D.asymm v v h h

theorem adj_comm (u v : V) : D.Adj u v ↔ D.Adj v u := Or.comm

theorem not_adj_self (v : V) : ¬ D.Adj v v := fun h => h.elim (D.irrefl v) (D.irrefl v)

theorem IsIndep.mono {D : OGraph V} {S T : Finset V} (h : D.IsIndep T) (hST : S ⊆ T) :
    D.IsIndep S :=
  fun u hu v hv => h u (hST hu) v (hST hv)

theorem isIndep_empty : D.IsIndep ∅ := fun u hu => absurd hu (Finset.notMem_empty u)

/-- Adding to an independent set `T` a vertex adjacent to no vertex of `T` gives an independent
set. -/
theorem isIndep_insert {D : OGraph V} {y : V} {T : Finset V} (hT : D.IsIndep T)
    (hy : ∀ t ∈ T, ¬ D.Adj t y) : D.IsIndep (insert y T) := by
  intro a ha b hb hab
  rcases Finset.mem_insert.1 ha with ha1 | ha1 <;> rcases Finset.mem_insert.1 hb with hb1 | hb1
  · subst ha1 hb1
    exact D.irrefl _ hab
  · subst ha1
    exact hy b hb1 (Or.inr hab)
  · subst hb1
    exact hy a ha1 (Or.inl hab)
  · exact hT a ha1 b hb1 hab

/-! ### Transitive triangles -/

/-- Two adjacent out-neighbours of a vertex give a transitive triangle. -/
theorem hasTT_of_out {x y z : V} (hy : D.arc x y) (hz : D.arc x z) (hyz : D.Adj y z) :
    D.HasTT := by
  rcases hyz with h | h
  · exact ⟨x, y, z, hy, h, hz⟩
  · exact ⟨x, z, y, hz, h, hy⟩

/-- Two adjacent in-neighbours of a vertex give a transitive triangle. -/
theorem hasTT_of_in {x y z : V} (hy : D.arc y x) (hz : D.arc z x) (hyz : D.Adj y z) :
    D.HasTT := by
  rcases hyz with h | h
  · exact ⟨y, z, x, h, hz, hy⟩
  · exact ⟨z, y, x, h, hy, hz⟩

/-- Four pairwise adjacent vertices contain a transitive triangle: two of the three arcs at `a`
point the same way. -/
theorem hasTT_of_four {a b c d : V} (hab : D.Adj a b) (hac : D.Adj a c) (had : D.Adj a d)
    (hbc : D.Adj b c) (hbd : D.Adj b d) (hcd : D.Adj c d) : D.HasTT := by
  rcases hab with h1 | h1 <;> rcases hac with h2 | h2 <;> rcases had with h3 | h3
  · exact D.hasTT_of_out h1 h2 hbc
  · exact D.hasTT_of_out h1 h2 hbc
  · exact D.hasTT_of_out h1 h3 hbd
  · exact D.hasTT_of_in h2 h3 hcd
  · exact D.hasTT_of_out h2 h3 hcd
  · exact D.hasTT_of_in h1 h3 hbd
  · exact D.hasTT_of_in h1 h2 hbc
  · exact D.hasTT_of_in h1 h2 hbc

/-! ### Neighbourhoods inside a set `U` of vertices

All the counting is done inside one vertex type: the graph induced on a set `U` is never formed,
and neighbourhoods are taken relative to `U` instead. -/

/-- The out-neighbours of `y` in `U`. -/
noncomputable def outIn (U : Finset V) (y : V) : Finset V := U.filter fun u => D.arc y u

/-- The in-neighbours of `y` in `U`. -/
noncomputable def inIn (U : Finset V) (y : V) : Finset V := U.filter fun u => D.arc u y

/-- The vertices of `U` other than `y` that are not adjacent to `y`. -/
noncomputable def nonIn (U : Finset V) (y : V) : Finset V :=
  U.filter fun u => u ≠ y ∧ ¬ D.Adj u y

/-- The neighbours of `y` in `U`. -/
noncomputable def nbIn (U : Finset V) (y : V) : Finset V := U.filter fun u => D.Adj u y

/-- The number of neighbours of `y` in `U`. -/
noncomputable def degIn (U : Finset V) (y : V) : ℕ := (D.nbIn U y).card

/-- `e(S, I)`: the number of pairs `(s, y)`, `s ∈ S`, `y ∈ I`, with `s` and `y` adjacent. -/
noncomputable def between (S I : Finset V) : ℕ := ∑ y ∈ I, D.degIn S y

/-- `U` contains no independent set of `n` vertices. -/
def NoIndepIn (U : Finset V) (n : ℕ) : Prop := ∀ T ⊆ U, T.card = n → ¬ D.IsIndep T

variable {D}

theorem mem_outIn {U : Finset V} {y u : V} : u ∈ D.outIn U y ↔ u ∈ U ∧ D.arc y u :=
  Finset.mem_filter

theorem mem_inIn {U : Finset V} {y u : V} : u ∈ D.inIn U y ↔ u ∈ U ∧ D.arc u y :=
  Finset.mem_filter

theorem mem_nonIn {U : Finset V} {y u : V} : u ∈ D.nonIn U y ↔ u ∈ U ∧ u ≠ y ∧ ¬ D.Adj u y :=
  Finset.mem_filter

theorem mem_nbIn {U : Finset V} {y u : V} : u ∈ D.nbIn U y ↔ u ∈ U ∧ D.Adj u y :=
  Finset.mem_filter

variable (D)

theorem outIn_subset (U : Finset V) (y : V) : D.outIn U y ⊆ U := Finset.filter_subset _ _

theorem inIn_subset (U : Finset V) (y : V) : D.inIn U y ⊆ U := Finset.filter_subset _ _

theorem nonIn_subset (U : Finset V) (y : V) : D.nonIn U y ⊆ U := Finset.filter_subset _ _

theorem disjoint_outIn_nonIn (U : Finset V) (y : V) : Disjoint (D.outIn U y) (D.nonIn U y) :=
  Finset.disjoint_left.2 fun _ hu hu' => (mem_nonIn.1 hu').2.2 (Or.inr (mem_outIn.1 hu).2)

theorem disjoint_inIn_nonIn (U : Finset V) (y : V) : Disjoint (D.inIn U y) (D.nonIn U y) :=
  Finset.disjoint_left.2 fun _ hu hu' => (mem_nonIn.1 hu').2.2 (Or.inl (mem_inIn.1 hu).2)

/-! ### Counting -/

/-- The neighbours of `y` in `U` are its out-neighbours and its in-neighbours in `U`. -/
theorem degIn_eq (U : Finset V) (y : V) :
    D.degIn U y = (D.outIn U y).card + (D.inIn U y).card := by
  simp only [degIn, nbIn, outIn, inIn, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h := D.asymm u y
  by_cases h1 : D.arc u y <;> by_cases h2 : D.arc y u <;> simp_all [Adj]

/-- A vertex `v` of `U` splits `U` into `v`, its out-neighbours, its in-neighbours and its
non-neighbours. -/
theorem card_eq_of_mem {U : Finset V} {v : V} (hv : v ∈ U) :
    U.card = 1 + (D.outIn U v).card + (D.inIn U v).card + (D.nonIn U v).card := by
  have h1 : (U.filter fun u => u = v).card = 1 := by
    rw [Finset.filter_eq' U v]
    simp [hv]
  rw [← h1, Finset.card_eq_sum_ones U]
  simp only [outIn, inIn, nonIn, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h := D.asymm u v
  have hi := D.irrefl v
  by_cases h0 : u = v
  · subst h0
    simp [hi]
  · by_cases h2 : D.arc u v <;> by_cases h3 : D.arc v u <;> simp_all [Adj]

/-- If `y` is not adjacent to `v`, the neighbours of `y` in `U` are distributed over the
out-neighbours, the in-neighbours and the non-neighbours of `v` in `U`. -/
theorem degIn_split (U : Finset V) {v y : V} (hvy : ¬ D.Adj v y) :
    D.degIn U y =
      D.degIn (D.outIn U v) y + D.degIn (D.inIn U v) y + D.degIn (D.nonIn U v) y := by
  simp only [degIn, nbIn, outIn, inIn, nonIn, Finset.filter_filter, Finset.card_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h := D.asymm u v
  by_cases h0 : u = v
  · subst h0
    simp [hvy]
  · by_cases h1 : D.Adj u y <;> by_cases h2 : D.arc u v <;> by_cases h3 : D.arc v u <;>
      simp_all [Adj]

/-- Summing the previous identity over the non-neighbours of `v`. -/
theorem sum_degIn_nonIn (U : Finset V) (v : V) :
    ∑ y ∈ D.nonIn U v, D.degIn U y =
      D.between (D.outIn U v) (D.nonIn U v) + D.between (D.inIn U v) (D.nonIn U v) +
        D.between (D.nonIn U v) (D.nonIn U v) := by
  simp only [between, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y hy => ?_
  exact D.degIn_split U fun h => (mem_nonIn.1 hy).2.2 ((D.adj_comm _ _).1 h)

theorem sum_card_outIn (S : Finset V) : ∑ y ∈ S, (D.outIn S y).card = D.arcsIn S := by
  simp only [arcsIn, outIn, Finset.card_filter, Finset.sum_product]

theorem sum_card_inIn (S : Finset V) : ∑ y ∈ S, (D.inIn S y).card = D.arcsIn S := by
  simp only [arcsIn, inIn, Finset.card_filter]
  rw [Finset.sum_product_right]

/-- Every arc inside `S` is seen from both of its ends. -/
theorem between_self (S : Finset V) : D.between S S = 2 * D.arcsIn S := by
  simp only [between, degIn_eq, Finset.sum_add_distrib, sum_card_outIn, sum_card_inIn]
  omega

/-! ### Evaluation

The neighbourhoods and `e(S)` are defined with classical decidability.  When `D.arc` and `D.Adj`
are decidable they are the same sets and numbers computed with the decision procedures, so that
they can be evaluated on a given graph. -/

section Decidable

theorem arcsIn_eq_filter [DecidableRel D.arc] (S : Finset V) :
    D.arcsIn S = ((S ×ˢ S).filter fun p => D.arc p.1 p.2).card := by
  unfold arcsIn
  congr

variable [Fintype V]

theorem outN_eq_filter [DecidableRel D.arc] (v : V) :
    D.outN v = Finset.univ.filter fun u => D.arc v u := by
  unfold outN
  congr

theorem inN_eq_filter [DecidableRel D.arc] (v : V) :
    D.inN v = Finset.univ.filter fun u => D.arc u v := by
  unfold inN
  congr

theorem nonN_eq_filter [DecidableEq V] [DecidableRel D.Adj] (v : V) :
    D.nonN v = Finset.univ.filter fun u => u ≠ v ∧ ¬ D.Adj u v := by
  unfold nonN
  congr

end Decidable

/-! ### Sets without large independent sets -/

variable {D}

theorem NoIndepIn.mono {U U' : Finset V} {n : ℕ} (h : D.NoIndepIn U n) (hU : U' ⊆ U) :
    D.NoIndepIn U' n :=
  fun T hT => h T (hT.trans hU)

/-- An independent subset of `U` has fewer than `n` vertices. -/
theorem NoIndepIn.card_lt {U S : Finset V} {n : ℕ} (h : D.NoIndepIn U n) (hS : S ⊆ U)
    (hi : D.IsIndep S) : S.card < n := by
  by_contra hlt
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (not_lt.1 hlt)
  exact h T (hTS.trans hS) hT (hi.mono hTS)

/-- If `U` has no independent set of `n + 1` vertices and `v ∈ U`, the non-neighbours of `v` in
`U` contain no independent set of `n` vertices. -/
theorem NoIndepIn.nonIn {U : Finset V} {n : ℕ} (h : D.NoIndepIn U (n + 1)) {v : V}
    (hv : v ∈ U) : D.NoIndepIn (D.nonIn U v) n := by
  intro T hT hcard hi
  have hvT : v ∉ T := fun hvT => (mem_nonIn.1 (hT hvT)).2.1 rfl
  refine h (insert v T) ?_ ?_ ?_
  · exact Finset.insert_subset hv (hT.trans (D.nonIn_subset U v))
  · rw [Finset.card_insert_of_notMem hvT, hcard]
  · exact isIndep_insert hi fun t ht => (mem_nonIn.1 (hT ht)).2.2

end OGraph
end K63
