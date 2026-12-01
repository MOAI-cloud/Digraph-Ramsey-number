/-
The bounds `k(n,3) ≤ n²`, `k(4,3) ≤ 15`, `k(5,3) ≤ 23` and `k(6,3) ≤ 33`.

The last three are due to Ihringer, Rajendraprasad and Weinert.  Only `k(5,3) ≤ 23` is used for
`k(6,3) ≤ 31`: it bounds the non-neighbourhood of a vertex of a free(6) graph by 22 vertices.
-/
import K63.Lemmas

namespace K63

open Finset
open scoped Classical

/-- To prove `Forces n k` it suffices to refute the existence of an oriented graph on `k`
vertices without transitive triangle and without independent set of `n` vertices. -/
theorem forces_of_false {n k : ℕ}
    (h : ∀ D : OGraph (Fin k), ¬ D.HasTT → D.NoIndepIn Finset.univ n → False) : Forces n k := by
  intro D
  by_contra hcon
  exact h D (fun hTT => hcon (Or.inl hTT)) fun T _ hT hi => hcon (Or.inr ⟨T, hT, hi⟩)

/-! ### The bound `n²` -/

theorem forces_zero (k : ℕ) : Forces 0 k :=
  fun D => Or.inr ⟨∅, Finset.card_empty, D.isIndep_empty⟩

/-- If `Forces n k`, then `Forces (n + 1) (k + 2n + 1)`: in a graph on `k + 2n + 1` vertices
without transitive triangle and without independent set of `n + 1` vertices, a vertex would have
at most `n` out-neighbours, at most `n` in-neighbours and fewer than `k` non-neighbours. -/
theorem Forces.succ {n k : ℕ} (h : Forces n k) : Forces (n + 1) (k + 2 * n + 1) := by
  refine forces_of_false fun D hTT hno => ?_
  obtain ⟨h1, h2, h3, h4⟩ := OGraph.local_bounds hTT hno h
    (Finset.mem_univ (⟨0, by omega⟩ : Fin (k + 2 * n + 1)))
  simp only [Finset.card_univ, Fintype.card_fin] at h4
  omega

/-- `k(n,3) ≤ n²`. -/
theorem forces_sq : ∀ n : ℕ, Forces n (n ^ 2)
  | 0 => forces_zero _
  | n + 1 => by
    have h := (forces_sq n).succ
    have e : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    rw [e]
    exact h

theorem forces_2_4 : Forces 2 4 := forces_sq 2

theorem forces_3_9 : Forces 3 9 := forces_sq 3

namespace OGraph

variable {V : Type*} {D : OGraph V}

/-! ### Sets of 8 vertices without independent set of 3 vertices -/

/-- In a set `M` of 8 vertices without independent set of 3 vertices, every vertex has exactly 4
neighbours in `M`. -/
theorem degIn_eq_four (hTT : ¬ D.HasTT) {M : Finset V} (hno : D.NoIndepIn M 3)
    (hM : M.card = 8) {y : V} (hy : y ∈ M) : D.degIn M y = 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := local_bounds hTT hno forces_2_4 hy
  rw [D.degIn_eq]
  omega

theorem between_self_eq_32 (hTT : ¬ D.HasTT) {M : Finset V} (hno : D.NoIndepIn M 3)
    (hM : M.card = 8) : D.between M M = 32 := by
  unfold between
  rw [Finset.sum_congr rfl fun y hy => degIn_eq_four hTT hno hM hy, Finset.sum_const,
    smul_eq_mul, hM]

/-! ### Lemma 2 at a vertex, summed -/

/-- Let `v ∈ U` have exactly `n` out-neighbours and `n` in-neighbours in `U`, where `U` contains
no independent set of `n + 1` vertices, and let `I` be the set of non-neighbours of `v` in `U`.
Then `4|I| + e(I, I) ≤ Σ_{y ∈ I} deg_U(y) + 4n`, where `e(I, I)` is twice the number of arcs
inside `I`.

Each of the neighbours of `y ∈ I` in `U` lies in `N⁺(v)`, in `N⁻(v)` or in `I`, and Lemma 2
bounds the first two contributions from below. -/
theorem sum_degIn_nonIn_ge (hTT : ¬ D.HasTT) {U : Finset V} {n : ℕ}
    (hno : D.NoIndepIn U (n + 1)) {v : V} (ho : (D.outIn U v).card = n)
    (hi : (D.inIn U v).card = n) :
    4 * (D.nonIn U v).card + D.between (D.nonIn U v) (D.nonIn U v) ≤
      ∑ y ∈ D.nonIn U v, D.degIn U y + 4 * n := by
  have h1 := lemma2_out hTT hno ho
  have h2 := lemma2_in hTT hno hi
  have h3 := D.sum_degIn_nonIn U v
  omega

/-! ### Sets of 14 vertices without independent set of 4 vertices -/

/-- In a set `I` of 14 vertices without independent set of 4 vertices, every vertex has 5 or 6
neighbours in `I`, at most 3 of them out-neighbours and at most 3 in-neighbours. -/
theorem degIn_five_or_six (hTT : ¬ D.HasTT) {I : Finset V} (hno : D.NoIndepIn I 4)
    (hI : I.card = 14) {y : V} (hy : y ∈ I) :
    5 ≤ D.degIn I y ∧ D.degIn I y ≤ 6 ∧ (D.outIn I y).card ≤ 3 ∧ (D.inIn I y).card ≤ 3 ∧
      D.degIn I y + (D.nonIn I y).card = 13 := by
  obtain ⟨h1, h2, h3, h4⟩ := local_bounds hTT hno forces_3_9 hy
  rw [D.degIn_eq]
  omega

/-- Let `w` have exactly 5 neighbours in `I`.  Among the 8 non-neighbours of `w` in `I`, at most
one has exactly 5 neighbours in `I`.

The non-neighbours `M` of `w` span a graph in which every vertex has 4 neighbours.  One of
`N⁺(w)`, `N⁻(w)` has 3 vertices and sends at least 10 arcs to `M` by Lemma 2; the other has 2
vertices and sends at least 5.  So the vertices of `M` have at least `32 + 15 = 47` neighbours in
`I` in total, while 8 vertices with 5 or 6 neighbours each, two of them with 5, would have at
most 46. -/
theorem card_five_nonIn_le_one (hTT : ¬ D.HasTT) {I : Finset V} (hno : D.NoIndepIn I 4)
    (hI : I.card = 14) {w : V} (hw : w ∈ I) (hw5 : D.degIn I w = 5) :
    ((D.nonIn I w).filter fun y => D.degIn I y = 5).card ≤ 1 := by
  obtain ⟨-, -, hA3, hB3, hM13⟩ := degIn_five_or_six hTT hno hI hw
  have hM : (D.nonIn I w).card = 8 := by omega
  have hnoM : D.NoIndepIn (D.nonIn I w) 3 := hno.nonIn hw
  have hMM := between_self_eq_32 hTT hnoM hM
  have hAB : (D.outIn I w).card + (D.inIn I w).card = 5 := by
    rw [← D.degIn_eq]
    exact hw5
  have hnoA : D.NoIndepIn (D.outIn I w ∪ D.nonIn I w) 4 :=
    hno.mono (Finset.union_subset (D.outIn_subset I w) (D.nonIn_subset I w))
  have hnoB : D.NoIndepIn (D.inIn I w ∪ D.nonIn I w) 4 :=
    hno.mono (Finset.union_subset (D.inIn_subset I w) (D.nonIn_subset I w))
  -- at least 15 adjacent pairs between the neighbours of `w` and `M`
  have h15 : 15 ≤ D.between (D.outIn I w) (D.nonIn I w) +
      D.between (D.inIn I w) (D.nonIn I w) := by
    have hcases : ((D.outIn I w).card = 3 ∧ (D.inIn I w).card = 2) ∨
        ((D.outIn I w).card = 2 ∧ (D.inIn I w).card = 3) := by omega
    rcases hcases with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · have e1 := lemma2 hTT (isIndep_outIn hTT I w) (D.disjoint_outIn_nonIn I w)
        (by rw [hA]; exact hnoA)
      have e2 := lemma2' hTT forces_2_4 (isIndep_inIn hTT I w) (D.disjoint_inIn_nonIn I w)
        (by rw [hB]; exact hnoB)
      omega
    · have e1 := lemma2' hTT forces_2_4 (isIndep_outIn hTT I w) (D.disjoint_outIn_nonIn I w)
        (by rw [hA]; exact hnoA)
      have e2 := lemma2 hTT (isIndep_inIn hTT I w) (D.disjoint_inIn_nonIn I w)
        (by rw [hB]; exact hnoB)
      omega
  have hsum := D.sum_degIn_nonIn I w
  have h6 : ∑ y ∈ D.nonIn I w, (D.degIn I y + if D.degIn I y = 5 then 1 else 0) =
      ∑ _y ∈ D.nonIn I w, 6 :=
    Finset.sum_congr rfl fun y hy => by
      obtain ⟨a, b, -⟩ := degIn_five_or_six hTT hno hI (D.nonIn_subset I w hy)
      split_ifs <;> omega
  rw [Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_const, smul_eq_mul, hM] at h6
  omega

/-- In a set `I` of 14 vertices without independent set of 4 vertices, at most 7 vertices have
exactly 5 neighbours in `I`: such a vertex `w` is adjacent to all the others but at most one, and
it has only 5 neighbours. -/
theorem card_five_le_seven (hTT : ¬ D.HasTT) {I : Finset V} (hno : D.NoIndepIn I 4)
    (hI : I.card = 14) : (I.filter fun y => D.degIn I y = 5).card ≤ 7 := by
  rcases Finset.eq_empty_or_nonempty (I.filter fun y => D.degIn I y = 5) with h0 | ⟨w, hw⟩
  · rw [h0]
    simp
  · obtain ⟨hwI, hw5⟩ := Finset.mem_filter.1 hw
    have hG := card_five_nonIn_le_one hTT hno hI hwI hw5
    have hsub : (I.filter fun y => D.degIn I y = 5) ⊆
        insert w (D.nbIn I w ∪ (D.nonIn I w).filter fun y => D.degIn I y = 5) := by
      intro x hx
      obtain ⟨hxI, hx5⟩ := Finset.mem_filter.1 hx
      by_cases hxw : x = w
      · exact Finset.mem_insert.2 (Or.inl hxw)
      · by_cases hadj : D.Adj x w
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_nbIn.2 ⟨hxI, hadj⟩))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_filter.2 ⟨mem_nonIn.2 ⟨hxI, hxw, hadj⟩, hx5⟩))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le w
      (D.nbIn I w ∪ (D.nonIn I w).filter fun y => D.degIn I y = 5)
    have h3 := Finset.card_union_le (D.nbIn I w)
      ((D.nonIn I w).filter fun y => D.degIn I y = 5)
    have h4 : (D.nbIn I w).card = 5 := hw5
    omega

/-- In a set `I` of 14 vertices without independent set of 4 vertices, `e(I, I) ≥ 77`: every
vertex has 5 or 6 neighbours in `I`, and at most 7 have 5. -/
theorem between_self_ge_77 (hTT : ¬ D.HasTT) {I : Finset V} (hno : D.NoIndepIn I 4)
    (hI : I.card = 14) : 77 ≤ D.between I I := by
  have h7 := card_five_le_seven hTT hno hI
  have h6 : ∑ y ∈ I, (D.degIn I y + if D.degIn I y = 5 then 1 else 0) = ∑ _y ∈ I, 6 :=
    Finset.sum_congr rfl fun y hy => by
      obtain ⟨a, b, -⟩ := degIn_five_or_six hTT hno hI hy
      split_ifs <;> omega
  rw [Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_const, smul_eq_mul, hI] at h6
  unfold between
  omega

end OGraph

open OGraph

/-! ### `k(4,3) ≤ 15` and `k(5,3) ≤ 23` -/

/-- `k(4,3) ≤ 15`.  In a graph on 15 vertices without transitive triangle and without
independent set of 4 vertices, every vertex would have 3 out-neighbours, 3 in-neighbours and 8
non-neighbours; the 8 non-neighbours of a vertex have 4 neighbours each among themselves, hence
only 16 arcs to the 6 neighbours, while Lemma 2 asks for 20. -/
theorem forces_4_15 : Forces 4 15 := by
  refine forces_of_false fun D hTT hno => ?_
  have hreg : ∀ u : Fin 15, (D.outIn univ u).card = 3 ∧ (D.inIn univ u).card = 3 ∧
      (D.nonIn univ u).card = 8 := by
    intro u
    obtain ⟨h1, h2, h3, h4⟩ := local_bounds hTT hno forces_3_9 (Finset.mem_univ u)
    simp only [Finset.card_univ, Fintype.card_fin] at h4
    omega
  obtain ⟨ho, hi, hI⟩ := hreg 0
  have key := sum_degIn_nonIn_ge hTT hno ho hi
  have hdeg : ∀ y ∈ D.nonIn univ (0 : Fin 15), D.degIn univ y = 6 := by
    intro y _
    obtain ⟨a, b, -⟩ := hreg y
    rw [D.degIn_eq]
    omega
  rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul, hI,
    between_self_eq_32 hTT (hno.nonIn (Finset.mem_univ _)) hI] at key
  omega

/-- `k(5,3) ≤ 23` (Ihringer, Rajendraprasad and Weinert).  In a graph on 23 vertices without
transitive triangle and without independent set of 5 vertices, every vertex would have 4
out-neighbours, 4 in-neighbours and 14 non-neighbours.  By Lemma 2 the 14 non-neighbours `I` of
a vertex receive at least 40 arcs from its 8 neighbours, so `e(I, I) ≤ 14 · 8 - 40 = 72`,
against `e(I, I) ≥ 77`. -/
theorem forces_5_23 : Forces 5 23 := by
  refine forces_of_false fun D hTT hno => ?_
  have hreg : ∀ u : Fin 23, (D.outIn univ u).card = 4 ∧ (D.inIn univ u).card = 4 ∧
      (D.nonIn univ u).card = 14 := by
    intro u
    obtain ⟨h1, h2, h3, h4⟩ := local_bounds hTT hno forces_4_15 (Finset.mem_univ u)
    simp only [Finset.card_univ, Fintype.card_fin] at h4
    omega
  obtain ⟨ho, hi, hI⟩ := hreg 0
  have key := sum_degIn_nonIn_ge hTT hno ho hi
  have hdeg : ∀ y ∈ D.nonIn univ (0 : Fin 23), D.degIn univ y = 8 := by
    intro y _
    obtain ⟨a, b, -⟩ := hreg y
    rw [D.degIn_eq]
    omega
  have h77 := between_self_ge_77 hTT (hno.nonIn (Finset.mem_univ (0 : Fin 23))) hI
  rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul, hI] at key
  omega

/-- `k(6,3) ≤ 33` (Ihringer, Rajendraprasad and Weinert).  In a graph on 33 vertices without
transitive triangle and without independent set of 6 vertices, every vertex would have 5
out-neighbours, 5 in-neighbours and 22 non-neighbours.  Each of the 22 non-neighbours `I` of a
vertex has at least 7 neighbours in `I`, so `e(I, I) ≥ 154`, while Lemma 2 gives
`e(I, I) ≤ 22 · 10 - 68 = 152`. -/
theorem forces_6_33 : Forces 6 33 := by
  refine forces_of_false fun D hTT hno => ?_
  have hreg : ∀ u : Fin 33, (D.outIn univ u).card = 5 ∧ (D.inIn univ u).card = 5 ∧
      (D.nonIn univ u).card = 22 := by
    intro u
    obtain ⟨h1, h2, h3, h4⟩ := local_bounds hTT hno forces_5_23 (Finset.mem_univ u)
    simp only [Finset.card_univ, Fintype.card_fin] at h4
    omega
  obtain ⟨ho, hi, hI⟩ := hreg 0
  have key := sum_degIn_nonIn_ge hTT hno ho hi
  have hdeg : ∀ y ∈ D.nonIn univ (0 : Fin 33), D.degIn univ y = 10 := by
    intro y _
    obtain ⟨a, b, -⟩ := hreg y
    rw [D.degIn_eq]
    omega
  have hnoI : D.NoIndepIn (D.nonIn univ (0 : Fin 33)) 5 := hno.nonIn (Finset.mem_univ _)
  have h7 : (D.nonIn univ (0 : Fin 33)).card • 7 ≤
      D.between (D.nonIn univ 0) (D.nonIn univ 0) :=
    Finset.card_nsmul_le_sum _ _ _ fun y hy => by
      obtain ⟨h1, h2, h3, h4⟩ := local_bounds hTT hnoI forces_4_15 hy
      rw [D.degIn_eq]
      omega
  rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul, hI] at key
  rw [smul_eq_mul, hI] at h7
  omega

end K63
