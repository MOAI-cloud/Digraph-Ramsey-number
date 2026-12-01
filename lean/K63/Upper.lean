/-
The upper bound `k(6,3) ≤ 31` from Lemma 4 (`Lemma4a`, `Lemma4b`), and Lemma 4 (a) from
Lemma 3 (b) and the search of Stage A (`Lemma3b`, `StageA`).
-/
import K63.Small

namespace K63

open Finset
open scoped Classical
open OGraph

namespace OGraph

variable {V : Type*} [Fintype V] (D : OGraph V)

theorem deg_eq_degIn (v : V) : D.deg v = D.degIn Finset.univ v :=
  (D.degIn_eq Finset.univ v).symm

/-- The sum of the degrees is twice the number of arcs. -/
theorem sum_deg : ∑ v, D.deg v = 2 * D.arcsIn Finset.univ := by
  rw [← D.between_self]
  exact Finset.sum_congr rfl fun v _ => D.deg_eq_degIn v

end OGraph

/-- Every oriented graph on 31 vertices contains a transitive triangle or an independent set of
6 vertices, if `Lemma4a` and `Lemma4b` hold.  This is the proof of the upper bound in Section 2
of the README.

Let `D` be a free(6) graph on 31 vertices.  A vertex has at most 5 out-neighbours and at most 5
in-neighbours (Lemma 1) and at most 22 non-neighbours (`k(5,3) ≤ 23`), so its degree is 8, 9 or
10.  Degree 8 is excluded by `Lemma4a`.  The degrees are not all 9, because their sum is even and
`31 · 9` is odd.  Let `v` have degree 10 and let `I` be its set of 20 non-neighbours.  By Lemma 2
at least 60 arcs join `I` to the neighbours of `v`; the vertices of `I` have degree at most 10,
so `2e(I) + 60 ≤ 200` and `e(I) ≤ 70`, against `Lemma4b`. -/
theorem forces_6_31 (hA : Lemma4a) (hB : Lemma4b) : Forces 6 31 := by
  refine forces_of_false fun D hTT hno => ?_
  have hfree : D.Free 6 := ⟨hTT, fun S hS hi => hno S (Finset.subset_univ S) hS hi⟩
  -- the degrees are 8, 9 or 10
  have hloc : ∀ u : Fin 31, (D.outIn univ u).card ≤ 5 ∧ (D.inIn univ u).card ≤ 5 ∧
      D.deg u = (D.outIn univ u).card + (D.inIn univ u).card ∧
      D.deg u + (D.nonIn univ u).card = 30 ∧ 8 ≤ D.deg u ∧ D.deg u ≤ 10 := by
    intro u
    obtain ⟨h1, h2, h3, h4⟩ := local_bounds hTT hno forces_5_23 (Finset.mem_univ u)
    simp only [Finset.card_univ, Fintype.card_fin] at h4
    have h5 : D.deg u = (D.outIn univ u).card + (D.inIn univ u).card := rfl
    omega
  -- no vertex of degree 8
  have h9 : ∀ u : Fin 31, 9 ≤ D.deg u := by
    intro u
    obtain ⟨-, -, -, -, h8, -⟩ := hloc u
    have h := hA D hfree (fun w => (hloc w).2.2.2.2.1) u
    omega
  -- some vertex has degree 10
  have hex : ∃ v : Fin 31, D.deg v = 10 := by
    by_contra hne
    have hall : ∀ u : Fin 31, D.deg u = 9 := by
      intro u
      obtain ⟨-, -, -, -, -, h10⟩ := hloc u
      have h := h9 u
      have h' : D.deg u ≠ 10 := fun h => hne ⟨u, h⟩
      omega
    have hsum := D.sum_deg
    rw [Finset.sum_congr rfl fun u _ => hall u, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at hsum
    omega
  obtain ⟨v, hv⟩ := hex
  obtain ⟨ho, hi, hd, hI, -, -⟩ := hloc v
  have ho5 : (D.outIn univ v).card = 5 := by omega
  have hi5 : (D.inIn univ v).card = 5 := by omega
  have hI20 : (D.nonIn univ v).card = 20 := by omega
  -- Lemma 2 and the degrees of the non-neighbours of `v`
  have key := sum_degIn_nonIn_ge hTT hno ho5 hi5
  have hle : ∑ y ∈ D.nonIn univ v, D.degIn univ y ≤ (D.nonIn univ v).card • 10 :=
    Finset.sum_le_card_nsmul _ _ _ fun y _ => by
      rw [← D.deg_eq_degIn]
      exact (hloc y).2.2.2.2.2
  rw [smul_eq_mul, hI20] at hle
  rw [D.between_self, hI20] at key
  -- Lemma 4 (b)
  have hB' : 70 < D.arcsIn (D.nonIn univ v) := hB D hfree h9 v hv
  omega

/-- Conversely, `Lemma4a` and `Lemma4b` hold if there is no free(6) graph on 31 vertices: both
are statements about such graphs.  So the two hypotheses assert nothing beyond `k(6,3) ≤ 31`. -/
theorem lemma4_of_forces_6_31 (h : Forces 6 31) : Lemma4a ∧ Lemma4b :=
  ⟨fun D hfree => absurd hfree ((forces_iff_not_free 6 31).1 h D),
    fun D hfree => absurd hfree ((forces_iff_not_free 6 31).1 h D)⟩

/-- **Lemma 4 (a)** from Lemma 3 (b) and the search of Stage A (Step 3 of the README).

Let `D` be a free(6) graph on 31 vertices and `v` a vertex of degree 8.  Then `v` has 22
non-neighbours, which induce a free(5) graph (Lemma 1).  By `Lemma3b` this graph is isomorphic
to `Z₂₂`, which `StageA` excludes. -/
theorem lemma4a_of_stageA (h3 : Lemma3b) (hA : StageA) : Lemma4a := by
  intro D hfree hmin v hv
  have hTT : ¬ D.HasTT := hfree.1
  have hno : D.NoIndepIn Finset.univ 6 := fun T _ hT hi => hfree.2 T hT hi
  -- `v` has 22 non-neighbours
  have hcard : (D.nonN v).card = 22 := by
    have h := D.card_eq_of_mem (Finset.mem_univ v)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    have hd : D.deg v = (D.outIn univ v).card + (D.inIn univ v).card := rfl
    have hn : D.nonN v = D.nonIn univ v := rfl
    rw [hn]
    omega
  -- they induce a free(5) graph on 22 vertices
  let e : Fin 22 ≃ D.nonN v := (Finset.equivFinOfCardEq hcard).symm
  let f : Fin 22 → Fin 31 := fun i => (e i : Fin 31)
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hJ : (D.comap f).Free 5 := by
    refine ⟨?_, ?_⟩
    · rintro ⟨s, m, t, h1, h2, h3⟩
      exact hTT ⟨f s, f m, f t, h1, h2, h3⟩
    · intro S hS hi
      refine (hno.nonIn (Finset.mem_univ v)) (S.image f) ?_ ?_ ?_
      · intro x hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        exact (e i).2
      · rw [Finset.card_image_of_injective _ hf, hS]
      · intro a ha b hb hab
        obtain ⟨i, hi', rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨j, hj', rfl⟩ := Finset.mem_image.1 hb
        exact hi i hi' j hj' hab
  -- which is isomorphic to `Z₂₂`
  obtain ⟨σ, hσ⟩ := h3 (D.comap f) hJ
  refine hA D hfree hmin v hv ⟨fun x => f (σ.symm x), hf.comp σ.symm.injective, ?_, ?_⟩
  · intro y
    constructor
    · intro hy
      exact ⟨σ (e.symm ⟨y, hy⟩), by simp [f]⟩
    · rintro ⟨x, rfl⟩
      exact (e (σ.symm x)).2
  · intro a b
    have h := hσ (σ.symm a) (σ.symm b)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm

/-- Conversely, `StageA` follows from `Lemma4a`, so it asserts nothing beyond Lemma 4 (a). -/
theorem stageA_of_lemma4a (h : Lemma4a) : StageA :=
  fun D hfree hmin v hv _ => h D hfree hmin v hv

end K63
