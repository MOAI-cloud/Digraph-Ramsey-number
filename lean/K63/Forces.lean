/-
`Forces n k` does not depend on the names of the vertices, it is monotone in `k`, and it
determines `kn3 n`.
-/
import K63.Basic

namespace K63

open Finset
open scoped Classical

namespace OGraph

variable {V : Type*}

/-- The oriented graph on `W` obtained from `D` along a map `f : W → V`: `a → b` when
`f a → f b`. -/
def comap {W : Type*} (f : W → V) (D : OGraph V) : OGraph W where
  arc a b := D.arc (f a) (f b)
  asymm a b := D.asymm (f a) (f b)

end OGraph

variable {V : Type*}

/-- If `Forces n k` holds and `U` is a set of at least `k` vertices of an oriented graph `D`,
then `D` contains a transitive triangle or `U` contains an independent set of `n` vertices. -/
theorem Forces.exists_of_card_le {n k : ℕ} (h : Forces n k) (D : OGraph V) {U : Finset V}
    (hU : k ≤ U.card) : D.HasTT ∨ ∃ T ⊆ U, T.card = n ∧ D.IsIndep T := by
  obtain ⟨U', hU'U, hU'⟩ := Finset.exists_subset_card_eq hU
  let e : Fin k ≃ U' := (Finset.equivFinOfCardEq hU').symm
  let f : Fin k → V := fun i => (e i : V)
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  rcases h (D.comap f) with ⟨s, m, t, h1, h2, h3⟩ | ⟨S, hS, hi⟩
  · exact Or.inl ⟨f s, f m, f t, h1, h2, h3⟩
  · refine Or.inr ⟨S.image f, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hU'U (e i).2
    · rw [Finset.card_image_of_injective _ hf, hS]
    · intro a ha b hb hab
      obtain ⟨i, hi', rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨j, hj', rfl⟩ := Finset.mem_image.1 hb
      exact hi i hi' j hj' hab

/-- `Forces n k` for an arbitrary finite vertex type with at least `k` elements. -/
theorem Forces.of_card_le {n k : ℕ} (h : Forces n k) [Fintype V] (hV : k ≤ Fintype.card V)
    (D : OGraph V) : D.HasTT ∨ ∃ S : Finset V, S.card = n ∧ D.IsIndep S := by
  rcases h.exists_of_card_le D (U := Finset.univ) (by simpa using hV) with h | ⟨T, -, hT, hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨T, hT, hi⟩

/-- `Forces n k` says the same for every vertex type with exactly `k` elements, not only for
`Fin k`. -/
theorem forces_iff (n k : ℕ) :
    Forces n k ↔ ∀ (V : Type) [Fintype V], Fintype.card V = k →
      ∀ D : OGraph V, D.HasTT ∨ ∃ S : Finset V, S.card = n ∧ D.IsIndep S :=
  ⟨fun h _ _ hV D => h.of_card_le hV.ge D, fun h => h (Fin k) (Fintype.card_fin k)⟩

theorem Forces.mono {n k k' : ℕ} (h : Forces n k) (hk : k ≤ k') : Forces n k' :=
  fun D => h.of_card_le (by simpa using hk) D

/-- In terms of free graphs: `Forces n k` holds exactly when no oriented graph on `k` vertices
is free(`n`). -/
theorem forces_iff_not_free (n k : ℕ) : Forces n k ↔ ∀ D : OGraph (Fin k), ¬ D.Free n := by
  constructor
  · rintro h D ⟨hTT, hno⟩
    rcases h D with h | ⟨S, hS, hi⟩
    · exact hTT h
    · exact hno S hS hi
  · intro h D
    by_contra hcon
    exact h D ⟨fun hTT => hcon (Or.inl hTT), fun S hS hi => hcon (Or.inr ⟨S, hS, hi⟩)⟩

namespace OGraph

variable {D : OGraph V}

/-- In a graph without transitive triangle, a set of vertices without independent `n`-set has
fewer than `k` vertices, when `Forces n k` holds. -/
theorem NoIndepIn.card_lt_of_forces {U : Finset V} {n k : ℕ} (h : D.NoIndepIn U n)
    (hTT : ¬ D.HasTT) (hF : Forces n k) : U.card < k := by
  by_contra hlt
  rcases hF.exists_of_card_le D (not_lt.1 hlt) with h' | ⟨T, hT, hcard, hi⟩
  · exact hTT h'
  · exact h T hT hcard hi

end OGraph

end K63
