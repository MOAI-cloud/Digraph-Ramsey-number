/-
Directed graphs.  In Erdős Problem #112 the graphs are directed graphs, in which two vertices may
be joined by arcs in both directions.  This file proves that the number `k(n,3)` is the same for
directed and for oriented graphs.
-/
import K63.Forces

namespace K63

/-- A directed graph on `V`: no loops, but arcs in both directions between two vertices are
allowed. -/
structure DGraph (V : Type*) where
  /-- `arc u v`: there is an arc from `u` to `v`. -/
  arc : V → V → Prop
  /-- No loops. -/
  irrefl : ∀ v, ¬ arc v v

namespace DGraph

variable {V : Type*} (G : DGraph V)

/-- `G` contains a transitive triangle. -/
def HasTT : Prop := ∃ s m t, G.arc s m ∧ G.arc m t ∧ G.arc s t

/-- No arc between two vertices of `S`. -/
def IsIndep (S : Finset V) : Prop := ∀ u ∈ S, ∀ v ∈ S, ¬ G.arc u v

end DGraph

/-- `Forces n k` for directed graphs. -/
def ForcesD (n k : ℕ) : Prop :=
  ∀ G : DGraph (Fin k), G.HasTT ∨ ∃ S : Finset (Fin k), S.card = n ∧ G.IsIndep S

/-- Directed and oriented graphs give the same notion.  An oriented graph is a directed graph;
conversely, deleting one arc from each pair of opposite arcs of a directed graph changes no
independent set and creates no transitive triangle. -/
theorem forcesD_iff (n k : ℕ) : ForcesD n k ↔ Forces n k := by
  constructor
  · intro h D
    exact h ⟨D.arc, fun v hv => D.asymm v v hv hv⟩
  · intro h G
    -- of two opposite arcs keep the one from the smaller to the larger vertex
    let D : OGraph (Fin k) :=
      { arc := fun u v => G.arc u v ∧ (G.arc v u → u < v)
        asymm := fun u v huv hvu => lt_asymm (huv.2 hvu.1) (hvu.2 huv.1) }
    rcases h D with ⟨s, m, t, h1, h2, h3⟩ | ⟨S, hS, hi⟩
    · exact Or.inl ⟨s, m, t, h1.1, h2.1, h3.1⟩
    · refine Or.inr ⟨S, hS, fun u hu v hv huv => ?_⟩
      by_cases hvu : G.arc v u
      · rcases lt_trichotomy u v with hlt | heq | hgt
        · exact hi u hu v hv ⟨huv, fun _ => hlt⟩
        · exact G.irrefl v (heq ▸ huv)
        · exact hi v hv u hu ⟨hvu, fun _ => hgt⟩
      · exact hi u hu v hv ⟨huv, fun h => absurd h hvu⟩

/-- `k(n,3)` is also the least `k` such that every directed graph on `k` vertices contains a
transitive triangle or an independent set of `n` vertices. -/
theorem kn3_eq_directed (n : ℕ) : kn3 n = sInf {k | ForcesD n k} := by
  unfold kn3
  congr 1
  ext k
  exact (forcesD_iff n k).symm

end K63
