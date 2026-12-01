/-
Oriented graphs on `Fin n` given by bitmasks, and a procedure that checks that such a graph is
free(`q`).  The procedure is evaluated by the kernel of Lean (`decide +kernel`); this file proves
that if it returns `true`, then the graph is free(`q`).
-/
import K63.Forces

namespace K63

/-! ### Independent sets in a list -/

/-- A search for `k` elements of the list `l`, taken in the order of the list, that are pairwise
non-adjacent with respect to `adj`.  If `noIndep adj k l` returns `true`, there are none
(`noIndep_sound`).

For `k + 1` and a list `l`, each element `v` of `l` is tried as the first element of the set: the
remaining `k` elements are searched among the elements of `l` after `v` not adjacent to `v`. -/
def noIndep {α : Type} (adj : α → α → Bool) : ℕ → List α → Bool
  | 0, _ => false
  | k + 1, l => l.tails.all fun t =>
      match t with
      | [] => true
      | v :: rest => noIndep adj k (rest.filter fun u => !adj v u)

theorem noIndep_cons {α : Type} (adj : α → α → Bool) (k : ℕ) (v : α) (rest : List α) :
    noIndep adj (k + 1) (v :: rest) =
      (noIndep adj k (rest.filter fun u => !adj v u) && noIndep adj (k + 1) rest) := rfl

/-- If `noIndep adj k l` is `true`, no sublist of `l` with `k` elements is pairwise
non-adjacent. -/
theorem noIndep_sound {α : Type} (adj : α → α → Bool) :
    ∀ (k : ℕ) (l : List α), noIndep adj k l = true →
      ∀ m : List α, m.Sublist l → m.length = k → ¬ m.Pairwise fun a b => adj a b = false := by
  intro k
  induction k with
  | zero =>
    intro l h
    simp [noIndep] at h
  | succ k ih =>
    intro l
    induction l with
    | nil =>
      intro _ m hm hlen
      rw [List.sublist_nil.1 hm] at hlen
      simp at hlen
    | cons v rest ihl =>
      intro h m hm hlen hpw
      rw [noIndep_cons, Bool.and_eq_true] at h
      cases hm with
      | cons _ hm' => exact ihl h.2 m hm' hlen hpw
      | cons_cons _ hm' =>
        rename_i m'
        rw [List.pairwise_cons] at hpw
        have hfil : m'.filter (fun u => !adj v u) = m' :=
          List.filter_eq_self.2 fun a ha => by simp [hpw.1 a ha]
        have hsub : m'.Sublist (rest.filter fun u => !adj v u) := by
          rw [← hfil]
          exact hm'.filter _
        exact ih _ h.1 m' hsub (by simpa using hlen) hpw.2

/-- The same for sets of vertices of an oriented graph on `Fin n`: if `adj u v = true` only for
adjacent `u`, `v`, and `noIndep adj k` is `true` on the list of all vertices, then no set of `k`
vertices is independent. -/
theorem not_isIndep_of_noIndep {n : ℕ} (D : OGraph (Fin n)) (adj : Fin n → Fin n → Bool)
    (hadj : ∀ u v, adj u v = true → D.Adj u v) {k : ℕ}
    (h : noIndep adj k (List.finRange n) = true) (S : Finset (Fin n)) (hS : S.card = k) :
    ¬ D.IsIndep S := by
  intro hi
  have hnodup : ((List.finRange n).filter fun x => decide (x ∈ S)).Nodup :=
    (List.nodup_finRange n).filter _
  have hto : ((List.finRange n).filter fun x => decide (x ∈ S)).toFinset = S := by
    ext x
    simp
  have hlen : ((List.finRange n).filter fun x => decide (x ∈ S)).length = k := by
    rw [← List.toFinset_card_of_nodup hnodup, hto, hS]
  refine noIndep_sound adj k _ h _ List.filter_sublist hlen ?_
  refine List.pairwise_of_forall_mem_list fun a ha b hb => ?_
  have haS : a ∈ S := by simpa using (List.mem_filter.1 ha).2
  have hbS : b ∈ S := by simpa using (List.mem_filter.1 hb).2
  cases hab : adj a b with
  | false => rfl
  | true =>
    rcases hadj a b hab with h1 | h1
    · exact absurd h1 (hi a haS b hbS)
    · exact absurd h1 (hi b hbS a haS)

/-! ### Graphs given by bitmasks -/

/-- `maskArc masks u v`: bit `v` of the `u`-th number of the list `masks` is set.  The `u`-th
number is the set of out-neighbours of the vertex `u`, written in binary. -/
def maskArc (masks : List ℕ) (u v : ℕ) : Bool := (masks.getD u 0).testBit v

/-- `masks` describes an oriented graph on the vertices `0, …, n - 1`: no loops and no two
opposite arcs. -/
def MaskOriented (n : ℕ) (masks : List ℕ) : Prop :=
  ∀ u v : Fin n, maskArc masks u v = true → ¬ maskArc masks v u = true

/-- The graph described by `masks` has no transitive triangle. -/
def MaskNoTT (n : ℕ) (masks : List ℕ) : Prop :=
  ∀ s m t : Fin n,
    ¬ (maskArc masks s m = true ∧ maskArc masks m t = true ∧ maskArc masks s t = true)

/-- The answer of `noIndep` for the graph described by `masks`: `true` means that it has no
independent set of `q` vertices. -/
def maskNoIndep (n q : ℕ) (masks : List ℕ) : Bool :=
  noIndep (fun u v : Fin n => maskArc masks u v || maskArc masks v u) q (List.finRange n)

/-- The oriented graph on `Fin n` whose arcs are given by `masks`. -/
def ofMasks (n : ℕ) (masks : List ℕ) (h : MaskOriented n masks) : OGraph (Fin n) where
  arc u v := maskArc masks u v = true
  asymm := h

/-- An oriented graph on `Fin n` whose arcs are those given by `masks` is free(`q`) if the two
checks succeed. -/
theorem free_of_masks {n q : ℕ} {masks : List ℕ} (D : OGraph (Fin n))
    (hD : ∀ u v : Fin n, D.arc u v ↔ maskArc masks u v = true) (h2 : MaskNoTT n masks)
    (h3 : maskNoIndep n q masks = true) : D.Free q := by
  refine ⟨?_, fun S hS => not_isIndep_of_noIndep D _ ?_ h3 S hS⟩
  · rintro ⟨s, m, t, h1, h2', h3'⟩
    exact h2 s m t ⟨(hD s m).1 h1, (hD m t).1 h2', (hD s t).1 h3'⟩
  · intro u v h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact Or.inl ((hD u v).2 h)
    · exact Or.inr ((hD v u).2 h)

theorem ofMasks_free {n q : ℕ} {masks : List ℕ} (h1 : MaskOriented n masks)
    (h2 : MaskNoTT n masks) (h3 : maskNoIndep n q masks = true) : (ofMasks n masks h1).Free q :=
  free_of_masks _ (fun _ _ => Iff.rfl) h2 h3

/-- A free(`q`) graph on `n` vertices shows that `Forces q n` fails. -/
theorem not_forces_of_masks {n q : ℕ} {masks : List ℕ} (h1 : MaskOriented n masks)
    (h2 : MaskNoTT n masks) (h3 : maskNoIndep n q masks = true) : ¬ Forces q n :=
  fun h => (forces_iff_not_free q n).1 h _ (ofMasks_free h1 h2 h3)

end K63
