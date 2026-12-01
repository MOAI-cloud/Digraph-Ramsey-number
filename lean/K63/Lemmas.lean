/-
Lemma 1 and Lemma 2 of the README, for neighbourhoods taken inside a set `U` of vertices.
-/
import K63.Forces

namespace K63
namespace OGraph

open Finset
open scoped Classical

variable {V : Type*} {D : OGraph V}

/-! ### Lemma 1 -/

/-- **Lemma 1.**  In an oriented graph without transitive triangle the out-neighbours of a vertex
form an independent set. -/
theorem isIndep_outIn (hTT : ¬ D.HasTT) (U : Finset V) (v : V) : D.IsIndep (D.outIn U v) :=
  fun a ha b hb hab => hTT ⟨v, a, b, (mem_outIn.1 ha).2, hab, (mem_outIn.1 hb).2⟩

/-- **Lemma 1.**  In an oriented graph without transitive triangle the in-neighbours of a vertex
form an independent set. -/
theorem isIndep_inIn (hTT : ¬ D.HasTT) (U : Finset V) (v : V) : D.IsIndep (D.inIn U v) :=
  fun a ha b hb hab => hTT ⟨a, b, v, hab, (mem_inIn.1 hb).2, (mem_inIn.1 ha).2⟩

/-- **Lemma 1.**  In an oriented graph without transitive triangle every arc between an
out-neighbour `a` and an in-neighbour `b` of a vertex `v` goes from `a` to `b`. -/
theorem not_arc_of_in_of_out (hTT : ¬ D.HasTT) {v a b : V} (ha : D.arc v a) (hb : D.arc b v) :
    ¬ D.arc b a :=
  fun hba => hTT ⟨b, v, a, hb, ha, hba⟩

/-- The bounds on the neighbourhoods of a vertex `v` of `U`, when `U` contains no independent set
of `n + 1` vertices and `Forces n k` holds: at most `n` out-neighbours, at most `n` in-neighbours
and fewer than `k` non-neighbours. -/
theorem local_bounds (hTT : ¬ D.HasTT) {U : Finset V} {n k : ℕ} (hno : D.NoIndepIn U (n + 1))
    (hF : Forces n k) {v : V} (hv : v ∈ U) :
    (D.outIn U v).card ≤ n ∧ (D.inIn U v).card ≤ n ∧ (D.nonIn U v).card < k ∧
      U.card = 1 + (D.outIn U v).card + (D.inIn U v).card + (D.nonIn U v).card :=
  ⟨Nat.lt_succ_iff.1 (hno.card_lt (D.outIn_subset U v) (isIndep_outIn hTT U v)),
    Nat.lt_succ_iff.1 (hno.card_lt (D.inIn_subset U v) (isIndep_inIn hTT U v)),
    (hno.nonIn hv).card_lt_of_forces hTT hF, D.card_eq_of_mem hv⟩

/-! ### Lemma 2 -/

/-- **Lemma 2** (Ihringer, Rajendraprasad and Weinert).  Let `S` be an independent set and `I` a
set disjoint from `S` such that `S ∪ I` contains no independent set of `|S| + 1` vertices.  In an
oriented graph without transitive triangle, `e(S, I) ≥ 2|I| - 2|S|`.

Every vertex of `I` has a neighbour in `S`.  The vertices of `I` whose only neighbour in `S` is a
given `s` are pairwise adjacent and all adjacent to `s`, so there are at most two of them; hence
at most `2|S|` vertices of `I` have exactly one neighbour in `S`. -/
theorem lemma2 (hTT : ¬ D.HasTT) {S I : Finset V} (hS : D.IsIndep S) (hdisj : Disjoint S I)
    (hno : D.NoIndepIn (S ∪ I) (S.card + 1)) :
    2 * I.card ≤ D.between S I + 2 * S.card := by
  have hnotS : ∀ y ∈ I, y ∉ S := fun y hy h => (Finset.disjoint_left.1 hdisj h) hy
  -- every vertex of `I` has a neighbour in `S`
  have hpos : ∀ y ∈ I, 1 ≤ D.degIn S y := by
    intro y hy
    by_contra h0
    have h0' : D.nbIn S y = ∅ := Finset.card_eq_zero.1 (by unfold degIn at h0; omega)
    have hn : ∀ s ∈ S, ¬ D.Adj s y := by
      intro s hs hadj
      have hmem : s ∈ D.nbIn S y := mem_nbIn.2 ⟨hs, hadj⟩
      rw [h0'] at hmem
      exact Finset.notMem_empty _ hmem
    refine hno (insert y S) ?_ ?_ ?_
    · exact Finset.insert_subset (Finset.mem_union_right _ hy) Finset.subset_union_left
    · rw [Finset.card_insert_of_notMem (hnotS y hy)]
    · exact isIndep_insert hS hn
  -- `P s`: the vertices of `I` whose only neighbour in `S` is `s`
  let P : V → Finset V := fun s => I.filter fun y => D.degIn S y = 1 ∧ D.Adj s y
  have hP : ∀ s ∈ S, (P s).card ≤ 2 := by
    intro s hs
    by_contra hlt
    obtain ⟨y₁, y₂, y₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ :=
      Finset.two_lt_card_iff.1 (not_le.1 hlt)
    -- the only neighbour in `S` of a vertex of `P s` is `s`
    have honly : ∀ y ∈ P s, ∀ t ∈ S, D.Adj t y → t = s := by
      intro y hy t ht hty
      obtain ⟨-, hy1, hys⟩ := Finset.mem_filter.1 hy
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hy1
      have e1 : s ∈ D.nbIn S y := mem_nbIn.2 ⟨hs, hys⟩
      have e2 : t ∈ D.nbIn S y := mem_nbIn.2 ⟨ht, hty⟩
      rw [ha] at e1 e2
      rw [Finset.mem_singleton.1 e1, Finset.mem_singleton.1 e2]
    -- two distinct vertices of `P s` are adjacent
    have hadj : ∀ y ∈ P s, ∀ y' ∈ P s, y ≠ y' → D.Adj y y' := by
      intro y hy y' hy' hne
      by_contra hna
      have hyI : y ∈ I := (Finset.mem_filter.1 hy).1
      have hy'I : y' ∈ I := (Finset.mem_filter.1 hy').1
      have hyS : y ∉ S := hnotS y hyI
      have hy'S : y' ∉ S := hnotS y' hy'I
      refine hno (insert y (insert y' (S.erase s))) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact Finset.mem_union_right _ hyI
        · rcases Finset.mem_insert.1 hx with rfl | hx
          · exact Finset.mem_union_right _ hy'I
          · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase hx)
      · have h1 : y' ∉ S.erase s := fun h => hy'S (Finset.mem_of_mem_erase h)
        have h2 : y ∉ insert y' (S.erase s) := by
          intro h
          rcases Finset.mem_insert.1 h with h | h
          · exact hne h
          · exact hyS (Finset.mem_of_mem_erase h)
        have h3 : 0 < S.card := Finset.card_pos.2 ⟨s, hs⟩
        rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1,
          Finset.card_erase_of_mem hs]
        omega
      · -- no vertex of `S` other than `s` is adjacent to `y` or to `y'`
        have hns : ∀ z ∈ P s, ∀ t ∈ S.erase s, ¬ D.Adj t z := fun z hz t ht htz =>
          (Finset.mem_erase.1 ht).1 (honly z hz t (Finset.mem_of_mem_erase ht) htz)
        refine isIndep_insert (isIndep_insert (hS.mono (Finset.erase_subset s S)) (hns y' hy'))
          fun t ht => ?_
        rcases Finset.mem_insert.1 ht with ht1 | ht1
        · subst ht1
          exact fun h => hna ((D.adj_comm _ _).1 h)
        · exact hns y hy t ht1
    -- `s`, `y₁`, `y₂`, `y₃` are pairwise adjacent
    exact hTT (D.hasTT_of_four (Finset.mem_filter.1 h₁).2.2 (Finset.mem_filter.1 h₂).2.2
      (Finset.mem_filter.1 h₃).2.2 (hadj y₁ h₁ y₂ h₂ h₁₂) (hadj y₁ h₁ y₃ h₃ h₁₃)
      (hadj y₂ h₂ y₃ h₃ h₂₃))
  -- at most `2|S|` vertices of `I` have exactly one neighbour in `S`
  have hone : (I.filter fun y => D.degIn S y = 1).card ≤ 2 * S.card := by
    have hsub : (I.filter fun y => D.degIn S y = 1) ⊆ S.biUnion P := by
      intro y hy
      obtain ⟨hyI, hy1⟩ := Finset.mem_filter.1 hy
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hy1
      have ha' : a ∈ D.nbIn S y := by rw [ha]; exact Finset.mem_singleton_self a
      exact Finset.mem_biUnion.2
        ⟨a, (mem_nbIn.1 ha').1, Finset.mem_filter.2 ⟨hyI, hy1, (mem_nbIn.1 ha').2⟩⟩
    calc (I.filter fun y => D.degIn S y = 1).card
        ≤ (S.biUnion P).card := Finset.card_le_card hsub
      _ ≤ ∑ s ∈ S, (P s).card := Finset.card_biUnion_le
      _ ≤ S.card • 2 := Finset.sum_le_card_nsmul _ _ _ hP
      _ = 2 * S.card := by rw [smul_eq_mul, mul_comm]
  -- count: a vertex of `I` with not exactly one neighbour in `S` has at least two
  have hsum : I.card • 2 ≤ ∑ y ∈ I, (D.degIn S y + if D.degIn S y = 1 then 1 else 0) :=
    Finset.card_nsmul_le_sum _ _ _ fun y hy => by
      have := hpos y hy
      split_ifs <;> omega
  rw [Finset.sum_add_distrib, ← Finset.card_filter, smul_eq_mul] at hsum
  unfold between
  omega

/-- A variant of Lemma 2 for an independent set `S` one vertex smaller: if `S ∪ I` contains no
independent set of `|S| + 2` vertices, then `e(S, I) ≥ |I| - 3`.

Four vertices of `I` without neighbour in `S` would contain two non-adjacent ones, because
`Forces 2 4` holds; these two could be added to `S`. -/
theorem lemma2' (hTT : ¬ D.HasTT) (h24 : Forces 2 4) {S I : Finset V} (hS : D.IsIndep S)
    (hdisj : Disjoint S I) (hno : D.NoIndepIn (S ∪ I) (S.card + 2)) :
    I.card ≤ D.between S I + 3 := by
  -- at most three vertices of `I` have no neighbour in `S`
  have hzero : (I.filter fun y => D.degIn S y = 0).card ≤ 3 := by
    by_contra hlt
    rcases h24.exists_of_card_le D (Nat.lt_of_not_le hlt) with h | ⟨T, hT, hcard, hi⟩
    · exact hTT h
    · have hTI : T ⊆ I := hT.trans (Finset.filter_subset _ _)
      have hn : ∀ y ∈ T, ∀ s ∈ S, ¬ D.Adj s y := by
        intro y hy s hs hadj
        have h0 : D.nbIn S y = ∅ := Finset.card_eq_zero.1 (Finset.mem_filter.1 (hT hy)).2
        have hmem : s ∈ D.nbIn S y := mem_nbIn.2 ⟨hs, hadj⟩
        rw [h0] at hmem
        exact Finset.notMem_empty _ hmem
      have hdisj' : Disjoint S T := Finset.disjoint_of_subset_right hTI hdisj
      refine hno (S ∪ T) (Finset.union_subset_union_right hTI) ?_ ?_
      · rw [Finset.card_union_of_disjoint hdisj', hcard]
      · intro a ha b hb hab
        rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb
        · exact hS a ha b hb hab
        · exact hn b hb a ha (Or.inl hab)
        · exact hn a ha b hb (Or.inr hab)
        · exact hi a ha b hb hab
  have hsum : I.card • 1 ≤ ∑ y ∈ I, (D.degIn S y + if D.degIn S y = 0 then 1 else 0) :=
    Finset.card_nsmul_le_sum _ _ _ fun y _ => by split_ifs <;> omega
  rw [Finset.sum_add_distrib, ← Finset.card_filter, smul_eq_mul] at hsum
  unfold between
  omega

/-! ### Lemma 2 at a vertex -/

/-- Lemma 2 for the out-neighbourhood of a vertex `v` of `U` with exactly `n` out-neighbours in
`U`, when `U` contains no independent set of `n + 1` vertices. -/
theorem lemma2_out (hTT : ¬ D.HasTT) {U : Finset V} {n : ℕ} (hno : D.NoIndepIn U (n + 1))
    {v : V} (hcard : (D.outIn U v).card = n) :
    2 * (D.nonIn U v).card ≤ D.between (D.outIn U v) (D.nonIn U v) + 2 * n := by
  have h := lemma2 hTT (isIndep_outIn hTT U v) (D.disjoint_outIn_nonIn U v)
    (by rw [hcard]; exact hno.mono (Finset.union_subset (D.outIn_subset U v) (D.nonIn_subset U v)))
  rwa [hcard] at h

/-- Lemma 2 for the in-neighbourhood of a vertex `v` of `U` with exactly `n` in-neighbours in
`U`, when `U` contains no independent set of `n + 1` vertices. -/
theorem lemma2_in (hTT : ¬ D.HasTT) {U : Finset V} {n : ℕ} (hno : D.NoIndepIn U (n + 1))
    {v : V} (hcard : (D.inIn U v).card = n) :
    2 * (D.nonIn U v).card ≤ D.between (D.inIn U v) (D.nonIn U v) + 2 * n := by
  have h := lemma2 hTT (isIndep_inIn hTT U v) (D.disjoint_inIn_nonIn U v)
    (by rw [hcard]; exact hno.mono (Finset.union_subset (D.inIn_subset U v) (D.nonIn_subset U v)))
  rwa [hcard] at h

end OGraph
end K63
