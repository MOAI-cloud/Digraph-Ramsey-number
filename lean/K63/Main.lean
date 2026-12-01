/-
The main statements.

  * `K63.lower_bound : 30 ≤ kn3 6`, without hypothesis.
  * `K63.upper_bound : Lemma4a → Lemma4b → kn3 6 ≤ 31`.
  * `K63.upper_bound' : Lemma3b → StageA → Lemma4b → kn3 6 ≤ 31`.

`Lemma4a` and `Lemma4b` (defined in `K63/Defs.lean`) are Lemma 4 (a) and (b) of the README, the
outcome of the computation of its Section 3: the catalogues of Lemma 3 (b), (c) and the searches
of Stage A and Stage B.  Lean does not repeat this computation.  `Lemma4a` is proved from
`Lemma3b` and `StageA`, the results of Steps 2 and 3; the derivation of `Lemma4b` from the
catalogue of Lemma 3 (c) and the search of Stage B is not formalized.  The lower bound, Lemmas 1
and 2, Lemma 3 (a) and the proof of the upper bound from Lemma 4 are checked.
-/
import K63.Witness
import K63.Known
import K63.Upper

namespace K63

/-- The set defining `kn3 n` is not empty, so `kn3 n` belongs to it. -/
theorem forces_kn3 (n : ℕ) : Forces n (kn3 n) :=
  Nat.sInf_mem (s := {k | Forces n k}) ⟨n ^ 2, forces_sq n⟩

/-- `k(n,3) ≤ k` if and only if every oriented graph on `k` vertices contains a transitive
triangle or an independent set of `n` vertices. -/
theorem kn3_le_iff (n k : ℕ) : kn3 n ≤ k ↔ Forces n k :=
  ⟨fun h => (forces_kn3 n).mono h, fun h => Nat.sInf_le h⟩

/-- `k(n,3) > k` if and only if some oriented graph on `k` vertices is free(`n`). -/
theorem lt_kn3_iff (n k : ℕ) : k < kn3 n ↔ ∃ D : OGraph (Fin k), D.Free n := by
  rw [← not_le, kn3_le_iff, forces_iff_not_free, not_forall_not]

/-- `k(n,3) ≤ n²`. -/
theorem kn3_le_sq (n : ℕ) : kn3 n ≤ n ^ 2 := (kn3_le_iff n _).2 (forces_sq n)

/-- `k(n,3) = k + 1` when every oriented graph on `k + 1` vertices contains a transitive triangle
or an independent set of `n` vertices, and some graph on `k` vertices contains neither. -/
theorem kn3_eq {n k : ℕ} (h1 : Forces n (k + 1)) (h2 : ¬ Forces n k) : kn3 n = k + 1 :=
  le_antisymm ((kn3_le_iff n (k + 1)).2 h1) (not_le.1 fun h => h2 ((kn3_le_iff n k).1 h))

/-! ### Known values -/

theorem kn3_one : kn3 1 = 1 := kn3_eq (forces_sq 1) not_forces_1_0

theorem kn3_two : kn3 2 = 4 := kn3_eq forces_2_4 not_forces_2_3

/-- `k(3,3) = 9` (Bermond). -/
theorem kn3_three : kn3 3 = 9 := kn3_eq forces_3_9 not_forces_3_8

/-- `k(4,3) = 15` (Ihringer, Rajendraprasad and Weinert). -/
theorem kn3_four : kn3 4 = 15 := kn3_eq forces_4_15 not_forces_4_14

/-- `k(5,3) = 23` (Ihringer, Rajendraprasad and Weinert). -/
theorem kn3_five : kn3 5 = 23 := kn3_eq forces_5_23 not_forces_5_22

/-! ### `k(6,3)` -/

/-- **The lower bound.**  `k(6,3) ≥ 30`: the graph `W29` on 29 vertices is free(6). -/
theorem lower_bound : 30 ≤ kn3 6 :=
  (lt_kn3_iff 6 29).2 ⟨W29, W29_free⟩

/-- **The upper bound**, from Lemma 4.  `k(6,3) ≤ 31`. -/
theorem upper_bound (h4a : Lemma4a) (h4b : Lemma4b) : kn3 6 ≤ 31 :=
  (kn3_le_iff 6 31).2 (forces_6_31 h4a h4b)

/-- `Lemma4a ∧ Lemma4b` is equivalent to `k(6,3) ≤ 31`: the two hypotheses assert nothing beyond
the conclusion. -/
theorem upper_bound_iff : kn3 6 ≤ 31 ↔ Lemma4a ∧ Lemma4b :=
  ⟨fun h => lemma4_of_forces_6_31 ((kn3_le_iff 6 31).1 h), fun h => upper_bound h.1 h.2⟩

/-- The upper bound from Lemma 3 (b), the search of Stage A and Lemma 4 (b). -/
theorem upper_bound' (h3b : Lemma3b) (hA : StageA) (h4b : Lemma4b) : kn3 6 ≤ 31 :=
  upper_bound (lemma4a_of_stageA h3b hA) h4b

/-- **Theorem.**  `30 ≤ k(6,3) ≤ 31`, the upper bound from Lemma 4. -/
theorem main (h4a : Lemma4a) (h4b : Lemma4b) : 30 ≤ kn3 6 ∧ kn3 6 ≤ 31 :=
  ⟨lower_bound, upper_bound h4a h4b⟩

/-- Without any hypothesis: `k(6,3) ≤ 33` (Ihringer, Rajendraprasad and Weinert). -/
theorem kn3_six_le_33 : kn3 6 ≤ 33 := (kn3_le_iff 6 33).2 forces_6_33

end K63
