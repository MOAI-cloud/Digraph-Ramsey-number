/-
The lower bound: the oriented graph on 29 vertices of `lower_bound/witness29.txt` has no
transitive triangle and no independent set of 6 vertices.
-/
import K63.Check

namespace K63

/-- The graph of `lower_bound/witness29.hex`: the `i`-th number is the set of out-neighbours of
the vertex `i`, bit `j` standing for the vertex `j`. -/
def w29 : List ℕ :=
  [0x08102102, 0x10204204, 0x00408409, 0x00810812, 0x01021024, 0x02042048, 0x04084090,
   0x08108120, 0x10210240, 0x00420481, 0x00840902, 0x01081204, 0x02102408, 0x10804810,
   0x01008021, 0x00012042, 0x00024084, 0x02048108, 0x04090210, 0x08120420, 0x10240840,
   0x00481081, 0x02900102, 0x05200204, 0x08402408, 0x04210810, 0x08421020, 0x12840040,
   0x05080081]

/-- No loops and no two opposite arcs (841 pairs). -/
theorem w29_oriented : MaskOriented 29 w29 := by
  unfold MaskOriented
  decide +kernel

/-- No transitive triangle (24,389 triples). -/
theorem w29_noTT : MaskNoTT 29 w29 := by
  unfold MaskNoTT
  decide +kernel

/-- No independent set of 6 vertices. -/
theorem w29_noIndep : maskNoIndep 29 6 w29 = true := by
  decide +kernel

/-- The description of the graph in Section 1 of the README, with indices modulo 29: the arcs
`i → i + 1, i + 8, i + 20, i + 27` with eleven exceptions, the arcs `i → i + 13` for `i ≤ 12` and
`i → i + 15` for `13 ≤ i ≤ 26`, and ten further arcs. -/
def w29Rule (i j : ℕ) : Bool :=
  (decide ((j + 29 - i) % 29 ∈ [1, 8, 20, 27]) &&
      !decide ((i, j) ∈ [(24, 25), (13, 21), (14, 22), (15, 23), (16, 24), (22, 13), (23, 14),
        (24, 15), (14, 12), (25, 23), (26, 24)])) ||
    (decide (i ≤ 12) && decide (j = i + 13)) ||
    (decide (13 ≤ i) && decide (i ≤ 26) && decide (j = (i + 15) % 29)) ||
    decide ((i, j) ∈ [(13, 23), (14, 24), (22, 25), (23, 26), (24, 27), (24, 13), (25, 21),
      (26, 22), (27, 23), (28, 24)])

/-- The bitmasks `w29` describe the graph of Section 1 of the README. -/
theorem w29_rule : ∀ i j : Fin 29, maskArc w29 i j = w29Rule i j := by
  decide +kernel

/-- The oriented graph on 29 vertices of Figure 1. -/
def W29 : OGraph (Fin 29) := ofMasks 29 w29 w29_oriented

/-- `W29` has no transitive triangle and no independent set of 6 vertices. -/
theorem W29_free : W29.Free 6 := ofMasks_free w29_oriented w29_noTT w29_noIndep

/-- Not every oriented graph on 29 vertices contains a transitive triangle or an independent set
of 6 vertices. -/
theorem not_forces_6_29 : ¬ Forces 6 29 := not_forces_of_masks w29_oriented w29_noTT w29_noIndep

/-! ### Further properties of the graph

They are not needed for the lower bound.  They are the remaining statements of Section 1 of the
README about the graph itself, and they evaluate on a concrete graph the quantities that occur
in the hypotheses `Lemma4a` and `Lemma4b`: the degree `deg v`, the set `nonN v` of non-neighbours
and the number `arcsIn` of arcs inside a set. -/

instance : DecidableRel W29.arc :=
  fun u v => inferInstanceAs (Decidable (maskArc w29 u v = true))

instance : DecidableRel W29.Adj :=
  fun u v => inferInstanceAs (Decidable (W29.arc u v ∨ W29.arc v u))

/-- `W29` has 142 arcs. -/
theorem W29_arcsIn : W29.arcsIn Finset.univ = 142 := by
  rw [OGraph.arcsIn_eq_filter]
  decide +kernel

/-- Every vertex of `W29` has 4 or 5 out-neighbours. -/
theorem W29_outN : ∀ v : Fin 29, (W29.outN v).card = 4 ∨ (W29.outN v).card = 5 := by
  simp only [OGraph.outN_eq_filter]
  decide +kernel

/-- Every vertex of `W29` has 4 or 5 in-neighbours. -/
theorem W29_inN : ∀ v : Fin 29, (W29.inN v).card = 4 ∨ (W29.inN v).card = 5 := by
  simp only [OGraph.inN_eq_filter]
  decide +kernel

/-- An independent set of 5 vertices.  With `W29_free`, the independence number of `W29` is
5. -/
theorem W29_indep5 : W29.IsIndep {0, 3, 6, 10, 22} := by
  unfold OGraph.IsIndep
  decide +kernel

/-- For each vertex `v` of `W29`, in the order `0, …, 28`: its degree and the number of arcs
inside its set of non-neighbours.  `lean/check_data.py` computes the same table from
`lower_bound/witness29.txt`. -/
theorem W29_table :
    (List.finRange 29).map (fun v => (W29.deg v, W29.arcsIn (W29.nonN v))) =
      [(10, 57), (10, 59), (10, 58), (10, 57), (10, 57), (10, 57), (10, 59), (10, 58), (10, 56),
       (10, 55), (10, 56), (10, 56), (9, 63), (10, 59), (8, 74), (8, 74), (9, 66), (10, 58),
       (10, 56), (10, 55), (10, 56), (10, 56), (10, 55), (10, 55), (10, 57), (10, 56), (10, 56),
       (10, 55), (10, 55)] := by
  simp only [OGraph.deg, OGraph.arcsIn_eq_filter, OGraph.nonN_eq_filter, OGraph.outN_eq_filter,
    OGraph.inN_eq_filter]
  decide +kernel

end K63
