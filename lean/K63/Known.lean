/-
The values `k(1,3) = 1`, `k(2,3) = 4`, `k(3,3) = 9`, `k(4,3) = 15` and `k(5,3) = 23`.

They are not needed for the bounds on `k(6,3)`, except for `k(5,3) ≤ 23`.  They show that the
definitions of this development give the known values; `k(4,3) = 15` and `k(5,3) = 23` are
Lemma 3 (a) of the README.  The graph `Z22` of Lemma 3 (b) is shown to be free(5).
-/
import K63.Check
import K63.Small

namespace K63

/-! ### Extremal graphs -/

/-- The directed triangle `i → i + 1` on `ℤ/3`. -/
def c3 : List ℕ := [0x2, 0x4, 0x1]

/-- The circulant `i → i + 1, i + 6` on `ℤ/8`. -/
def z8 : List ℕ := [0x42, 0x84, 0x09, 0x12, 0x24, 0x48, 0x90, 0x21]

/-- The graph of `upper_bound/data/free4/c_4_14.txt`. -/
def g14 : List ℕ :=
  [0x0700, 0x2480, 0x0608, 0x0160, 0x0122, 0x2084, 0x1006, 0x0250, 0x3800, 0x1820, 0x0850,
   0x0007, 0x0089, 0x0019]

/-- The bitmasks of the circulant `Z22` of `K63/Defs.lean`. -/
def z22 : List ℕ :=
  [0x020412, 0x040824, 0x081048, 0x102090, 0x204120, 0x008241, 0x010482, 0x020904, 0x041208,
   0x082410, 0x104820, 0x209040, 0x012081, 0x024102, 0x048204, 0x090408, 0x120810, 0x241020,
   0x082041, 0x104082, 0x208104, 0x010209]

theorem z8_arc : ∀ i j : Fin 8,
    maskArc z8 i j = decide ((j.val + 8 - i.val) % 8 ∈ [1, 6]) := by
  decide +kernel

instance : DecidableRel Z22.arc :=
  fun i j => inferInstanceAs (Decidable (j = i + 1 ∨ j = i + 4 ∨ j = i + 10 ∨ j = i + 17))

/-- The bitmasks `z22` describe `Z22`. -/
theorem z22_arc : ∀ i j : Fin 22, Z22.arc i j ↔ maskArc z22 i j = true := by
  decide +kernel

theorem z22_noTT : MaskNoTT 22 z22 := by
  unfold MaskNoTT
  decide +kernel

theorem z22_noIndep : maskNoIndep 22 5 z22 = true := by
  decide +kernel

/-- `Z₂₂` is a free(5) graph on 22 vertices. -/
theorem Z22_free : Z22.Free 5 := free_of_masks Z22 z22_arc z22_noTT z22_noIndep

theorem not_forces_1_0 : ¬ Forces 1 0 :=
  not_forces_of_masks (masks := []) (by unfold MaskOriented; decide +kernel)
    (by unfold MaskNoTT; decide +kernel) (by decide +kernel)

theorem not_forces_2_3 : ¬ Forces 2 3 :=
  not_forces_of_masks (masks := c3) (by unfold MaskOriented; decide +kernel)
    (by unfold MaskNoTT; decide +kernel) (by decide +kernel)

theorem not_forces_3_8 : ¬ Forces 3 8 :=
  not_forces_of_masks (masks := z8) (by unfold MaskOriented; decide +kernel)
    (by unfold MaskNoTT; decide +kernel) (by decide +kernel)

theorem not_forces_4_14 : ¬ Forces 4 14 :=
  not_forces_of_masks (masks := g14) (by unfold MaskOriented; decide +kernel)
    (by unfold MaskNoTT; decide +kernel) (by decide +kernel)

theorem not_forces_5_22 : ¬ Forces 5 22 :=
  fun h => (forces_iff_not_free 5 22).1 h Z22 Z22_free

end K63
