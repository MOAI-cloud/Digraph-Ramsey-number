/-
The axioms used.

`#print axioms` lists the axioms on which a theorem depends.  Each command below is compared with
the expected answer when this file is compiled, so the development does not build unless every
theorem listed here depends on nothing but `propext`, `Classical.choice` and `Quot.sound`, the
three axioms of Lean's classical logic, or on some of them only.  In particular no proof is left
unfinished and none relies on compiled code: the computations in `K63/Witness.lean` and
`K63/Known.lean` are carried out by the kernel.
-/
import K63.Main
import K63.Directed

/-- info: 'K63.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K63.lower_bound

/-- info: 'K63.upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K63.upper_bound

/-- info: 'K63.upper_bound_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K63.upper_bound_iff

/-- info: 'K63.upper_bound'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K63.upper_bound'

/-- info: 'K63.lemma4a_of_stageA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K63.lemma4a_of_stageA

/-- info: 'K63.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K63.main

/-- info: 'K63.kn3_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K63.kn3_le_iff

/-- info: 'K63.lt_kn3_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K63.lt_kn3_iff

/-- info: 'K63.forces_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K63.forces_iff

/-- info: 'K63.kn3_eq_directed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K63.kn3_eq_directed

/-- info: 'K63.kn3_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K63.kn3_one

/-- info: 'K63.kn3_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K63.kn3_two

/-- info: 'K63.kn3_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K63.kn3_three

/-- info: 'K63.kn3_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K63.kn3_four

/-- info: 'K63.kn3_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K63.kn3_five

/-- info: 'K63.kn3_six_le_33' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K63.kn3_six_le_33

/-- info: 'K63.Z22_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K63.Z22_free

/-- info: 'K63.W29_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K63.W29_free

/-- info: 'K63.w29_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K63.w29_rule

/-- info: 'K63.W29_arcsIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K63.W29_arcsIn

/-- info: 'K63.W29_outN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K63.W29_outN

/-- info: 'K63.W29_inN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K63.W29_inN

/-- info: 'K63.W29_indep5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K63.W29_indep5

/-- info: 'K63.W29_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K63.W29_table
