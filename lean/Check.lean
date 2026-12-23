import BoxLean.Proofs

/-!
# Final check (FROZEN — do not edit)

Each `example` restates a result in terms of the frozen definitions in BoxLean/Defs.lean.
If Proofs.lean proves anything weaker or different, this file fails to compile.
`#print axioms` must list only propext, Classical.choice and Quot.sound.
-/

open BoxCube

/-- Main result: the answer to the box problem for size 4 is exactly 49.
`IsGreatest` means: 49 is a box-free size, and no box-free size is larger. -/
example : IsGreatest (BoxFreeSizes 4) 49 := BoxCube.box4_eq_49

/-- Size 5: a box-free cube with 88 cells exists, and none has more than 90. -/
example : 88 ∈ BoxFreeSizes 5 := BoxCube.box5_ge_88
example : ∀ S : Cube 5, ¬ HasBox S → S.card ≤ 90 := BoxCube.box5_le_90

/-- The grid facts behind them. -/
example : ∀ G : Grid 4, ¬ HasRect G → G.card ≤ 9 := BoxCube.grid4_le_9
example : ∀ G : Grid 5, ¬ HasRect G → G.card ≤ 12 := BoxCube.grid5_le_12

#print axioms BoxCube.box4_eq_49
#print axioms BoxCube.box5_ge_88
#print axioms BoxCube.box5_le_90
#print axioms BoxCube.grid4_le_9
#print axioms BoxCube.grid5_le_12
