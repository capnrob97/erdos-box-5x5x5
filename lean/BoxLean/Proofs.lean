import BoxLean.Defs
import BoxLean.Cubes
import BoxLean.Checker
import BoxLean.Grids
import BoxLean.Cube
import BoxLean.Size4

/-!
# Erdős box problem: proofs (size 4 = 49, size 5 bounds, grid lemmas)

The five results restated in Check.lean, all fully proved: the example cubes,
the grid bounds, the size-5 upper bound, and the main result `box4_eq_49`.
-/

namespace BoxCube

section
-- Kernel evaluation of the Bool checker needs recursion headroom beyond Lean's
-- default; verified sufficient at 2048 for both example cubes.
set_option maxRecDepth 2048

/-- The generated size-4 example cube is box-free, checked by the kernel through
the Bool checker bridge (`not_hasBox_of_hasBoxBool_eq_false` + `decide`). -/
theorem cube49_no_box : ¬ HasBox cube49 :=
  not_hasBox_of_hasBoxBool_eq_false (by decide)

/-- The generated size-5 example cube is box-free, checked by the kernel through
the Bool checker bridge. -/
theorem cube88_no_box : ¬ HasBox cube88 :=
  not_hasBox_of_hasBoxBool_eq_false (by decide)

/-- Size 5 lower bound: a box-free cube with 88 cells exists. -/
theorem box5_ge_88 : 88 ∈ BoxFreeSizes 5 :=
  ⟨cube88, cube88_no_box, by rfl⟩

/-- **Stage-1 lemma.** The size-4 answer is at least 49: the generated box-free
example cube `cube49` has exactly 49 cells. -/
theorem box4_ge_49 : 49 ∈ BoxFreeSizes 4 :=
  ⟨cube49, cube49_no_box, by rfl⟩

end

open Finset

/-- **Main result (Stage 4).** The answer to the box problem for size 4 is exactly 49:
49 is a box-free size (`box4_ge_49`), and no box-free size is larger. The upper bound:
Step 1 gives `|S| ≤ 50`; Step 2 rules out `|S| = 50` by a tightness/parity argument
(every line has depth 3 or 4, every layer-pair overlap exactly 9, and Lemma C at
layer 0 would force `27 = 2k + 2`). -/
theorem box4_eq_49 : IsGreatest (BoxFreeSizes 4) 49 := by
  refine ⟨box4_ge_49, ?_⟩
  rintro k ⟨S, hS, rfl⟩
  have hle : S.card ≤ 50 := card_le_50 S hS
  have hne : S.card ≠ 50 := not_card_eq_50 S hS
  omega

/-- **Size 5 upper bound.** No box-free cube has more than 90 cells.

Cube-overlap counting (Stage 3):
- Lemma T: `|S| = ∑ xy, d(xy)` where `d(xy) = |Z S xy|` is the number of filled cells on
  the vertical line through `(x, y)`.
- By Lemma B, `∑ xy, C(d(xy), 2) = ∑ P ∈ powersetCard 2, |G S P|`, a sum over layer-pairs.
- By Lemma A + Stage 2's `grid_card_le`, each overlap grid has at most 12 cells; there are
  `C(5, 2) = 10` layer-pairs, so `∑ xy, C(d(xy), 2) ≤ 10 * 12 = 120`.
- By Lemma D, `3 * d ≤ C(d, 2) + 6`, hence
  `3 |S| = ∑ 3d ≤ ∑ (C(d,2) + 6) = ∑ C(d,2) + 25 * 6 ≤ 120 + 150 = 270`.
- Therefore `|S| ≤ 90`. -/
theorem box5_le_90 : ∀ S : Cube 5, ¬ HasBox S → S.card ≤ 90 := by
  intro S hnb
  -- Each overlap grid (two layers) is rectangle-free, hence has at most 12 cells.
  have hovl : ∀ P ∈ Finset.powersetCard 2 (univ : Finset (Fin 5)), (G S P).card ≤ 12 := by
    intro P hP
    obtain ⟨_, hP2⟩ := Finset.mem_powersetCard.mp hP
    have hr := overlaps_rectangle_free hnb hP2
    have hle := grid_card_le (n := 5) hr
    have hc : Nat.choose 5 2 = 10 := by decide
    rw [hc] at hle
    omega
  -- Pair-count bound: `∑ xy, C(d(xy), 2) ≤ 120` via Lemma B.
  have hsumC : ∑ xy ∈ (univ : Finset (Fin 5 × Fin 5)), ((Z S xy).card).choose 2 ≤ 120 := by
    rw [sum_choose_card_Z_eq_sum_G]
    calc ∑ P ∈ Finset.powersetCard 2 (univ : Finset (Fin 5)), (G S P).card
        ≤ ∑ P ∈ Finset.powersetCard 2 (univ : Finset (Fin 5)), (12 : ℕ) :=
          Finset.sum_le_sum hovl
      _ = (Finset.powersetCard 2 (univ : Finset (Fin 5))).card * 12 := by
          rw [Finset.sum_const]; simp
      _ = Nat.choose 5 2 * 12 := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      _ ≤ 120 := by decide
  -- Squeeze: `3 |S| ≤ ∑ (C(d,2) + 6) = ∑ C(d,2) + 150` via Lemma T and Lemma D.
  have hD : ∑ xy ∈ (univ : Finset (Fin 5 × Fin 5)), 3 * (Z S xy).card ≤
      ∑ xy ∈ (univ : Finset (Fin 5 × Fin 5)), (((Z S xy).card).choose 2 + 6) :=
    Finset.sum_le_sum fun _ _ => three_mul_le_choose_two_add_six _
  have hsplit : ∑ xy ∈ (univ : Finset (Fin 5 × Fin 5)), (((Z S xy).card).choose 2 + 6)
      = ∑ xy ∈ (univ : Finset (Fin 5 × Fin 5)), ((Z S xy).card).choose 2 +
        ∑ xy ∈ (univ : Finset (Fin 5 × Fin 5)), (6 : ℕ) :=
    Finset.sum_add_distrib
  have hconst : ∑ xy ∈ (univ : Finset (Fin 5 × Fin 5)), (6 : ℕ) = 150 := by
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  have hmulsum : ∑ xy ∈ (univ : Finset (Fin 5 × Fin 5)), 3 * (Z S xy).card =
      3 * S.card := by
    rw [card_eq_sum_card_Z, Finset.mul_sum]
  -- Chain: `3 |S| ≤ 120 + 150`, so `|S| ≤ 90`.
  have hchain : 3 * S.card ≤ 270 := by
    calc 3 * S.card
        = ∑ xy ∈ (univ : Finset (Fin 5 × Fin 5)), 3 * (Z S xy).card := hmulsum.symm
      _ ≤ ∑ xy ∈ (univ : Finset (Fin 5 × Fin 5)),
          (((Z S xy).card).choose 2 + 6) := hD
      _ = ∑ xy ∈ (univ : Finset (Fin 5 × Fin 5)), ((Z S xy).card).choose 2 +
          ∑ xy ∈ (univ : Finset (Fin 5 × Fin 5)), (6 : ℕ) := hsplit
      _ = ∑ xy ∈ (univ : Finset (Fin 5 × Fin 5)), ((Z S xy).card).choose 2 + 150 := by
          rw [hconst]
      _ ≤ 120 + 150 := Nat.add_le_add_right hsumC 150
      _ = 270 := by norm_num
  omega

/-- Grid fact behind the size-4 count: a rectangle-free 4 × 4 grid has at most 9 cells.
From `grid_card_le`: 2 * card ≤ C(4,2) + 3*4 = 6 + 12 = 18, so card ≤ 9. -/
theorem grid4_le_9 : ∀ G : Grid 4, ¬ HasRect G → G.card ≤ 9 := by
  intro G hnr
  have h := grid_card_le (n := 4) hnr
  have hc : Nat.choose 4 2 = 6 := by decide
  rw [hc] at h
  omega

/-- Grid fact behind the size-5 count: a rectangle-free 5 × 5 grid has at most 12 cells.
From `grid_card_le`: 2 * card ≤ C(5,2) + 3*5 = 10 + 15 = 25, so card ≤ 12. -/
theorem grid5_le_12 : ∀ G : Grid 5, ¬ HasRect G → G.card ≤ 12 := by
  intro G hnr
  have h := grid_card_le (n := 5) hnr
  have hc : Nat.choose 5 2 = 10 := by decide
  rw [hc] at h
  omega

end BoxCube
