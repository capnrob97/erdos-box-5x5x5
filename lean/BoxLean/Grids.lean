import Mathlib
import BoxLean.Defs

/-!
# Stage 2: the rectangle-free grid bound (general counting lemma)

For every n, a rectangle-free `G : Grid n` satisfies `2 * G.card ≤ n.choose 2 + 3 * n`.

Route (no images, no fibers — column filtering only):
- For a column c, `R G c` is the finset of rows r with (r, c) ∈ G.
- Lemma 1: `G.card = ∑ c, (R G c).card` (count each cell once, in its own column).
- Lemma 2: for c₁ ≠ c₂, `(R G c₁).powersetCard 2` and `(R G c₂).powersetCard 2` are
  disjoint — a shared 2-element row set would place four cells at (rᵢ, cⱼ), a rectangle.
- Lemma 3: `∑ c, ((R G c).card).choose 2 ≤ n.choose 2`, since the union of the
  column pair-sets is a subset of all pairs of rows.
- Arithmetic: `∀ d : ℕ, 2 * d ≤ d.choose 2 + 3`.
- Chain: `2 * |G| = ∑ c, 2·(R G c).card ≤ ∑ c, ((R G c).card).choose 2 + 3
        ≤ n.choose 2 + 3n`.
-/

open Finset Classical

namespace BoxCube

variable {n : ℕ}

/-- The rows filled in column `c` of the grid `G`. -/
def R (G : Grid n) (c : Fin n) : Finset (Fin n) :=
  (univ : Finset (Fin n)).filter fun r => (r, c) ∈ G

@[simp] theorem mem_R {G : Grid n} {c r : Fin n} : r ∈ R G c ↔ (r, c) ∈ G := by
  simp [R]

/-- **Lemma 1 (count by columns).** The number of filled cells equals the sum over
columns of the number of filled rows in each column. -/
theorem card_eq_sum_card_R (G : Grid n) :
    G.card = ∑ c ∈ (univ : Finset (Fin n)), (R G c).card := by
  have h1 : G.card = ∑ p ∈ (univ : Finset (Fin n × Fin n)),
      if p ∈ G then (1 : ℕ) else 0 :=
    Finset.card_eq_sum_ite (Finset.subset_univ _)
  rw [h1]
  have hswap : ∑ p ∈ (univ : Finset (Fin n × Fin n)), (if p ∈ G then (1 : ℕ) else 0) =
      ∑ c ∈ (univ : Finset (Fin n)), ∑ r ∈ (univ : Finset (Fin n)), if (r, c) ∈ G then (1 : ℕ) else 0 := by
    have hprod : (Finset.univ : Finset (Fin n × Fin n)) =
        (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)) := rfl
    rw [hprod]
    exact Finset.sum_product_right _ _ _
  rw [hswap]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  show (∑ r ∈ (univ : Finset (Fin n)), if (r, c) ∈ G then (1 : ℕ) else 0) = (R G c).card
  exact Finset.sum_boole (fun r => (r, c) ∈ G) (Finset.univ : Finset (Fin n))

/-- **Arithmetic.** For every natural number d: `2 * d ≤ C(d, 2) + 3`. -/
theorem two_le_mul_add_three : ∀ d : ℕ, 2 * d ≤ d.choose 2 + 3 := by
  intro d
  have key : ∀ m : ℕ, 2 * (4 + m) ≤ (4 + m).choose 2 + 3 := by
    intro m
    induction m with
    | zero => decide
    | succ e ih =>
      have hp : (4 + (e + 1)).choose 2 = (4 + e).choose 1 + (4 + e).choose 2 :=
        Nat.choose_succ_succ' (4 + e) 1
      rw [hp, Nat.choose_one_right] at *
      omega
  by_cases h : 4 ≤ d
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h
    exact he ▸ key e
  · have h4 : d ≤ 3 := by omega
    interval_cases d <;> decide

/-- **Lemma 2 (two columns share at most one row).** If `G` has no rectangle, then the
pair sets of two distinct columns are disjoint: a shared 2-element row set would place
all four cells `(rᵢ, cⱼ)` in `G`, forming a rectangle. -/
theorem R_disjoint_powersetCard_two {G : Grid n} (hnr : ¬ HasRect G) {c₁ c₂ : Fin n}
    (hc : c₁ ≠ c₂) :
    Disjoint ((R G c₁).powersetCard 2) ((R G c₂).powersetCard 2) := by
  rw [Finset.disjoint_left]
  intro s hs₁ hs₂
  obtain ⟨hsub₁, hc1⟩ := Finset.mem_powersetCard.mp hs₁
  obtain ⟨hsub₂, _hc2⟩ := Finset.mem_powersetCard.mp hs₂
  obtain ⟨r₁, r₂, hrne, hs⟩ := Finset.card_eq_two.mp hc1
  have hm1 : r₁ ∈ s := by rw [hs]; simp
  have hm2 : r₂ ∈ s := by rw [hs]; simp
  have g11 : (r₁, c₁) ∈ G := mem_R.mp (hsub₁ hm1)
  have g21 : (r₂, c₁) ∈ G := mem_R.mp (hsub₁ hm2)
  have g12 : (r₁, c₂) ∈ G := mem_R.mp (hsub₂ hm1)
  have g22 : (r₂, c₂) ∈ G := mem_R.mp (hsub₂ hm2)
  rcases lt_or_gt_of_ne hrne with hrow | hrow <;> rcases lt_or_gt_of_ne hc with hcol | hcol
  · exact hnr ⟨r₁, r₂, c₁, c₂, hrow, hcol, g11, g12, g21, g22⟩
  · exact hnr ⟨r₁, r₂, c₂, c₁, hrow, hcol, g12, g11, g22, g21⟩
  · exact hnr ⟨r₂, r₁, c₁, c₂, hrow, hcol, g21, g22, g11, g12⟩
  · exact hnr ⟨r₂, r₁, c₂, c₁, hrow, hcol, g22, g21, g12, g11⟩

/-- **Lemma 3 (pair count).** The total number of row-pairs filled within columns is at
most `n.choose 2`: by Lemma 2 the column pair-sets are pairwise disjoint, so their union
has cardinality equal to the sum, and every element is a 2-element subset of rows. -/
theorem sum_choose_card_R_le (G : Grid n) (hnr : ¬ HasRect G) :
    ∑ c ∈ (univ : Finset (Fin n)), ((R G c).card).choose 2 ≤ n.choose 2 := by
  calc ∑ c ∈ (univ : Finset (Fin n)), ((R G c).card).choose 2
      = ∑ c ∈ (univ : Finset (Fin n)), ((R G c).powersetCard 2).card := by
        refine Finset.sum_congr rfl (fun c _ => ?_)
        exact (Finset.card_powersetCard 2 (R G c)).symm
    _ = ((univ : Finset (Fin n)).biUnion fun c => (R G c).powersetCard 2).card := by
        rw [Finset.card_biUnion]
        intro i hi j hj hne
        exact R_disjoint_powersetCard_two hnr hne
    _ ≤ ((univ : Finset (Fin n)).powersetCard 2).card := by
        apply Finset.card_le_card
        intro s hs
        obtain ⟨c, _, hsc⟩ := Finset.mem_biUnion.mp hs
        obtain ⟨_hsub, hc2⟩ := Finset.mem_powersetCard.mp hsc
        exact Finset.mem_powersetCard.mpr ⟨fun x _ => Finset.mem_univ x, hc2⟩
    _ = n.choose 2 := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Stage 2 counting bound (general n).** A rectangle-free grid has at most half of
`n.choose 2 + 3 * n` cells. -/
theorem grid_card_le {G : Grid n} (hnr : ¬ HasRect G) :
    2 * G.card ≤ n.choose 2 + 3 * n := by
  have hconst : ∑ c ∈ (univ : Finset (Fin n)), (3 : ℕ) = 3 * n := by
    rw [Finset.sum_const]
    simp [mul_comm]
  calc 2 * G.card
      = ∑ c ∈ (univ : Finset (Fin n)), 2 * (R G c).card := by
        rw [card_eq_sum_card_R, Finset.mul_sum]
    _ ≤ ∑ c ∈ (univ : Finset (Fin n)), (((R G c).card).choose 2 + 3) :=
        Finset.sum_le_sum fun c _ => two_le_mul_add_three (R G c).card
    _ = (∑ c ∈ (univ : Finset (Fin n)), ((R G c).card).choose 2)
        + ∑ c ∈ (univ : Finset (Fin n)), (3 : ℕ) :=
        Finset.sum_add_distrib
    _ = (∑ c ∈ (univ : Finset (Fin n)), ((R G c).card).choose 2) + 3 * n := by
        rw [hconst]
    _ ≤ n.choose 2 + 3 * n :=
        Nat.add_le_add_right (sum_choose_card_R_le G hnr) (3 * n)

end BoxCube
