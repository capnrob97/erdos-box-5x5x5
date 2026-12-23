import Mathlib
import BoxLean.Grids
import BoxLean.Cube

/-!
# Stage 4: size 4 is exactly 49 (`box4_eq_49`)

Route (the project plan), for a box-free `S : Cube 4`:
- Step 1: the bound. Six layer-pairs, each overlap ≤ 9 (Lemma A + `grid_card_le` at n = 4),
  so by Lemma B `∑ xy C(d(xy),2) ≤ 54`; with Lemma D (`3d ≤ C(d,2)+6`) and Lemma T,
  `3|S| ≤ 54 + 16·6 = 150`, hence `|S| ≤ 50`. The intermediate facts are factored into
  standalone lemmas because Step 2 needs them.
- Step 2: rule out `|S| = 50` by a tightness/parity argument: every inequality is an
  equality, so every line has `d = 3 ∨ d = 4` and every overlap is exactly 9; Lemma C at
  layer 0 gives `27 = Σ (if 0 ∈ Z then d-1 else 0)`, while the per-line identity
  `(if 0 ∈ Z then d-1 else 0) = 2·(if 0 ∈ Z then 1 else 0) + (d-3)` sums to an even number.
- Step 3: assemble `box4_eq_49`.
-/

open Finset Classical

namespace BoxCube

/-- Each layer-pair overlap of a box-free size-4 cube has at most 9 cells: by Lemma A the
overlap is rectangle-free, and Stage 2's grid bound at n = 4 gives `2·card ≤ C(4,2)+12 = 18`. -/
theorem overlap_card_le_9 (S : Cube 4) (hnb : ¬ HasBox S) {P : Finset (Fin 4)}
    (hP2 : P.card = 2) : (G S P).card ≤ 9 := by
  have hr := overlaps_rectangle_free hnb hP2
  have hle := grid_card_le (n := 4) hr
  have hc : Nat.choose 4 2 = 6 := by decide
  rw [hc] at hle
  omega

/-- The constant sum over the 16 lines of a size-4 cube: `∑ xy, 6 = 96`. -/
theorem const_sum_96 : ∑ _ ∈ (univ : Finset (Fin 4 × Fin 4)), (6 : ℕ) = 96 := by
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

/-- **Step 1.** For a box-free size-4 cube, `∑ xy C(d(xy),2) ≤ 54`: by Lemma B this equals
`Σ_P |G S P|` over the six layer-pairs, each at most 9. -/
theorem sum_choose_card_Z_le_54 (S : Cube 4) (hnb : ¬ HasBox S) :
    ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)), ((Z S xy).card).choose 2 ≤ 54 := by
  have hovl : ∀ P ∈ powersetCard 2 (univ : Finset (Fin 4)), (G S P).card ≤ 9 := by
    intro P hP
    exact overlap_card_le_9 S hnb (Finset.mem_powersetCard.mp hP).2
  calc ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)), ((Z S xy).card).choose 2
      = ∑ P ∈ powersetCard 2 (univ : Finset (Fin 4)), (G S P).card :=
        sum_choose_card_Z_eq_sum_G S
    _ ≤ ∑ P ∈ powersetCard 2 (univ : Finset (Fin 4)), (9 : ℕ) := Finset.sum_le_sum hovl
    _ = (powersetCard 2 (univ : Finset (Fin 4))).card * 9 := by
        rw [Finset.sum_const]; simp
    _ = Nat.choose 4 2 * 9 := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ ≤ 54 := by decide

/-- **Step 1 (the bound).** A box-free size-4 cube has at most 50 cells:
`3|S| = ∑ 3d ≤ ∑ (C(d,2)+6) = ΣC(d,2) + 96 ≤ 54 + 96 = 150`, so `|S| ≤ 50`. -/
theorem card_le_50 (S : Cube 4) (hnb : ¬ HasBox S) : S.card ≤ 50 := by
  have hD : ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)), 3 * (Z S xy).card ≤
      ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)), (((Z S xy).card).choose 2 + 6) :=
    Finset.sum_le_sum fun _ _ => three_mul_le_choose_two_add_six _
  have hsplit : ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)), (((Z S xy).card).choose 2 + 6)
      = ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)), ((Z S xy).card).choose 2 +
        ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)), (6 : ℕ) :=
    Finset.sum_add_distrib
  have hmulsum : ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)), 3 * (Z S xy).card =
      3 * S.card := by
    rw [card_eq_sum_card_Z, Finset.mul_sum]
  have hchain : 3 * S.card ≤ 150 := by
    calc 3 * S.card
        = ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)), 3 * (Z S xy).card := hmulsum.symm
      _ ≤ ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)),
          (((Z S xy).card).choose 2 + 6) := hD
      _ = ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)), ((Z S xy).card).choose 2 +
          ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)), (6 : ℕ) := hsplit
      _ = ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)), ((Z S xy).card).choose 2 + 96 := by
          rw [const_sum_96]
      _ ≤ 54 + 96 := Nat.add_le_add_right (sum_choose_card_Z_le_54 S hnb) 96
      _ = 150 := by norm_num
  omega

section Tightness

/-- **Step 2a.** If `|S| = 50` then the line squeeze is tight: `∑ xy C(d(xy),2) = 54`.
Indeed `150 = ∑ 3d ≤ Σ (C(d,2)+6) = ΣC(d,2) + 96 ≤ 54 + 96 = 150` forces equality. -/
theorem sum_choose_card_Z_eq_54 (S : Cube 4) (hnb : ¬ HasBox S) (hT50 : S.card = 50) :
    ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)), ((Z S xy).card).choose 2 = 54 := by
  have hmulsum : ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)), 3 * (Z S xy).card =
      3 * S.card := by
    rw [card_eq_sum_card_Z, Finset.mul_sum]
  have hDle : ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)), 3 * (Z S xy).card ≤
      ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)), (((Z S xy).card).choose 2 + 6) :=
    Finset.sum_le_sum fun _ _ => three_mul_le_choose_two_add_six _
  have hsplit : ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)), (((Z S xy).card).choose 2 + 6) =
      ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)), ((Z S xy).card).choose 2 +
        ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)), (6 : ℕ) :=
    Finset.sum_add_distrib
  have hc96 : ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)), (6 : ℕ) = 96 := const_sum_96
  have hle54 := sum_choose_card_Z_le_54 S hnb
  omega

/-- **Step 2b.** If `|S| = 50` then the overlap squeeze is tight: by Lemma B, the overlaps
add up to exactly 54. -/
theorem sum_overlap_card_eq_54 (S : Cube 4) (hnb : ¬ HasBox S) (hT50 : S.card = 50) :
    ∑ P ∈ powersetCard 2 (univ : Finset (Fin 4)), (G S P).card = 54 := by
  have h1 := sum_choose_card_Z_eq_sum_G S
  rw [sum_choose_card_Z_eq_54 S hnb hT50] at h1
  exact h1.symm

/-- **Step 2c.** Every layer-pair overlap has exactly 9 cells: if one were smaller,
`Finset.sum_lt_sum` would make the total `< 6 · 9 = 54`, contradicting Step 2b. -/
theorem overlap_card_eq_9 (S : Cube 4) (hnb : ¬ HasBox S) (hT50 : S.card = 50)
    {P : Finset (Fin 4)} (hP : P ∈ powersetCard 2 (univ : Finset (Fin 4))) :
    (G S P).card = 9 := by
  have hovl : ∀ Q ∈ powersetCard 2 (univ : Finset (Fin 4)),
      (G S Q).card ≤ 9 := fun _ hQ => overlap_card_le_9 S hnb (Finset.mem_powersetCard.mp hQ).2
  by_contra hne
  have hlt : (G S P).card < 9 := lt_of_not_ge (fun hh => hne (Nat.le_antisymm (hovl P hP) hh))
  have hsumconst : ∑ Q ∈ powersetCard 2 (univ : Finset (Fin 4)), (9 : ℕ) = 54 := by
    rw [Finset.sum_const]
    simp only [smul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
    decide
  have hstrict : ∑ Q ∈ powersetCard 2 (univ : Finset (Fin 4)), (G S Q).card <
      ∑ Q ∈ powersetCard 2 (univ : Finset (Fin 4)), (9 : ℕ) :=
    Finset.sum_lt_sum hovl ⟨P, hP, hlt⟩
  rw [hsumconst] at hstrict
  have heq := sum_overlap_card_eq_54 S hnb hT50
  omega

/-- **Step 2d.** Every line has depth exactly 3 or 4: if some line had `3d < C(d,2) + 6`,
`Finset.sum_lt_sum` would make the squeeze strict and contradict Step 2a. -/
theorem card_Z_eq_three_or_four (S : Cube 4) (hnb : ¬ HasBox S) (hT50 : S.card = 50)
    (xy : Fin 4 × Fin 4) :
    (Z S xy).card = 3 ∨ (Z S xy).card = 4 := by
  have hleD : ∀ a ∈ (univ : Finset (Fin 4 × Fin 4)),
      3 * (Z S a).card ≤ ((Z S a).card).choose 2 + 6 :=
    fun _ _ => three_mul_le_choose_two_add_six _
  have hle4 : ∀ a ∈ (univ : Finset (Fin 4 × Fin 4)), (Z S a).card ≤ 4 := by
    intro a _
    have h1 : (Z S a).card ≤ Fintype.card (Fin 4) := Finset.card_le_univ _
    rw [Fintype.card_fin] at h1
    exact h1
  -- The squeeze must be tight on this line too: if `3d < C(d,2)+6` here,
  -- `Finset.sum_lt_sum` would contradict Step 2a.
  have heq : 3 * (Z S xy).card = ((Z S xy).card).choose 2 + 6 := by
    have hlexy := hleD xy (Finset.mem_univ _)
    by_contra hne'
    have hlt : 3 * (Z S xy).card < ((Z S xy).card).choose 2 + 6 := by omega
    have hstrict : ∑ a ∈ (univ : Finset (Fin 4 × Fin 4)), 3 * (Z S a).card <
        ∑ a ∈ (univ : Finset (Fin 4 × Fin 4)), (((Z S a).card).choose 2 + 6) :=
      Finset.sum_lt_sum hleD ⟨xy, Finset.mem_univ _, hlt⟩
    have hsplit2 : ∑ a ∈ (univ : Finset (Fin 4 × Fin 4)), (((Z S a).card).choose 2 + 6) =
        ∑ a ∈ (univ : Finset (Fin 4 × Fin 4)), ((Z S a).card).choose 2 +
          ∑ a ∈ (univ : Finset (Fin 4 × Fin 4)), (6 : ℕ) :=
      Finset.sum_add_distrib
    have hsumconst' : ∑ a ∈ (univ : Finset (Fin 4 × Fin 4)), (6 : ℕ) = 96 := const_sum_96
    have heq54 := sum_choose_card_Z_eq_54 S hnb hT50
    have hmulsum : ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)), 3 * (Z S xy).card =
        3 * S.card := by
      rw [card_eq_sum_card_Z, Finset.mul_sum]
    omega
  exact eq_cases_of_le_four _ (hle4 xy (Finset.mem_univ _)) heq

/-- **Step 2e.** Layer 0's overlaps add up to 27: each `{0, z'}` has card 2 (so `z' ≠ 0`),
hence lies in the layer-pairs, hence by Step 2c its overlap is exactly 9; three terms. -/
theorem sum_overlap_layer_zero (S : Cube 4) (hnb : ¬ HasBox S) (hT50 : S.card = 50) :
    ∑ z' ∈ (univ : Finset (Fin 4)).erase 0, (G S {(0 : Fin 4), z'}).card = 27 := by
  have hrw : ∑ z' ∈ (univ : Finset (Fin 4)).erase (0 : Fin 4),
      (G S {(0 : Fin 4), z'}).card =
        ∑ z' ∈ (univ : Finset (Fin 4)).erase (0 : Fin 4), (9 : ℕ) := by
    apply Finset.sum_congr rfl
    intro z' hz'
    have hne : (0 : Fin 4) ≠ z' := fun h => (Finset.mem_erase.mp hz').1 h.symm
    exact overlap_card_eq_9 S hnb hT50
      (mem_powersetCard.mpr ⟨fun _ _ => mem_univ _, card_pair hne⟩)
  rw [hrw]
  have hconst : ∑ z' ∈ (univ : Finset (Fin 4)).erase (0 : Fin 4), (9 : ℕ) = 27 := by
    rw [Finset.sum_const, smul_eq_mul]
    have hcard : ((univ : Finset (Fin 4)).erase (0 : Fin 4)).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
    omega
  exact hconst

/-- **Step 2f.** The per-line identity: `(if 0 ∈ Z then d-1 else 0) =
2·(if 0 ∈ Z then 1 else 0) + (d-3)` for every line. Case `d = 4`: the line is full, so
`0 ∈ Z` (else `Z ≠ univ` with card 4 would contradict `Finset.eq_univ_of_card`). -/
theorem ite_identity (S : Cube 4) (hnb : ¬ HasBox S) (hT50 : S.card = 50)
    (xy : Fin 4 × Fin 4) :
    (if (0 : Fin 4) ∈ Z S xy then (Z S xy).card - 1 else 0) =
      2 * (if (0 : Fin 4) ∈ Z S xy then 1 else 0) + ((Z S xy).card - 3) := by
  rcases card_Z_eq_three_or_four S hnb hT50 xy with h3 | h4
  · rw [h3]
    by_cases h0 : (0 : Fin 4) ∈ Z S xy
    · rw [ite_eq_left h0, ite_eq_left h0]
    · rw [ite_eq_right h0, ite_eq_right h0]
  · have hfull : Z S xy = univ := by
      apply Finset.eq_univ_of_card
      rw [h4, Fintype.card_fin]
    have h0 : (0 : Fin 4) ∈ Z S xy := by rw [hfull]; exact Finset.mem_univ _
    rw [ite_eq_left h0, ite_eq_left h0]
    omega

/-- **Step 2g.** Parity contradiction: summing the per-line identity over all 16 lines gives
`Σ (if 0 ∈ Z then d-1 else 0) = 2·(Σ [0 ∈ Z]) + Σ (d-3) = 2k + 2`, an even number; but
Lemma C at layer 0 plus Step 2e says that sum is 27. Contradiction. -/
theorem not_card_50 (S : Cube 4) (hnb : ¬ HasBox S) (hT50 : S.card = 50) : False := by
  have hC := one_layer_overlaps_exact (n := 4) S (0 : Fin 4)
  have hid : ∀ xy ∈ (univ : Finset (Fin 4 × Fin 4)),
      (if (0 : Fin 4) ∈ Z S xy then (Z S xy).card - 1 else 0) =
        2 * (if (0 : Fin 4) ∈ Z S xy then 1 else 0) + ((Z S xy).card - 3) :=
    fun _ _ => ite_identity S hnb hT50 _
  have hsplit2 : ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)),
      (if (0 : Fin 4) ∈ Z S xy then (Z S xy).card - 1 else 0) =
      ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)),
        (2 * (if (0 : Fin 4) ∈ Z S xy then 1 else 0)
          + ((Z S xy).card - 3)) :=
    Finset.sum_congr rfl hid
  have hsplit3 : ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)),
      (2 * (if (0 : Fin 4) ∈ Z S xy then 1 else 0)
        + ((Z S xy).card - 3)) =
      ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)),
        2 * (if (0 : Fin 4) ∈ Z S xy then 1 else 0) +
        ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)), ((Z S xy).card - 3) :=
    Finset.sum_add_distrib
  have hmulsum2 : ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)),
      2 * (if (0 : Fin 4) ∈ Z S xy then 1 else 0) =
      2 * ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)),
        (if (0 : Fin 4) ∈ Z S xy then 1 else 0) := by
    rw [← Finset.mul_sum]
  have hdge3 : ∀ xy ∈ (univ : Finset (Fin 4 × Fin 4)), 3 ≤ (Z S xy).card := by
    intro xy _
    rcases card_Z_eq_three_or_four S hnb hT50 xy with h | h <;> omega
  have hpoint : ∀ xy ∈ (univ : Finset (Fin 4 × Fin 4)),
      (Z S xy).card = (Z S xy).card - 3 + 3 := fun _ _ =>
    (Nat.sub_add_cancel (hdge3 _ (Finset.mem_univ _))).symm
  have hsumd : ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)), (Z S xy).card =
      ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)), ((Z S xy).card - 3) +
        ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)), (3 : ℕ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl hpoint
  have hconst3 : ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)), (3 : ℕ) = 48 := by
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  have hsumT : ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)), (Z S xy).card = 50 :=
    (card_eq_sum_card_Z S).symm.trans hT50
  have heq27 : ∑ xy ∈ (univ : Finset (Fin 4 × Fin 4)),
      (if (0 : Fin 4) ∈ Z S xy then (Z S xy).card - 1 else 0) = 27 := by
    rw [← hC]
    exact sum_overlap_layer_zero S hnb hT50
  omega

end Tightness

/-- **Step 2 (final).** No box-free size-4 cube has 50 cells. -/
theorem not_card_eq_50 (S : Cube 4) (hnb : ¬ HasBox S) : S.card ≠ 50 :=
  fun hT50 => not_card_50 S hnb hT50

end BoxCube