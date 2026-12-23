import Mathlib
import BoxLean.Defs

/-!
# Stage 3: the cube bound for size 5 (88 ≤ answer ≤ 90, upper half)

Route (cube-overlap counting):
- For a cube `S` and a line `xy : Fin n × Fin n`, `Z S xy` is the finset of filled cells
  `(xy.1, xy.2, z)` on that vertical line; `d = (Z S xy).card`.
- Lemma T (total): `S.card = ∑ xy, (Z S xy).card` — each cell counted once, on its own line.
- For a set of layers `P : Finset (Fin n)`, `G S P` is the grid of cells filled in *every*
  layer of `P`; for `P = {z₁, z₂}` this is the overlap of two layers.
- Lemma A: if `S` has no box and `P.card = 2`, then `G S P` is rectangle-free; by Stage 2's
  `grid_card_le`, each overlap has at most `(n.choose 2 + 3n)/2` cells (≤ 12 for n = 5).
- Lemma B (pair count, exact): `∑ xy, ((Z S xy).card).choose 2 = ∑ P ∈ univ.powersetCard 2,
  (G S P).card` — both sides count pairs (cell-line pair, layer pair) via a sum swap.
- Lemma C (one layer's overlaps, exact): `∑ z' ≠ z, |G S {z, z'}| = ∑ xy, if z ∈ Z S xy
  then (Z S xy).card - 1 else 0`. Needed for Stage 4, not for the n = 5 upper bound.
- Lemma D (squeeze): `∀ d : ℕ, 3 * d ≤ d.choose 2 + 6`, and `d ≤ 4 → 3*d = C(d,2)+6 →
  d = 3 ∨ d = 4`.
- Chain for n = 5: `3·|S| = ∑ 3d ≤ ∑ (C(d,2) + 6) ≤ 10·12 + 150 = 270`, so `|S| ≤ 90`.
-/

open Finset Classical

namespace BoxCube

variable {n : ℕ}

/-- The filled cells on the vertical line through `(x, y)` of the cube `S`:
`Z S xy = {z | (x, y, z) ∈ S}`. -/
def Z (S : Cube n) (xy : Fin n × Fin n) : Finset (Fin n) :=
  (univ : Finset (Fin n)).filter fun z => (xy.1, xy.2, z) ∈ S

@[simp] theorem mem_Z {S : Cube n} {xy : Fin n × Fin n} {z : Fin n} :
    z ∈ Z S xy ↔ (xy.1, xy.2, z) ∈ S := by
  simp [Z]

/-- The cells of the grid that are filled in **every** layer of `P`:
`G S P = {xy | ∀ z ∈ P, (x, y, z) ∈ S}`. For `P = {z₁, z₂}` this is the overlap of the
two layers `z₁` and `z₂`. -/
def G (S : Cube n) (P : Finset (Fin n)) : Grid n :=
  (univ : Finset (Fin n × Fin n)).filter fun xy => P ⊆ Z S xy

@[simp] theorem mem_G {S : Cube n} {P : Finset (Fin n)} {xy : Fin n × Fin n} :
    xy ∈ G S P ↔ P ⊆ Z S xy := by
  simp [G]

/-- **Lemma T (total).** The number of filled cells equals the sum over vertical lines of
the number of filled cells on each line. -/
theorem card_eq_sum_card_Z (S : Cube n) :
    S.card = ∑ xy ∈ (univ : Finset (Fin n × Fin n)), (Z S xy).card := by
  have h1 : S.card = ∑ p ∈ (univ : Finset (Fin n × Fin n × Fin n)),
      if p ∈ S then (1 : ℕ) else 0 :=
    Finset.card_eq_sum_ite (Finset.subset_univ _)
  rw [h1]
  -- Reindex cells from `(x, yz)` to `((xy), z)` coordinates via `Equiv.prodAssoc.symm`.
  have hreind : ∑ p ∈ (univ : Finset (Fin n × Fin n × Fin n)),
      (if p ∈ S then (1 : ℕ) else 0) =
      ∑ q ∈ (univ : Finset ((Fin n × Fin n) × Fin n)),
        if Equiv.prodAssoc (Fin n) (Fin n) (Fin n) q ∈ S then (1 : ℕ) else 0 :=
    Finset.sum_equiv ((Equiv.prodAssoc (Fin n) (Fin n) (Fin n)).symm)
      (by intro i; simp) (by intro i _; rfl)
  rw [hreind]
  have hprod : (univ : Finset ((Fin n × Fin n) × Fin n)) =
      (univ : Finset (Fin n × Fin n)) ×ˢ (univ : Finset (Fin n)) := rfl
  rw [hprod, Finset.sum_product_right]
  -- Now the outer sum is over layers; flip it with `sum_comm` to group by lines.
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun xy _ => ?_)
  -- Per line: the indicator sum over z equals `(Z S xy).card`, via `sum_boole`.
  have hboole : (∑ z ∈ (univ : Finset (Fin n)),
      if Equiv.prodAssoc (Fin n) (Fin n) (Fin n) ((xy.1, xy.2), z) ∈ S then (1 : ℕ) else 0) =
      ((univ : Finset (Fin n)).filter fun z => (xy.1, xy.2, z) ∈ S).card :=
    Finset.sum_boole (fun z => (xy.1, xy.2, z) ∈ S) (univ : Finset (Fin n))
  exact hboole

/-- **Lemma B (pair count, exact).** The total number of pairs of filled cells on a common
line equals the sum over layer-pairs `P` of the overlap size: every pair `(z₁, z₂)` with
both layers filled on line `xy` is counted exactly once, in `G S {z₁, z₂}`. -/
theorem sum_choose_card_Z_eq_sum_G (S : Cube n) :
    ∑ xy ∈ (univ : Finset (Fin n × Fin n)), ((Z S xy).card).choose 2 =
      ∑ P ∈ powersetCard 2 (univ : Finset (Fin n)), (G S P).card := by
  -- LHS: rewrite each `C(d, 2)` as the card of `(Z S xy).powersetCard 2`, then re-express
  -- that power set as a filter of all layer-pairs.
  have hL : ∑ xy ∈ (univ : Finset (Fin n × Fin n)), ((Z S xy).card).choose 2 =
      ∑ xy ∈ (univ : Finset (Fin n × Fin n)),
        ∑ P ∈ powersetCard 2 (univ : Finset (Fin n)), if P ⊆ Z S xy then (1 : ℕ) else 0 := by
    calc ∑ xy ∈ (univ : Finset (Fin n × Fin n)), ((Z S xy).card).choose 2
        = ∑ xy ∈ (univ : Finset (Fin n × Fin n)),
            ((Z S xy).powersetCard 2).card := by
          refine Finset.sum_congr rfl (fun xy _ => ?_)
          exact (Finset.card_powersetCard 2 (Z S xy)).symm
      _ = ∑ xy ∈ (univ : Finset (Fin n × Fin n)),
            (((univ : Finset (Fin n)).powersetCard 2).filter fun P => P ⊆ Z S xy).card := by
          refine Finset.sum_congr rfl (fun xy _ => ?_)
          congr 1
          ext P
          simp only [mem_filter, mem_powersetCard]
          constructor
          · rintro ⟨hsubT, hc⟩
            exact ⟨⟨fun x _ => Finset.mem_univ x, hc⟩, hsubT⟩
          · rintro ⟨⟨_huniv, hc⟩, hsubT⟩
            exact ⟨hsubT, hc⟩
      _ = ∑ xy ∈ (univ : Finset (Fin n × Fin n)),
            ∑ P ∈ powersetCard 2 (univ : Finset (Fin n)), if P ⊆ Z S xy then (1 : ℕ) else 0 := by
          refine Finset.sum_congr rfl (fun xy _ => ?_)
          exact (Finset.sum_boole (fun P => P ⊆ Z S xy)
            ((univ : Finset (Fin n)).powersetCard 2)).symm
  -- RHS: expand each overlap card as an indicator sum over lines.
  have hR : ∑ P ∈ powersetCard 2 (univ : Finset (Fin n)), (G S P).card =
      ∑ P ∈ powersetCard 2 (univ : Finset (Fin n)),
        ∑ xy ∈ (univ : Finset (Fin n × Fin n)), if P ⊆ Z S xy then (1 : ℕ) else 0 := by
    refine Finset.sum_congr rfl (fun P _ => ?_)
    show ((univ : Finset (Fin n × Fin n)).filter fun xy => P ⊆ Z S xy).card =
      ∑ xy ∈ (univ : Finset (Fin n × Fin n)), if P ⊆ Z S xy then (1 : ℕ) else 0
    exact (Finset.sum_boole (fun xy => P ⊆ Z S xy)
      (univ : Finset (Fin n × Fin n))).symm
  rw [hL, hR]
  exact Finset.sum_comm

/-- Membership in a two-element finset: an element of `P = {a, b}` equals `a` or `b`. -/theorem mem_pair {α : Type} {P : Finset α} {a b x : α}
    (hP : P = {a, b}) (hx : x ∈ P) : x = a ∨ x = b := by
  rw [hP] at hx
  exact (Finset.mem_insert.mp hx).elim Or.inl (fun h => Or.inr (Finset.mem_singleton.mp h))

/-- **Lemma A (overlaps are rectangle-free).** If `S` has no box and `P` has exactly two
layers, then the overlap grid `G S P` contains no rectangle: a rectangle in the overlap
would supply the eight corners of a box in `S`. -/
theorem overlaps_rectangle_free {S : Cube n} (hnb : ¬ HasBox S) {P : Finset (Fin n)}
    (hP2 : P.card = 2) : ¬ HasRect (G S P) := by
  obtain ⟨a, b, hab, hPeq⟩ :
      ∃ z₁ z₂ : Fin n, z₁ < z₂ ∧ P = {z₁, z₂} := by
    obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp hP2
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨u, v, h, heq⟩
    · exact ⟨v, u, h, by rw [heq, Finset.pair_comm]⟩
  rintro ⟨x₁, x₂, y₁, y₂, hx, hy, hc11, hc12, hc21, hc22⟩
  -- Each rectangle corner lies in every layer of `P`, hence in both layers `a` and `b`.
  have hZ : ∀ p ∈ ({(x₁, y₁), (x₁, y₂), (x₂, y₁), (x₂, y₂)} : Finset (Fin n × Fin n)),
      P ⊆ Z S p := by
    intro p hp
    have hG : p ∈ G S P := by
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact hc11
      · exact hc12
      · exact hc21
      · exact hc22
    exact (mem_G.mp hG)
  -- Both layers `a` and `b` belong to `P`, so every corner is filled in both.
  have haP : a ∈ P := by rw [hPeq]; simp
  have hbP : b ∈ P := by rw [hPeq]; simp
  -- The four rectangle corners, as members of the corner finset.
  have hc11' : (x₁, y₁) ∈ ({(x₁, y₁), (x₁, y₂), (x₂, y₁), (x₂, y₂)} :
      Finset (Fin n × Fin n)) := by simp
  have hc12' : (x₁, y₂) ∈ ({(x₁, y₁), (x₁, y₂), (x₂, y₁), (x₂, y₂)} :
      Finset (Fin n × Fin n)) := by simp
  have hc21' : (x₂, y₁) ∈ ({(x₁, y₁), (x₁, y₂), (x₂, y₁), (x₂, y₂)} :
      Finset (Fin n × Fin n)) := by simp
  have hc22' : (x₂, y₂) ∈ ({(x₁, y₁), (x₁, y₂), (x₂, y₁), (x₂, y₂)} :
      Finset (Fin n × Fin n)) := by simp
  -- The eight box corners, in the order of `HasBox`.
  refine hnb ⟨x₁, x₂, y₁, y₂, a, b, hx, hy, hab,
    mem_Z.mp (hZ _ hc11' haP),
    mem_Z.mp (hZ _ hc11' hbP),
    mem_Z.mp (hZ _ hc12' haP),
    mem_Z.mp (hZ _ hc12' hbP),
    mem_Z.mp (hZ _ hc21' haP),
    mem_Z.mp (hZ _ hc21' hbP),
    mem_Z.mp (hZ _ hc22' haP),
    mem_Z.mp (hZ _ hc22' hbP)⟩

/-- Pair-subset decomposition, hand-proved (`Finset.pair_subset_iff` does not exist in
this Mathlib revision; the `Insert` instance for `Finset` needs `DecidableEq α`). -/
theorem pair_subset {α : Type} [DecidableEq α] {a b : α} {T : Finset α} :
    ({a, b} : Finset α) ⊆ T ↔ a ∈ T ∧ b ∈ T := by
  constructor
  · intro h
    exact ⟨h (Finset.mem_insert.mpr (Or.inl rfl)),
           h (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl)))⟩
  · rintro ⟨ha, hb⟩ y hy
    have : y = a ∨ y = b := by simpa using hy
    rcases this with rfl | rfl
    · exact ha
    · exact hb

/-- Indicator-sum ↔ filter-card bridge for `ℕ`. Hand-proved because in this Mathlib
revision the indicator/`natCast_card_filter` lemmas are stated via Set-builder `ncard`
with coercions, unusable as a plain-`ℕ` bridge. Note: `Finset.induction_on` itself
requires `[DecidableEq α]` in this revision.

Parenthesization rule (critical): every sum whose body is an unparenthesized
`if … then … else …` must itself be wrapped in parentheses whenever it is followed by
`=` or `_ =`; otherwise the big-operator binder greedily absorbs the trailing token into
the `else` branch and elaboration collapses to `AddCommMonoid Prop`. -/
theorem indicator_sum_eq_card_filter {α : Type} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    ∑ x ∈ s, (if p x then (1 : ℕ) else 0) = (s.filter p).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    by_cases hpa : p a
    · have hmem : a ∉ s.filter p := by
        intro h; exact ha ((Finset.mem_filter.mp h).1)
      rw [ite_eq_left hpa, Finset.filter_insert, ite_eq_left hpa,
          Finset.card_insert_of_notMem hmem, ih]
      omega
    · rw [ite_eq_right hpa, Finset.filter_insert, ite_eq_right hpa, ih]
      omega

/-- **Lemma C (one layer's overlaps, exact).** For a fixed layer `z`, the sum of the
overlap sizes with every other layer equals
`∑ xy, if z ∈ Z S xy then (Z S xy).card - 1 else 0`: both sides count pairs `(xy, z')`
with `z' ≠ z` and `z, z'` both filled on line `xy`. Needed for Stage 4; not used by
`box5_le_90`. -/
theorem one_layer_overlaps_exact (S : Cube n) (z : Fin n) :
    ∑ z' ∈ (univ : Finset (Fin n)).erase z, (G S {z, z'}).card =
      ∑ xy ∈ (univ : Finset (Fin n × Fin n)),
        if z ∈ Z S xy then (Z S xy).card - 1 else 0 := by
  calc
    _ = ∑ z' ∈ (univ : Finset (Fin n)).erase z,
          ∑ xy ∈ (univ : Finset (Fin n × Fin n)),
            if ({z, z'} : Finset (Fin n)) ⊆ Z S xy then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl (fun z' _ => ?_)
      -- `(G S {z, z'}).card` as a sum of indicators over all lines.
      have hfilt : ((univ : Finset (Fin n × Fin n)).filter
          (fun xy => ({z, z'} : Finset (Fin n)) ⊆ Z S xy)) = G S {z, z'} := by
        ext xy
        simp [G]
      calc (G S ({z, z'} : Finset (Fin n))).card
          _ = ((univ : Finset (Fin n × Fin n)).filter
                (fun xy => ({z, z'} : Finset (Fin n)) ⊆ Z S xy)).card := by rw [hfilt]
          _ = ∑ xy ∈ (univ : Finset (Fin n × Fin n)),
                if ({z, z'} : Finset (Fin n)) ⊆ Z S xy then (1 : ℕ) else 0 :=
            (indicator_sum_eq_card_filter _ _).symm
    _ = ∑ xy ∈ (univ : Finset (Fin n × Fin n)),
          ∑ z' ∈ (univ : Finset (Fin n)).erase z,
            if ({z, z'} : Finset (Fin n)) ⊆ Z S xy then (1 : ℕ) else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ xy ∈ (univ : Finset (Fin n × Fin n)),
          if z ∈ Z S xy then (Z S xy).card - 1 else 0 := by
      refine Finset.sum_congr rfl (fun xy _ => ?_)
      by_cases hz : z ∈ Z S xy
      · -- inner sum counts `z' ≠ z` with `z' ∈ Z S xy`, i.e. `(erase z).card - 1`
        have hfilt2 : ((univ : Finset (Fin n)).erase z).filter
            (fun w => w ∈ Z S xy) = (Z S xy).erase z := by
          ext w
          simp only [mem_filter, mem_erase]
          constructor
          · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1, Finset.mem_univ w⟩, h2⟩
        -- Step 1: replace the pair-subset indicator by a plain membership indicator.
        have hstep1 : (∑ z' ∈ (univ : Finset (Fin n)).erase z,
            if ({z, z'} : Finset (Fin n)) ⊆ Z S xy then (1 : ℕ) else 0) =
            ∑ z' ∈ (univ : Finset (Fin n)).erase z,
              if z' ∈ Z S xy then (1 : ℕ) else 0 := by
          refine Finset.sum_congr rfl (fun z' _ => ?_)
          by_cases hz' : z' ∈ Z S xy
          · have hsub : ({z, z'} : Finset (Fin n)) ⊆ Z S xy := by
              rw [pair_subset]; exact ⟨hz, hz'⟩
            rw [ite_eq_left hsub, ite_eq_left hz']
          · have hns : ¬({z, z'} : Finset (Fin n)) ⊆ Z S xy := by
              intro h; exact hz' ((pair_subset.mp h).2)
            rw [ite_eq_right hns, ite_eq_right hz']
        -- Step 2: the membership indicator sums to the filtered card.
        have hstep2 : (∑ z' ∈ (univ : Finset (Fin n)).erase z,
            if z' ∈ Z S xy then (1 : ℕ) else 0) =
            (((univ : Finset (Fin n)).erase z).filter
              (fun w => w ∈ Z S xy)).card :=
          indicator_sum_eq_card_filter _ _
        -- Step 3: the filtered erase equals `(Z S xy).erase z`.
        have hstep3 : (((univ : Finset (Fin n)).erase z).filter
            (fun w => w ∈ Z S xy)).card = ((Z S xy).erase z).card := by rw [hfilt2]
        -- Step 4: erase-card identity.
        have hstep4 : ((Z S xy).erase z).card = (Z S xy).card - 1 :=
          Finset.card_erase_of_mem hz
        -- Chain the steps together; final step rewrites the goal's `ite` using `hz`.
        calc (∑ z' ∈ (univ : Finset (Fin n)).erase z,
            if ({z, z'} : Finset (Fin n)) ⊆ Z S xy then (1 : ℕ) else 0)
          _ = ∑ z' ∈ (univ : Finset (Fin n)).erase z,
              if z' ∈ Z S xy then (1 : ℕ) else 0 := hstep1
          _ = (((univ : Finset (Fin n)).erase z).filter
              (fun w => w ∈ Z S xy)).card := hstep2
          _ = ((Z S xy).erase z).card := hstep3
          _ = (Z S xy).card - 1 := hstep4
          _ = if z ∈ Z S xy then (Z S xy).card - 1 else 0 := by
              rw [ite_eq_left hz]
      · -- `z ∉ Z S xy`: inner sum is 0 (every term needs `z ∈ Z S xy`)
        have hzero : (∑ z' ∈ (univ : Finset (Fin n)).erase z,
            if ({z, z'} : Finset (Fin n)) ⊆ Z S xy then (1 : ℕ) else 0) = 0 := by
          refine Finset.sum_eq_zero (fun z' _ => ?_)
          have hns : ¬({z, z'} : Finset (Fin n)) ⊆ Z S xy := by
            intro hsub; exact hz (hsub (Finset.mem_insert.mpr (Or.inl rfl)))
          rw [ite_eq_right hns]
        rw [ite_eq_right hz, hzero]

/-- **Lemma D (squeeze, inequality).** For every natural number `d`: `3 * d ≤ C(d, 2) + 6`.
Same shape as Stage 2's `two_le_mul_add_three`. -/
theorem three_mul_le_choose_two_add_six : ∀ d : ℕ, 3 * d ≤ d.choose 2 + 6 := by
  intro d
  have key : ∀ m : ℕ, 3 * (4 + m) ≤ (4 + m).choose 2 + 6 := by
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
  · have h3 : d ≤ 3 := by omega
    interval_cases d <;> decide

/-- **Lemma D (squeeze, exact case).** If `d ≤ 4` and `3 * d = C(d, 2) + 6` then
`d = 3 ∨ d = 4`. Input for Stage 4's squeeze. -/
theorem eq_cases_of_le_four (d : ℕ) (hd : d ≤ 4)
    (heq : 3 * d = d.choose 2 + 6) : d = 3 ∨ d = 4 := by
  revert heq
  interval_cases d <;> decide

end BoxCube
