import Mathlib

/-!
# Erdős box problem: definitions (FROZEN — do not edit)

Written by Claude for Rob Foster. `Check.lean` restates the results in terms of these
definitions, so the proofs are about exactly these notions.
-/

namespace BoxCube

/-- The filled cells of an n × n × n cube, as triples (x, y, z). -/
abbrev Cube (n : ℕ) := Finset (Fin n × Fin n × Fin n)

/-- A box: two different x values, two different y values and two different z values,
with all 8 corner cells filled. -/
def HasBox {n : ℕ} (S : Cube n) : Prop :=
  ∃ x₁ x₂ y₁ y₂ z₁ z₂ : Fin n, x₁ < x₂ ∧ y₁ < y₂ ∧ z₁ < z₂ ∧
    (x₁, y₁, z₁) ∈ S ∧ (x₁, y₁, z₂) ∈ S ∧ (x₁, y₂, z₁) ∈ S ∧ (x₁, y₂, z₂) ∈ S ∧
    (x₂, y₁, z₁) ∈ S ∧ (x₂, y₁, z₂) ∈ S ∧ (x₂, y₂, z₁) ∈ S ∧ (x₂, y₂, z₂) ∈ S

/-- The sizes of box-free n × n × n cubes. The answer to the box problem for size n
is the largest number in this set. -/
def BoxFreeSizes (n : ℕ) : Set ℕ :=
  {k | ∃ S : Cube n, ¬ HasBox S ∧ S.card = k}

/-- The filled cells of an n × n grid, as pairs (row, column). -/
abbrev Grid (n : ℕ) := Finset (Fin n × Fin n)

/-- A rectangle: two different rows and two different columns whose 4 crossing cells
are all filled. -/
def HasRect {n : ℕ} (G : Grid n) : Prop :=
  ∃ r₁ r₂ c₁ c₂ : Fin n, r₁ < r₂ ∧ c₁ < c₂ ∧
    (r₁, c₁) ∈ G ∧ (r₁, c₂) ∈ G ∧ (r₂, c₁) ∈ G ∧ (r₂, c₂) ∈ G

end BoxCube
