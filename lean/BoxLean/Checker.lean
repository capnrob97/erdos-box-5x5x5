import Mathlib
import BoxLean.Defs

/-!
# A computable Bool version of `HasBox`, its completeness proof, and the bridge to proofs

`HasBox` is a `Prop`-level existential with no `Decidable` instance (probes K2/K3 showed
instance synthesis fails on the unfolded statement), so plain `decide` cannot run on it.
Following the project plan, this file provides:

* `hasBoxBool` — a Bool checker that enumerates all strict pairs `(x₁, x₂)`, `(y₁, y₂)`,
  `(z₁, z₂)` with entries from `Fin n`; for each candidate triple it tests the 8 corners
  through membership in `S`;
* `hasBoxBool_complete` — completeness: if a box exists (witnessed by six coordinates),
  then the checker returns `true`. This is exactly what is needed to derive
  `¬ HasBox S` from an evaluation `hasBoxCube S = false` (contraposition);
* `not_hasBox_of_hasBoxBool_eq_false` — the bridge lemma used in the concrete proofs.

The enumeration uses `List.product`/`List.filter`, so completeness reduces to list
membership facts plus Mathlib's `List.any_eq_true`; there is no hand-rolled recursion
to reason about.
-/

namespace BoxCube

/-- The list of strict pairs `(a, b)` with `a < b`, both drawn from `l : List (Fin n)`. -/
def strictPairs {n : ℕ} (l : List (Fin n)) : List (Fin n × Fin n) :=
  (l.product l).filter fun p => decide (p.1 < p.2)

/-- `true` iff some choice of strict pairs `(x₁,x₂)`, `(y₁,y₂)`, `(z₁,z₂)` has all 8
corner cells filled in `S`. -/
def hasBoxBool {n : ℕ} (S : Cube n) : Bool :=
  let P := strictPairs (List.finRange n)
  ((P.product P).product P).any fun t =>
    let (x1, x2) := t.1.1
    let (y1, y2) := t.1.2
    let (z1, z2) := t.2
    decide ((x1, y1, z1) ∈ S ∧ (x1, y1, z2) ∈ S ∧ (x1, y2, z1) ∈ S ∧ (x1, y2, z2) ∈ S ∧
      (x2, y1, z1) ∈ S ∧ (x2, y1, z2) ∈ S ∧ (x2, y2, z1) ∈ S ∧ (x2, y2, z2) ∈ S)

/-- The Bool checker applied to a cube: tests all candidate boxes through membership in `S`. -/
def hasBoxCube {n : ℕ} (S : Cube n) : Bool := hasBoxBool S

/-! ### Completeness of the checker -/

section Complete

variable {n : ℕ} {S : Cube n}

/-- A strict pair built from `x₁ < x₂` belongs to `strictPairs (List.finRange n)`. -/
private theorem mem_strictPairs {n : ℕ} {x1 x2 : Fin n} (h : x1 < x2) :
    (x1, x2) ∈ strictPairs (List.finRange n) := by
  refine List.mem_filter.mpr ⟨?_, decide_eq_true_iff.mpr h⟩
  exact List.mem_product.mpr ⟨List.mem_finRange x1, List.mem_finRange x2⟩

/-- Completeness: if a box exists with corners filled in `S`, the checker returns `true`.
The witnesses place each strict pair in the enumerated list; then `any_eq_true` extracts
the successful candidate. -/
theorem hasBoxBool_complete (x1 x2 y1 y2 z1 z2 : Fin n)
    (hxx : x1 < x2) (hyy : y1 < y2) (hzz : z1 < z2)
    (hc11 : (x1, y1, z1) ∈ S)
    (hc12 : (x1, y1, z2) ∈ S)
    (hc21 : (x1, y2, z1) ∈ S)
    (hc22 : (x1, y2, z2) ∈ S)
    (hc31 : (x2, y1, z1) ∈ S)
    (hc32 : (x2, y1, z2) ∈ S)
    (hc41 : (x2, y2, z1) ∈ S)
    (hc42 : (x2, y2, z2) ∈ S) :
    hasBoxBool S = true := by
  have hx : (x1, x2) ∈ strictPairs (List.finRange n) := mem_strictPairs hxx
  have hy : (y1, y2) ∈ strictPairs (List.finRange n) := mem_strictPairs hyy
  have hz : (z1, z2) ∈ strictPairs (List.finRange n) := mem_strictPairs hzz
  refine List.any_eq_true.mpr ⟨(((x1, x2), (y1, y2)), (z1, z2)), ?_, ?_⟩
  · exact List.mem_product.mpr ⟨List.mem_product.mpr ⟨hx, hy⟩, hz⟩
  · -- The `decide` in the goal reduces on the concrete witness; supply the conjunction.
    exact decide_eq_true_iff.mpr ⟨hc11, hc12, hc21, hc22, hc31, hc32, hc41, hc42⟩

end Complete

/-! ### Bridge to proofs -/

/-- If the checker says `false`, no box exists: contraposition of completeness. -/
theorem not_hasBox_of_hasBoxBool_eq_false {n : ℕ} {S : Cube n}
    (h : hasBoxCube S = false) : ¬ HasBox S := by
  intro ⟨x1, x2, y1, y2, z1, z2, hxx, hyy, hzz, hc11, hc12, hc21, hc22, hc31, hc32, hc41, hc42⟩
  have := hasBoxBool_complete x1 x2 y1 y2 z1 z2 hxx hyy hzz
    hc11 hc12 hc21 hc22 hc31 hc32 hc41 hc42
  unfold hasBoxCube at h
  rw [h] at this
  exact Bool.noConfusion this

end BoxCube
