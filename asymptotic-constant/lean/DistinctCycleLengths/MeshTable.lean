module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

/-! Finite rows of the cycle-length mesh LP. Column `j` counts cycles of length `j+1`. -/

@[expose] public section

namespace DistinctCycleLengths.Mesh

open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] {N : ℕ}

/-- Each length has unit capacity, counting all cycles at that length. -/
def slotLoad (ν : ι → Fin N → ℕ) (y : ι → ℝ) (j : Fin N) : ℝ :=
  ∑ i, (ν i j : ℝ) * y i

def feasible (ν : ι → Fin N → ℕ) : Set (ι → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ ∀ j, slotLoad ν y j ≤ 1}

def objective (rank edges : ι → ℕ) (k : ℝ) (y : ι → ℝ) : ℝ :=
  ∑ i, (2 * (rank i : ℝ) / k - (edges i : ℝ) / k ^ 2) * y i


end
end DistinctCycleLengths.Mesh
