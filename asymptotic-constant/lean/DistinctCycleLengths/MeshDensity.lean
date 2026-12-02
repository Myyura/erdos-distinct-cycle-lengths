module

public import DistinctCycleLengths.MeshTable
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Tactic.Linarith

/-! The pointwise capacity remaining after Erlang smoothing. -/

public section

namespace DistinctCycleLengths.Mesh

open Filter
open scoped Topology BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] {N : ℕ}

/-- The capacity left by smoothing each column of unit load with the
Erlang kernel of shape twice its length; here `x = 2kt`. -/
theorem erlang_slack (ν : ι → Fin N → ℕ) {y : ι → ℝ} (hy : y ∈ feasible ν)
    {x : ℝ} (hx : 0 ≤ x) :
    2 * Real.exp (-x) * (∑ j : Fin N, slotLoad ν y j *
      (x ^ (2 * j.val + 1) / (Nat.factorial (2 * j.val + 1) : ℝ))) +
      Real.exp (-(2 * x)) ≤ 1 := by
  let term := fun j : ℕ => x ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)
  have hn (j : ℕ) : 0 ≤ term j := by dsimp [term]; positivity
  have hsum : (∑ j : Fin N, slotLoad ν y j * term j.val) ≤ Real.sinh x := by
    calc
      _ ≤ ∑ j : Fin N, term j.val := Finset.sum_le_sum fun j _ =>
        mul_le_of_le_one_left (hn _) (hy.2 j)
      _ = ∑ j ∈ Finset.range N, term j := Fin.sum_univ_eq_sum_range term N
      _ ≤ Real.sinh x := sum_le_hasSum _ (fun j _ => hn j) (Real.hasSum_sinh x)
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * Real.exp (-x) by positivity)
  have hcancel : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have hsq : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [Real.sinh_eq] at hmul
  rw [hsq]
  change 2 * Real.exp (-x) * (∑ j : Fin N, slotLoad ν y j * term j.val) + _ ≤ 1
  nlinarith only [hmul, hcancel]


end
end DistinctCycleLengths.Mesh
