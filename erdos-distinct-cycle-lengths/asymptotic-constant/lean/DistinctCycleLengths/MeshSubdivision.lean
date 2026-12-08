module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp

/-! # Fourfold refinement of the mesh

At scale `4k`, replace each edge of the k-mesh by the sum of two independent
positive geometric lengths of parameter 1/2. For output length `t ≥ 2`,
a j-edge cycle contributes the odd binomial coefficient
`(t−1).choose (2j−1)` divided by `2^t`. The odd half of a Pascal row exactly
pays for the factor four in the output weights. The unit slot stays empty.
This file proves the slot estimate and the unit-loop profit. It does not
construct the subdivisions or identify their cycle sets.
-/

public section

namespace DistinctCycleLengths.Mesh

open Finset
open scoped BigOperators

/-- The odd columns of a nontrivial Pascal row have exactly half its sum. -/
theorem odd_binomial_row (n : ℕ) :
    (∑ j ∈ range (n + 2), if Odd j then ((n + 1).choose j : ℤ) else 0) = (2 : ℤ) ^ n := by
  have hsum : (∑ j ∈ range (n + 2), ((n + 1).choose j : ℤ)) = 2 ^ (n+1) := by
    exact_mod_cast Nat.sum_range_choose (n + 1)
  have halt := Int.alternating_sum_range_choose_of_ne (Nat.succ_ne_zero n)
  have h : (2 : ℤ) * (∑ j ∈ range (n + 2), if Odd j then ((n + 1).choose j : ℤ) else 0) =
      (∑ j ∈ range (n + 2), ((n + 1).choose j : ℤ)) -
      ∑ j ∈ range (n + 2), (-1 : ℤ)^j * (n + 1).choose j := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases Nat.even_or_odd j with hj | hj
    · simp [hj.neg_one_pow, Nat.not_odd_iff_even.mpr hj]
    · simp [hj, hj.neg_one_pow, two_mul]
  rw [hsum, halt, sub_zero, pow_succ] at h
  omega

/-- At output length `n+2` the smoothed load is at most one. The input
`w j` is the load multiplying Pascal column `j`. A cycle of length `ℓ`
uses column `2ℓ−1`. -/
theorem fourfold_slot_capacity (n : ℕ) (w : ℕ → ℝ) (cap : ∀ j, w j ≤ 1) :
    (4 / (2 : ℝ) ^ (n + 2)) * (∑ j ∈ range (n + 2),
      if Odd j then w j * ((n + 1).choose j : ℝ) else 0) ≤ 1 := by
  have hsum : (∑ j ∈ range (n + 2), if Odd j then ((n + 1).choose j : ℝ) else 0) =
      (2 : ℝ) ^ n := by exact_mod_cast odd_binomial_row n
  have hbound : (∑ j ∈ range (n + 2), if Odd j then w j * ((n + 1).choose j : ℝ) else 0)
      ≤ (2 : ℝ) ^ n := by
    rw [← hsum]
    refine sum_le_sum fun j _ => ?_
    split_ifs
    · exact mul_le_of_le_one_left (Nat.cast_nonneg _) (cap j)
    · exact le_rfl
  calc
    _ ≤ (4 / (2 : ℝ) ^ (n + 2)) * 2 ^ n :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = 1 := by rw [pow_add]; field_simp; ring

theorem unit_loop_profit (k : ℝ) :
    2 / (4*k) - 1 / (4*k)^2 = 1 / (2*k) - 1 / (16*k^2) := by ring

end DistinctCycleLengths.Mesh
