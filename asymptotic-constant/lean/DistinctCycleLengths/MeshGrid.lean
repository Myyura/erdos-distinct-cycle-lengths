module

public import DistinctCycleLengths.MeshOptimum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith

/-! A finite rational search grid and a certified approximation error for the
real optimum of the finite mesh LP. The denominator `d` is independent of
the paper's edge mesh parameter `k`. -/

public section

namespace DistinctCycleLengths.Mesh

open scoped BigOperators

/-- The finite precision grid contains a feasible point within the sum of
absolute objective coefficients divided by `d` of every feasible objective. -/
theorem exists_grid_approximation {ι : Type*} [Fintype ι] {N : ℕ}
    (ν : ι → Fin N → ℕ) (usesSlot : ∀ i, ∃ j, 0 < ν i j)
    (c : ι → ℝ) {d : ℕ} (hd : 0 < d) {y : ι → ℝ} (hy : y ∈ feasible ν) :
    ∃ u : ι → Fin (d + 1),
      (fun i => ((u i).val : ℝ) / d) ∈ feasible ν ∧
      (∑ i, c i * y i) ≤ (∑ i, c i * ((u i).val / (d : ℝ))) + (∑ i, |c i|) / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let u (i : ι) : Fin (d + 1) := ⟨⌊y i * d⌋₊, by
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_of_le
    obtain ⟨j, hj⟩ := usesSlot i
    simpa using mul_le_mul_of_nonneg_right (feasible_coord_le_one hy i hj) hd'.le⟩
  let z (i : ι) : ℝ := (u i).val / (d : ℝ)
  have hz (i : ι) : z i ≤ y i := by
    apply (div_le_iff₀ hd').mpr
    exact Nat.floor_le (mul_nonneg (hy.1 i) hd'.le)
  have err (i : ι) : y i - z i ≤ 1 / d := by
    have h := (div_le_div_iff_of_pos_right hd').mpr (Nat.lt_floor_add_one (y i * d)).le
    simpa [z, u, add_div, ne_of_gt hd', sub_le_iff_le_add', add_comm, mul_div_cancel_right₀] using h
  refine ⟨u, ⟨fun i => by positivity, fun j => ?_⟩, ?_⟩
  · exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hz i)
      (Nat.cast_nonneg (ν i j))).trans (hy.2 j)
  · change (∑ i, c i * y i) ≤ (∑ i, c i * z i) + _
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := calc
      c i * (y i - z i) ≤ |c i| * (y i - z i) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (sub_nonneg.mpr (hz i))
      _ ≤ |c i| * (1 / d) := mul_le_mul_of_nonneg_left (err i) (abs_nonneg _)
    rw [mul_sub, mul_one_div] at h
    linarith only [h]

end DistinctCycleLengths.Mesh
