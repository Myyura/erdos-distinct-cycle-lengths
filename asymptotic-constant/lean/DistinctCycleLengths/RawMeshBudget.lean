module
public import DistinctCycleLengths.NumericalTheorem

/-! The integrated rank and length of every feasible mesh family obey the
sharp packing constraint, including families with zero total weight. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh
open Finset
open scoped Classical

noncomputable def meshRank {k : ℕ} (y : MeshBlock k → ℝ) := (∑ b, y b*(blockRank b:ℝ))/(k:ℝ)
noncomputable def meshCost {k : ℕ} (y : MeshBlock k → ℝ) := (∑ b, y b*(blockEdges b:ℝ))/(k:ℝ)^2

theorem mesh_budget {k : ℕ} (y : MeshBlock k → ℝ) (hy : y ∈ feasible multiplicity) :
    (meshRank y)^2 ≤ sharpCoefficient^2 * meshCost y := by
  have r0 : 0 ≤ ∑ b, y b*(blockRank b:ℝ) := sum_nonneg fun b _ => mul_nonneg (hy.1 b) (Nat.cast_nonneg _)
  have m0 : 0 ≤ ∑ b, y b*(blockEdges b:ℝ) := sum_nonneg fun b _ => mul_nonneg (hy.1 b) (Nat.cast_nonneg _)
  have h := pow_le_pow_left₀ r0 (raw_mesh_rank_bound PackingGeom.packingCriterion y hy) 2
  rw [mul_pow,Real.sq_sqrt m0] at h
  unfold meshRank meshCost
  rw [div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

theorem mesh_profit {k : ℕ} (y : MeshBlock k → ℝ) :
    objective blockRank blockEdges k y = 2*meshRank y - meshCost y := by
  unfold objective meshRank meshCost
  simp only [mul_sum,sum_div,← sum_sub_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

end DistinctCycleLengths.Mesh
