module
public import DistinctCycleLengths.MetricFamilyOperations

/-! Disjoint unions of finite metric families add their cycle measures
and their integrated ranks and costs. -/
@[expose] public section
namespace DistinctCycleLengths.MetricFamily
open Finset MeasureTheory

def one {m n : ℕ} (G : Mesh.Edges m n) (μ : Measure (Fin m → ℝ)) : MetricFamily Unit where
  edges _ := m
  vertices _ := n
  graph _ := G
  law _ := μ

theorem one_gain {m n} (G : Mesh.Edges m n) (μ : Measure (Fin m → ℝ)) :
    2*(one G μ).integratedRank - (one G μ).integratedCost =
      2*((m+1-n:ℕ):ℝ)*μ.real Set.univ - ∫ x, lengthOn univ x ∂μ := by
  simp [integratedRank,integratedCost,one,mul_assoc]
  rfl

variable {I J : Type*} (F : MetricFamily I) (H : MetricFamily J)

abbrev merge := F.join H

theorem merge_admissible (hf : F.Admissible) (hh : H.Admissible) : (merge F H).Admissible := by
  rintro (a|b)
  · exact hf a
  · exact hh b

variable [Fintype I] [Fintype J]

theorem merge_rank : (merge F H).integratedRank = F.integratedRank + H.integratedRank :=
  (join_budgets F H).1

theorem merge_cost : (merge F H).integratedCost = F.integratedCost + H.integratedCost :=
  (join_budgets F H).2.1

theorem merge_cycleMeasure : (merge F H).cycleMeasure = F.cycleMeasure + H.cycleMeasure :=
  (join_budgets F H).2.2

theorem merge_gain : 2*(merge F H).integratedRank - (merge F H).integratedCost =
    (2*F.integratedRank - F.integratedCost) + (2*H.integratedRank - H.integratedCost) := by
  rw [merge_rank,merge_cost]
  ring

end DistinctCycleLengths.MetricFamily
