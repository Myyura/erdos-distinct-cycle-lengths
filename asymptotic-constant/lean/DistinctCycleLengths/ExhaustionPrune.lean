module

public import DistinctCycleLengths.ExhaustionFamily

/-! Discarding negative-profit metric samples type by type is a Borel
restriction. Its effect on profit, rank, length and cycle capacity is exact. -/
@[expose] public section
namespace DistinctCycleLengths.Exhaustion.Family
open Finset MeasureTheory MetricFamily Mesh
open scoped Classical BigOperators ENNReal
noncomputable section
variable (F : Family)
def affordableSet (i : Fin F.size) : Set (Fin (F.model.edges i) → ℝ) := {w | lengthOn univ w ≤ 2*(F.blockRank i:ℝ)}
theorem affordable_measurable (i) : MeasurableSet (affordableSet F i) :=
  measurableSet_le (measurable_lengthOn _) measurable_const

def prunedModel : MetricFamily (Fin F.size) :=
  { F.model with law := fun i => (F.model.law i).restrict (affordableSet F i) }

def prune : Family where
  size := F.size
  model := prunedModel F
  adm := by
    intro i
    let := (F.adm i).1
    exact ⟨by change IsFiniteMeasure ((F.model.law i).restrict _); infer_instance,(F.adm i).2.1,
      ae_mono Measure.restrict_le_self (F.adm i).2.2.1,(F.adm i).2.2.2.integrableOn⟩

theorem prune_affordable : F.prune.Affordable := fun i => ae_restrict_mem (F.affordable_measurable i)
theorem prune_blocks (h : F.Blocks) : F.prune.Blocks := h

theorem prune_spec : F.prune.cycles ≤ F.cycles ∧ F.prune.rank≤F.rank ∧ F.prune.cost≤F.cost ∧ F.profit≤F.prune.profit := by
  have costNonneg (i) : 0 ≤ᵐ[F.model.law i] lengthOn univ := (F.adm i).2.2.1.mono
    (fun _ pos => sum_nonneg fun e _ => (pos e).le)
  have ip (i) : Integrable (fun w => 2*(F.blockRank i:ℝ)-lengthOn univ w) (F.model.law i) := by
    let := (F.adm i).1
    exact (integrable_const _).sub (F.adm i).2.2.2
  refine ⟨?_,?_,?_,?_⟩
  · apply sum_le_sum; intro i _
    apply sum_le_sum; intro s _
    exact Measure.map_mono Measure.restrict_le_self (measurable_lengthOn s)
  · apply sum_le_sum; intro i _
    let := (F.adm i).1
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    change ((F.model.law i).restrict _).real Set.univ ≤ _
    rw [measureReal_restrict_apply_univ]
    exact measureReal_mono (Set.subset_univ _) (by simp)
  · apply sum_le_sum; intro i _
    exact integral_mono_measure Measure.restrict_le_self (costNonneg i) (F.adm i).2.2.2
  · have gain (i) : ∫ w, 2*(F.blockRank i:ℝ)-lengthOn univ w ∂F.model.law i ≤
        ∫ w in affordableSet F i, 2*(F.blockRank i:ℝ)-lengthOn univ w ∂F.model.law i := by
      let S := affordableSet F i
      have bad : (∫ w in Sᶜ,2*(F.blockRank i:ℝ)-lengthOn univ w ∂F.model.law i) ≤ 0 := by
        apply integral_nonpos_of_ae
        filter_upwards [ae_restrict_mem (F.affordable_measurable i).compl] with w hw
        exact sub_nonpos.mpr (le_of_lt (lt_of_not_ge hw))
      have eq := integral_add_compl (F.affordable_measurable i) (ip i)
      linarith
    have scalar {m : ℕ} (μ : Measure (Fin m→ℝ)) [IsFiniteMeasure μ] (b : ℝ)
        (ci : Integrable (lengthOn univ) μ) :
        (∫ w, 2*b-lengthOn univ w ∂μ) = 2*(b*μ.real Set.univ)-(∫ w,lengthOn univ w ∂μ) := by
      rw [integral_sub (integrable_const _) ci,integral_const,smul_eq_mul]; ring
    have each (i) : 2*((F.blockRank i:ℝ)*(F.model.law i).real Set.univ)-(∫ w,lengthOn univ w ∂F.model.law i) ≤
        2*((F.blockRank i:ℝ)*(F.prune.model.law i).real Set.univ)-(∫ w,lengthOn univ w ∂F.prune.model.law i) := by
      let := (F.adm i).1; let := (F.prune.adm i).1
      rw [← scalar _ _ (F.adm i).2.2.2,← scalar _ _ (F.prune.adm i).2.2.2]
      exact gain i
    unfold profit rank cost integratedRank integratedCost
    rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_sub_distrib]
    exact sum_le_sum fun i _ => each i

end
end DistinctCycleLengths.Exhaustion.Family
