module
public import DistinctCycleLengths.V2K14FixedAffine

/-! Exact cycle marginals of all 896 fixed affine laws. Each cycle uses
the same parameter on all of its edges. The equality case is recorded
as an atom so that the formula applies before testing the row slopes. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed
open Finset MeasureTheory MetricFamily
open scoped ENNReal Classical
noncomputable section

def AffineRow.band (r : AffineRow) (C : Finset (Fin r.edges)) : Measure ℝ :=
  let a := lengthOn C r.start
  let b := lengthOn C r.finish
  if a = b then ENNReal.ofReal r.weight • Measure.dirac a else V2Affine.intervalLaw r.weight a b

theorem AffineRow.cycle_law (r : AffineRow) (C : Finset (Fin r.edges)) :
    r.law.map (lengthOn C) = r.band C := by
  unfold band
  dsimp only
  split_ifs with eq
  · unfold AffineRow.law V2Affine.law
    rw [Measure.map_smul _ (measurable_lengthOn _).aemeasurable, Measure.map_map (measurable_lengthOn _) (V2Affine.measurable_metric _ _)]
    have const : lengthOn C ∘ V2Affine.metric r.start r.finish = fun _ => lengthOn C r.start := by
      funext z
      simp [V2Affine.length_metric,V2Affine.affine,eq]
    rw [const,Measure.map_const]
    simp [V2Affine.unitLaw,Real.volume_Ioo]
  · exact V2Affine.cycle_marginal r.weight r.start r.finish C eq

theorem affine_cycle_measure :
    (family affineRows).cycleMeasure =
      ∑ i : Fin affineRows.length, ∑ C ∈ Mesh.cycles affineRows[i].graph, affineRows[i].band C := by
  unfold MetricFamily.cycleMeasure
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl fun C _ => affineRows[i].cycle_law C

end
end DistinctCycleLengths.V2K14Fixed
