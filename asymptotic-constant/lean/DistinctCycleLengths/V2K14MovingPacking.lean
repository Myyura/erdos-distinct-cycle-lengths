module
public import DistinctCycleLengths.V2K14MovingAffine
public import DistinctCycleLengths.V2K14TetraPacking
public import DistinctCycleLengths.V2K14FixedSpectrum
public import DistinctCycleLengths.MetricFamilyOperations

/-! The whole moving layer of Appendix A. The exhaustive histogram of
the affine non-tetrahedral graphs is a separate finite calculation. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving
open V2K14Fixed Finset MeasureTheory MetricFamily
open scoped Classical ENNReal
noncomputable section

abbrev packing := (family rows).join V2K14.Tetra.packing

theorem packing_admissible : packing.Admissible := by
  intro i
  cases i with
  | inl i => exact admissible i
  | inr k => exact V2K14.Tetra.packing_admissible k

theorem affine_cycle_measure : (family rows).cycleMeasure =
    ∑ i : Fin rows.length, ∑ s ∈ Mesh.cycles rows[i].graph, rows[i].band s := by
  unfold cycleMeasure
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl (fun s _ => rows[i].cycle_law s)

theorem packing_cycle_measure : packing.cycleMeasure =
    (∑ i : Fin rows.length, ∑ s ∈ Mesh.cycles rows[i].graph, rows[i].band s) +
    (∑ i : Fin V2K14.Tetra.rows.length, ∑ k : Fin 7,
      V2K14.Mixture.band V2K14.Tetra.rows[i].mass V2K14.Tetra.rows[i].lo[k] V2K14.Tetra.rows[i].hi[k]) := by
  rw [packing,(join_budgets ..).2.2, affine_cycle_measure, V2K14.Tetra.packing_cycle_measure]

private theorem sum_rat {α : Type} (rs : List α) (f : α → ℚ) :
    (∑ i : Fin rs.length, (f rs[i]:ℝ)) = ((rs.map f).sum : ℚ) := by
  push_cast
  rw [← Fin.sum_ofFn]
  apply congrArg List.sum
  rw [List.map_map]
  exact List.ofFn_getElem_eq_map rs (Rat.cast ∘ f)

private theorem tetra_rank :
    V2K14.Tetra.packing.integratedRank = 2012633284040854474383/20000000000000000000000 := by
  rw [V2K14.Tetra.packing_rank, ← mul_sum, sum_rat V2K14.Tetra.rows V2K14.Tetra.Row.mass]
  have h : (V2K14.Tetra.rows.map V2K14.Tetra.Row.mass).sum =
      2012633284040854474383/60000000000000000000000 := by decide +kernel
  rw [h]
  norm_num

private theorem tetra_cost :
    V2K14.Tetra.packing.integratedCost = 223731450327593604218648061183/1600000000000000000000000000000 := by
  rw [V2K14.Tetra.packing_cost, ← mul_sum, sum_rat V2K14.Tetra.rows V2K14.Tetra.Row.prescribedCost]
  have h : (V2K14.Tetra.rows.map V2K14.Tetra.Row.prescribedCost).sum =
      (223731450327593604218648061183/1600000000000000000000000000000)/(33323/16000000) := by decide +kernel
  rw [h]
  norm_num [V2K14.tick]

theorem packing_rank : packing.integratedRank = 18554719768644190562849/25000000000000000000000 := by
  rw [packing,(join_budgets ..).1, integrated_rank,tetra_rank]
  norm_num

theorem packing_cost : packing.integratedCost = 696890264495936827456615988513/640000000000000000000000000000 := by
  rw [packing,(join_budgets ..).2.1, integrated_cost,tetra_cost]
  norm_num

end
end DistinctCycleLengths.V2K14Moving
