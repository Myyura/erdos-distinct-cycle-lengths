module
public import DistinctCycleLengths.V2K14MovingCompletionData
public import DistinctCycleLengths.V2K14FixedFineMeasures

/-! A second packing uses the moving graph laws alone. Its remaining
capacity is filled on the cell grid, with exact credit, demand and supply.
The mathematical statement requires only the capacity bound on those laws. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingCompletion
open MeasureTheory CurrentResidual V2Completion FixedProfile
open scoped ENNReal
set_option maxRecDepth 16000

private theorem local_piece (layer : CoversPhysicalLayer V2K14Moving.packing.cycleMeasure movingCharge)
    (r : CurrentResidual.Row) (hr : r ∈ rs) :
    V2K14Moving.packing.cycleMeasure.restrict (span r) + weight r ≤ volume.restrict (span r) := by
  rw [← layout] at hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  have validRow := List.all_eq_true.mp good p hp
  have cmp := local_measures p.1 p.2 validRow 0
    (V2K14Moving.packing.cycleMeasure.restrict (span p.1)) (Measure.zero_le _)
    (native_moving _ _ validRow layer)
  simpa only [zero_add] using cmp

theorem lower_of_moving_register (layer : CoversPhysicalLayer V2K14Moving.packing.cycleMeasure movingCharge) :
    (1.568942551587 : ℝ) < sharpCoefficient := by
  have b := budget rs valid
  let _ := b.finite
  have affordable : (totals rs).demand ≤ (totals rs).supply := by rw [numeric]; decide +kernel
  have supply : (∫⁻ t in Set.Ici 2, demandDensity t ∂remainder rs) ≤ remainder rs reservoir := by
    rw [b.demand]
    exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (by exact_mod_cast affordable) (by positivity))).trans b.supply
  have cap := capacity_from_local _ (moving_le_volume layer) rs order valid (local_piece layer)
  have profit := complete_residual V2K14Moving.packing (remainder rs)
    V2K14Moving.packing_admissible cap b.support supply
  rw [b.credit,numeric,familyProfit,V2K14Moving.packing_rank,V2K14Moving.packing_cost] at profit
  by_contra! h
  have small := pow_le_pow_left₀ coefficient_bounds.1 h 2
  norm_num [denominator,CurrentResidual.scale] at profit small
  linarith only [profit,small]

end DistinctCycleLengths.V2K14.Ledger.MovingCompletion
