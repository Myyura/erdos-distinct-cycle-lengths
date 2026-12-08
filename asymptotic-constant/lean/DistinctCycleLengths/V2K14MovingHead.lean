module
public import DistinctCycleLengths.V2K14MovingGirth
public import DistinctCycleLengths.V2K14MovingPacking
public import DistinctCycleLengths.V2K14TetraReservoir

/-! The short reservoir is untouched by all 3,150 moving graph laws. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving
open MetricFamily MeasureTheory

theorem reservoir_zero :
    packing.cycleMeasure (Set.Ioo (4/3) (4/3+1/100)) = 0 := by
  have addOn (μ ν : Measure ℝ) (A : Set ℝ) (h : μ A=0) (k : ν A=0) : (μ+ν) A=0 := by
    rw [Measure.add_apply,h,k,add_zero]
  rw [packing,(join_budgets ..).2.2]
  exact addOn _ _ _ affine_reservoir_zero V2K14.Tetra.reservoir_zero

end DistinctCycleLengths.V2K14Moving
