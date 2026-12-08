module
public import DistinctCycleLengths.V2K14AllAffineHistograms
public import DistinctCycleLengths.V2K14GraphHistogramLayer
public import DistinctCycleLengths.V2K14FixedFineCapacity

/-! The complete moving layer satisfies the capacity register on every cell.
The two lower endpoints below specify the remaining fixed-layer comparisons. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger
open MeasureTheory

theorem moving_charge : CoversPhysicalLayer V2K14Moving.packing.cycleMeasure movingCharge :=
  MovingHistogram.moving_of_histograms V2K14Moving.GroupChecks.verified_affine_histograms

theorem four_decimal_lower_of_fixed (fixed :
    CoversPhysicalLayer V2K14Fixed.fixedFamily.cycleMeasure fixedCharge) :
    (1.5752 : ℝ) < sharpCoefficient :=
  coefficient_gt_15752_of_cells fixed moving_charge

theorem proposition_7_1_of_fixed (fixed : FixedProfile.CoversFixed) :
    (target : ℝ) ≤ sharpCoefficient ^ 2 ∧ 1.575237708669818346654938 < sharpCoefficient :=
  FixedProfile.proposition_7_1_of_fixed_profile fixed moving_charge

end DistinctCycleLengths.V2K14.Ledger
