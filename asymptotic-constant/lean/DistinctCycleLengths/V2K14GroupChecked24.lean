module
public import DistinctCycleLengths.V2K14GroupRows384
public import DistinctCycleLengths.V2K14GroupRows385
public import DistinctCycleLengths.V2K14GroupRows386
public import DistinctCycleLengths.V2K14GroupRows387
public import DistinctCycleLengths.V2K14GroupRows388

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

theorem V2K14GroupChecked24_covered : ∀ r ∈ V2K14MovingAffine24.rows, RowHistogram r := by
  unfold V2K14MovingAffine24.rows
  apply rows_append _ V2K14GroupRows388_covered
  apply rows_append _ V2K14GroupRows387_covered
  apply rows_append _ V2K14GroupRows386_covered
  apply rows_append _ V2K14GroupRows385_covered
  exact V2K14GroupRows384_covered

end DistinctCycleLengths.V2K14Moving.GroupChecks
