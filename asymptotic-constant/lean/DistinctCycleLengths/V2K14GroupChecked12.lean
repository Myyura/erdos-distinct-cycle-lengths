module
public import DistinctCycleLengths.V2K14GroupRows192
public import DistinctCycleLengths.V2K14GroupRows193
public import DistinctCycleLengths.V2K14GroupRows194
public import DistinctCycleLengths.V2K14GroupRows195
public import DistinctCycleLengths.V2K14GroupRows196
public import DistinctCycleLengths.V2K14GroupRows197
public import DistinctCycleLengths.V2K14GroupRows198
public import DistinctCycleLengths.V2K14GroupRows199
public import DistinctCycleLengths.V2K14GroupRows200
public import DistinctCycleLengths.V2K14GroupRows201
public import DistinctCycleLengths.V2K14GroupRows202
public import DistinctCycleLengths.V2K14GroupRows203
public import DistinctCycleLengths.V2K14GroupRows204
public import DistinctCycleLengths.V2K14GroupRows205
public import DistinctCycleLengths.V2K14GroupRows206
public import DistinctCycleLengths.V2K14GroupRows207

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

theorem V2K14GroupChecked12_covered : ∀ r ∈ V2K14MovingAffine12.rows, RowHistogram r := by
  unfold V2K14MovingAffine12.rows
  apply rows_append _ V2K14GroupRows207_covered
  apply rows_append _ V2K14GroupRows206_covered
  apply rows_append _ V2K14GroupRows205_covered
  apply rows_append _ V2K14GroupRows204_covered
  apply rows_append _ V2K14GroupRows203_covered
  apply rows_append _ V2K14GroupRows202_covered
  apply rows_append _ V2K14GroupRows201_covered
  apply rows_append _ V2K14GroupRows200_covered
  apply rows_append _ V2K14GroupRows199_covered
  apply rows_append _ V2K14GroupRows198_covered
  apply rows_append _ V2K14GroupRows197_covered
  apply rows_append _ V2K14GroupRows196_covered
  apply rows_append _ V2K14GroupRows195_covered
  apply rows_append _ V2K14GroupRows194_covered
  apply rows_append _ V2K14GroupRows193_covered
  exact V2K14GroupRows192_covered

end DistinctCycleLengths.V2K14Moving.GroupChecks
