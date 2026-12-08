module
public import DistinctCycleLengths.V2K14GroupRows320
public import DistinctCycleLengths.V2K14GroupRows321
public import DistinctCycleLengths.V2K14GroupRows322
public import DistinctCycleLengths.V2K14GroupRows323
public import DistinctCycleLengths.V2K14GroupRows324
public import DistinctCycleLengths.V2K14GroupRows325
public import DistinctCycleLengths.V2K14GroupRows326
public import DistinctCycleLengths.V2K14GroupRows327
public import DistinctCycleLengths.V2K14GroupRows328
public import DistinctCycleLengths.V2K14GroupRows329
public import DistinctCycleLengths.V2K14GroupRows330
public import DistinctCycleLengths.V2K14GroupRows331
public import DistinctCycleLengths.V2K14GroupRows332
public import DistinctCycleLengths.V2K14GroupRows333
public import DistinctCycleLengths.V2K14GroupRows334
public import DistinctCycleLengths.V2K14GroupRows335

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

theorem V2K14GroupChecked20_covered : ∀ r ∈ V2K14MovingAffine20.rows, RowHistogram r := by
  unfold V2K14MovingAffine20.rows
  apply rows_append _ V2K14GroupRows335_covered
  apply rows_append _ V2K14GroupRows334_covered
  apply rows_append _ V2K14GroupRows333_covered
  apply rows_append _ V2K14GroupRows332_covered
  apply rows_append _ V2K14GroupRows331_covered
  apply rows_append _ V2K14GroupRows330_covered
  apply rows_append _ V2K14GroupRows329_covered
  apply rows_append _ V2K14GroupRows328_covered
  apply rows_append _ V2K14GroupRows327_covered
  apply rows_append _ V2K14GroupRows326_covered
  apply rows_append _ V2K14GroupRows325_covered
  apply rows_append _ V2K14GroupRows324_covered
  apply rows_append _ V2K14GroupRows323_covered
  apply rows_append _ V2K14GroupRows322_covered
  apply rows_append _ V2K14GroupRows321_covered
  exact V2K14GroupRows320_covered

end DistinctCycleLengths.V2K14Moving.GroupChecks
