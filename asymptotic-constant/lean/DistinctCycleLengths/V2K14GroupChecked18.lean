module
public import DistinctCycleLengths.V2K14GroupRows288
public import DistinctCycleLengths.V2K14GroupRows289
public import DistinctCycleLengths.V2K14GroupRows290
public import DistinctCycleLengths.V2K14GroupRows291
public import DistinctCycleLengths.V2K14GroupRows292
public import DistinctCycleLengths.V2K14GroupRows293
public import DistinctCycleLengths.V2K14GroupRows294
public import DistinctCycleLengths.V2K14GroupRows295
public import DistinctCycleLengths.V2K14GroupRows296
public import DistinctCycleLengths.V2K14GroupRows297
public import DistinctCycleLengths.V2K14GroupRows298
public import DistinctCycleLengths.V2K14GroupRows299
public import DistinctCycleLengths.V2K14GroupRows300
public import DistinctCycleLengths.V2K14GroupRows301
public import DistinctCycleLengths.V2K14GroupRows302
public import DistinctCycleLengths.V2K14GroupRows303

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

theorem V2K14GroupChecked18_covered : ∀ r ∈ V2K14MovingAffine18.rows, RowHistogram r := by
  unfold V2K14MovingAffine18.rows
  apply rows_append _ V2K14GroupRows303_covered
  apply rows_append _ V2K14GroupRows302_covered
  apply rows_append _ V2K14GroupRows301_covered
  apply rows_append _ V2K14GroupRows300_covered
  apply rows_append _ V2K14GroupRows299_covered
  apply rows_append _ V2K14GroupRows298_covered
  apply rows_append _ V2K14GroupRows297_covered
  apply rows_append _ V2K14GroupRows296_covered
  apply rows_append _ V2K14GroupRows295_covered
  apply rows_append _ V2K14GroupRows294_covered
  apply rows_append _ V2K14GroupRows293_covered
  apply rows_append _ V2K14GroupRows292_covered
  apply rows_append _ V2K14GroupRows291_covered
  apply rows_append _ V2K14GroupRows290_covered
  apply rows_append _ V2K14GroupRows289_covered
  exact V2K14GroupRows288_covered

end DistinctCycleLengths.V2K14Moving.GroupChecks
