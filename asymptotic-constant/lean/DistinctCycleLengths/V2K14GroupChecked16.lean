module
public import DistinctCycleLengths.V2K14GroupRows256
public import DistinctCycleLengths.V2K14GroupRows257
public import DistinctCycleLengths.V2K14GroupRows258
public import DistinctCycleLengths.V2K14GroupRows259
public import DistinctCycleLengths.V2K14GroupRows260
public import DistinctCycleLengths.V2K14GroupRows261
public import DistinctCycleLengths.V2K14GroupRows262
public import DistinctCycleLengths.V2K14GroupRows263
public import DistinctCycleLengths.V2K14GroupRows264
public import DistinctCycleLengths.V2K14GroupRows265
public import DistinctCycleLengths.V2K14GroupRows266
public import DistinctCycleLengths.V2K14GroupRows267
public import DistinctCycleLengths.V2K14GroupRows268
public import DistinctCycleLengths.V2K14GroupRows269
public import DistinctCycleLengths.V2K14GroupRows270
public import DistinctCycleLengths.V2K14GroupRows271

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

theorem V2K14GroupChecked16_covered : ∀ r ∈ V2K14MovingAffine16.rows, RowHistogram r := by
  unfold V2K14MovingAffine16.rows
  apply rows_append _ V2K14GroupRows271_covered
  apply rows_append _ V2K14GroupRows270_covered
  apply rows_append _ V2K14GroupRows269_covered
  apply rows_append _ V2K14GroupRows268_covered
  apply rows_append _ V2K14GroupRows267_covered
  apply rows_append _ V2K14GroupRows266_covered
  apply rows_append _ V2K14GroupRows265_covered
  apply rows_append _ V2K14GroupRows264_covered
  apply rows_append _ V2K14GroupRows263_covered
  apply rows_append _ V2K14GroupRows262_covered
  apply rows_append _ V2K14GroupRows261_covered
  apply rows_append _ V2K14GroupRows260_covered
  apply rows_append _ V2K14GroupRows259_covered
  apply rows_append _ V2K14GroupRows258_covered
  apply rows_append _ V2K14GroupRows257_covered
  exact V2K14GroupRows256_covered

end DistinctCycleLengths.V2K14Moving.GroupChecks
