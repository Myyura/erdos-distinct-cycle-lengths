module
public import DistinctCycleLengths.V2K14GroupRows176
public import DistinctCycleLengths.V2K14GroupRows177
public import DistinctCycleLengths.V2K14GroupRows178
public import DistinctCycleLengths.V2K14GroupRows179
public import DistinctCycleLengths.V2K14GroupRows180
public import DistinctCycleLengths.V2K14GroupRows181
public import DistinctCycleLengths.V2K14GroupRows182
public import DistinctCycleLengths.V2K14GroupRows183
public import DistinctCycleLengths.V2K14GroupRows184
public import DistinctCycleLengths.V2K14GroupRows185
public import DistinctCycleLengths.V2K14GroupRows186
public import DistinctCycleLengths.V2K14GroupRows187
public import DistinctCycleLengths.V2K14GroupRows188
public import DistinctCycleLengths.V2K14GroupRows189
public import DistinctCycleLengths.V2K14GroupRows190
public import DistinctCycleLengths.V2K14GroupRows191

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

theorem V2K14GroupChecked11_covered : ∀ r ∈ V2K14MovingAffine11.rows, RowHistogram r := by
  unfold V2K14MovingAffine11.rows
  apply rows_append _ V2K14GroupRows191_covered
  apply rows_append _ V2K14GroupRows190_covered
  apply rows_append _ V2K14GroupRows189_covered
  apply rows_append _ V2K14GroupRows188_covered
  apply rows_append _ V2K14GroupRows187_covered
  apply rows_append _ V2K14GroupRows186_covered
  apply rows_append _ V2K14GroupRows185_covered
  apply rows_append _ V2K14GroupRows184_covered
  apply rows_append _ V2K14GroupRows183_covered
  apply rows_append _ V2K14GroupRows182_covered
  apply rows_append _ V2K14GroupRows181_covered
  apply rows_append _ V2K14GroupRows180_covered
  apply rows_append _ V2K14GroupRows179_covered
  apply rows_append _ V2K14GroupRows178_covered
  apply rows_append _ V2K14GroupRows177_covered
  exact V2K14GroupRows176_covered

end DistinctCycleLengths.V2K14Moving.GroupChecks
