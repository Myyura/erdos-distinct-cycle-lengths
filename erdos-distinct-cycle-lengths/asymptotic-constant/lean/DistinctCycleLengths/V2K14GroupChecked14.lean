module
public import DistinctCycleLengths.V2K14GroupRows224
public import DistinctCycleLengths.V2K14GroupRows225
public import DistinctCycleLengths.V2K14GroupRows226
public import DistinctCycleLengths.V2K14GroupRows227
public import DistinctCycleLengths.V2K14GroupRows228
public import DistinctCycleLengths.V2K14GroupRows229
public import DistinctCycleLengths.V2K14GroupRows230
public import DistinctCycleLengths.V2K14GroupRows231
public import DistinctCycleLengths.V2K14GroupRows232
public import DistinctCycleLengths.V2K14GroupRows233
public import DistinctCycleLengths.V2K14GroupRows234
public import DistinctCycleLengths.V2K14GroupRows235
public import DistinctCycleLengths.V2K14GroupRows236
public import DistinctCycleLengths.V2K14GroupRows237
public import DistinctCycleLengths.V2K14GroupRows238
public import DistinctCycleLengths.V2K14GroupRows239

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

theorem V2K14GroupChecked14_covered : ∀ r ∈ V2K14MovingAffine14.rows, RowHistogram r := by
  unfold V2K14MovingAffine14.rows
  apply rows_append _ V2K14GroupRows239_covered
  apply rows_append _ V2K14GroupRows238_covered
  apply rows_append _ V2K14GroupRows237_covered
  apply rows_append _ V2K14GroupRows236_covered
  apply rows_append _ V2K14GroupRows235_covered
  apply rows_append _ V2K14GroupRows234_covered
  apply rows_append _ V2K14GroupRows233_covered
  apply rows_append _ V2K14GroupRows232_covered
  apply rows_append _ V2K14GroupRows231_covered
  apply rows_append _ V2K14GroupRows230_covered
  apply rows_append _ V2K14GroupRows229_covered
  apply rows_append _ V2K14GroupRows228_covered
  apply rows_append _ V2K14GroupRows227_covered
  apply rows_append _ V2K14GroupRows226_covered
  apply rows_append _ V2K14GroupRows225_covered
  exact V2K14GroupRows224_covered

end DistinctCycleLengths.V2K14Moving.GroupChecks
