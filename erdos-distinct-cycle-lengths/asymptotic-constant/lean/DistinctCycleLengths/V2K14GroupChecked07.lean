module
public import DistinctCycleLengths.V2K14GroupRows112
public import DistinctCycleLengths.V2K14GroupRows113
public import DistinctCycleLengths.V2K14GroupRows114
public import DistinctCycleLengths.V2K14GroupRows115
public import DistinctCycleLengths.V2K14GroupRows116
public import DistinctCycleLengths.V2K14GroupRows117
public import DistinctCycleLengths.V2K14GroupRows118
public import DistinctCycleLengths.V2K14GroupRows119
public import DistinctCycleLengths.V2K14GroupRows120
public import DistinctCycleLengths.V2K14GroupRows121
public import DistinctCycleLengths.V2K14GroupRows122
public import DistinctCycleLengths.V2K14GroupRows123
public import DistinctCycleLengths.V2K14GroupRows124
public import DistinctCycleLengths.V2K14GroupRows125
public import DistinctCycleLengths.V2K14GroupRows126
public import DistinctCycleLengths.V2K14GroupRows127

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

theorem V2K14GroupChecked07_covered : ∀ r ∈ V2K14MovingAffine07.rows, RowHistogram r := by
  unfold V2K14MovingAffine07.rows
  apply rows_append _ V2K14GroupRows127_covered
  apply rows_append _ V2K14GroupRows126_covered
  apply rows_append _ V2K14GroupRows125_covered
  apply rows_append _ V2K14GroupRows124_covered
  apply rows_append _ V2K14GroupRows123_covered
  apply rows_append _ V2K14GroupRows122_covered
  apply rows_append _ V2K14GroupRows121_covered
  apply rows_append _ V2K14GroupRows120_covered
  apply rows_append _ V2K14GroupRows119_covered
  apply rows_append _ V2K14GroupRows118_covered
  apply rows_append _ V2K14GroupRows117_covered
  apply rows_append _ V2K14GroupRows116_covered
  apply rows_append _ V2K14GroupRows115_covered
  apply rows_append _ V2K14GroupRows114_covered
  apply rows_append _ V2K14GroupRows113_covered
  exact V2K14GroupRows112_covered

end DistinctCycleLengths.V2K14Moving.GroupChecks
