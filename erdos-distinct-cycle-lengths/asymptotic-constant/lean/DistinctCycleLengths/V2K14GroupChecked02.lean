module
public import DistinctCycleLengths.V2K14GroupRows032
public import DistinctCycleLengths.V2K14GroupRows033
public import DistinctCycleLengths.V2K14GroupRows034
public import DistinctCycleLengths.V2K14GroupRows035
public import DistinctCycleLengths.V2K14GroupRows036
public import DistinctCycleLengths.V2K14GroupRows037
public import DistinctCycleLengths.V2K14GroupRows038
public import DistinctCycleLengths.V2K14GroupRows039
public import DistinctCycleLengths.V2K14GroupRows040
public import DistinctCycleLengths.V2K14GroupRows041
public import DistinctCycleLengths.V2K14GroupRows042
public import DistinctCycleLengths.V2K14GroupRows043
public import DistinctCycleLengths.V2K14GroupRows044
public import DistinctCycleLengths.V2K14GroupRows045
public import DistinctCycleLengths.V2K14GroupRows046
public import DistinctCycleLengths.V2K14GroupRows047

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

theorem V2K14GroupChecked02_covered : ∀ r ∈ V2K14MovingAffine02.rows, RowHistogram r := by
  unfold V2K14MovingAffine02.rows
  apply rows_append _ V2K14GroupRows047_covered
  apply rows_append _ V2K14GroupRows046_covered
  apply rows_append _ V2K14GroupRows045_covered
  apply rows_append _ V2K14GroupRows044_covered
  apply rows_append _ V2K14GroupRows043_covered
  apply rows_append _ V2K14GroupRows042_covered
  apply rows_append _ V2K14GroupRows041_covered
  apply rows_append _ V2K14GroupRows040_covered
  apply rows_append _ V2K14GroupRows039_covered
  apply rows_append _ V2K14GroupRows038_covered
  apply rows_append _ V2K14GroupRows037_covered
  apply rows_append _ V2K14GroupRows036_covered
  apply rows_append _ V2K14GroupRows035_covered
  apply rows_append _ V2K14GroupRows034_covered
  apply rows_append _ V2K14GroupRows033_covered
  exact V2K14GroupRows032_covered

end DistinctCycleLengths.V2K14Moving.GroupChecks
