module
public import DistinctCycleLengths.V2K14GroupRows048
public import DistinctCycleLengths.V2K14GroupRows049
public import DistinctCycleLengths.V2K14GroupRows050
public import DistinctCycleLengths.V2K14GroupRows051
public import DistinctCycleLengths.V2K14GroupRows052
public import DistinctCycleLengths.V2K14GroupRows053
public import DistinctCycleLengths.V2K14GroupRows054
public import DistinctCycleLengths.V2K14GroupRows055
public import DistinctCycleLengths.V2K14GroupRows056
public import DistinctCycleLengths.V2K14GroupRows057
public import DistinctCycleLengths.V2K14GroupRows058
public import DistinctCycleLengths.V2K14GroupRows059
public import DistinctCycleLengths.V2K14GroupRows060
public import DistinctCycleLengths.V2K14GroupRows061
public import DistinctCycleLengths.V2K14GroupRows062
public import DistinctCycleLengths.V2K14GroupRows063

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

theorem V2K14GroupChecked03_covered : ∀ r ∈ V2K14MovingAffine03.rows, RowHistogram r := by
  unfold V2K14MovingAffine03.rows
  apply rows_append _ V2K14GroupRows063_covered
  apply rows_append _ V2K14GroupRows062_covered
  apply rows_append _ V2K14GroupRows061_covered
  apply rows_append _ V2K14GroupRows060_covered
  apply rows_append _ V2K14GroupRows059_covered
  apply rows_append _ V2K14GroupRows058_covered
  apply rows_append _ V2K14GroupRows057_covered
  apply rows_append _ V2K14GroupRows056_covered
  apply rows_append _ V2K14GroupRows055_covered
  apply rows_append _ V2K14GroupRows054_covered
  apply rows_append _ V2K14GroupRows053_covered
  apply rows_append _ V2K14GroupRows052_covered
  apply rows_append _ V2K14GroupRows051_covered
  apply rows_append _ V2K14GroupRows050_covered
  apply rows_append _ V2K14GroupRows049_covered
  exact V2K14GroupRows048_covered

end DistinctCycleLengths.V2K14Moving.GroupChecks
