module
public import DistinctCycleLengths.V2K14GroupRows064
public import DistinctCycleLengths.V2K14GroupRows065
public import DistinctCycleLengths.V2K14GroupRows066
public import DistinctCycleLengths.V2K14GroupRows067
public import DistinctCycleLengths.V2K14GroupRows068
public import DistinctCycleLengths.V2K14GroupRows069
public import DistinctCycleLengths.V2K14GroupRows070
public import DistinctCycleLengths.V2K14GroupRows071
public import DistinctCycleLengths.V2K14GroupRows072
public import DistinctCycleLengths.V2K14GroupRows073
public import DistinctCycleLengths.V2K14GroupRows074
public import DistinctCycleLengths.V2K14GroupRows075
public import DistinctCycleLengths.V2K14GroupRows076
public import DistinctCycleLengths.V2K14GroupRows077
public import DistinctCycleLengths.V2K14GroupRows078
public import DistinctCycleLengths.V2K14GroupRows079

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

theorem V2K14GroupChecked04_covered : ∀ r ∈ V2K14MovingAffine04.rows, RowHistogram r := by
  unfold V2K14MovingAffine04.rows
  apply rows_append _ V2K14GroupRows079_covered
  apply rows_append _ V2K14GroupRows078_covered
  apply rows_append _ V2K14GroupRows077_covered
  apply rows_append _ V2K14GroupRows076_covered
  apply rows_append _ V2K14GroupRows075_covered
  apply rows_append _ V2K14GroupRows074_covered
  apply rows_append _ V2K14GroupRows073_covered
  apply rows_append _ V2K14GroupRows072_covered
  apply rows_append _ V2K14GroupRows071_covered
  apply rows_append _ V2K14GroupRows070_covered
  apply rows_append _ V2K14GroupRows069_covered
  apply rows_append _ V2K14GroupRows068_covered
  apply rows_append _ V2K14GroupRows067_covered
  apply rows_append _ V2K14GroupRows066_covered
  apply rows_append _ V2K14GroupRows065_covered
  exact V2K14GroupRows064_covered

end DistinctCycleLengths.V2K14Moving.GroupChecks
