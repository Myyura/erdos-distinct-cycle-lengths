module
public import DistinctCycleLengths.V2K14GroupRows080
public import DistinctCycleLengths.V2K14GroupRows081
public import DistinctCycleLengths.V2K14GroupRows082
public import DistinctCycleLengths.V2K14GroupRows083
public import DistinctCycleLengths.V2K14GroupRows084
public import DistinctCycleLengths.V2K14GroupRows085
public import DistinctCycleLengths.V2K14GroupRows086
public import DistinctCycleLengths.V2K14GroupRows087
public import DistinctCycleLengths.V2K14GroupRows088
public import DistinctCycleLengths.V2K14GroupRows089
public import DistinctCycleLengths.V2K14GroupRows090
public import DistinctCycleLengths.V2K14GroupRows091
public import DistinctCycleLengths.V2K14GroupRows092
public import DistinctCycleLengths.V2K14GroupRows093
public import DistinctCycleLengths.V2K14GroupRows094
public import DistinctCycleLengths.V2K14GroupRows095

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

theorem V2K14GroupChecked05_covered : ∀ r ∈ V2K14MovingAffine05.rows, RowHistogram r := by
  unfold V2K14MovingAffine05.rows
  apply rows_append _ V2K14GroupRows095_covered
  apply rows_append _ V2K14GroupRows094_covered
  apply rows_append _ V2K14GroupRows093_covered
  apply rows_append _ V2K14GroupRows092_covered
  apply rows_append _ V2K14GroupRows091_covered
  apply rows_append _ V2K14GroupRows090_covered
  apply rows_append _ V2K14GroupRows089_covered
  apply rows_append _ V2K14GroupRows088_covered
  apply rows_append _ V2K14GroupRows087_covered
  apply rows_append _ V2K14GroupRows086_covered
  apply rows_append _ V2K14GroupRows085_covered
  apply rows_append _ V2K14GroupRows084_covered
  apply rows_append _ V2K14GroupRows083_covered
  apply rows_append _ V2K14GroupRows082_covered
  apply rows_append _ V2K14GroupRows081_covered
  exact V2K14GroupRows080_covered

end DistinctCycleLengths.V2K14Moving.GroupChecks
