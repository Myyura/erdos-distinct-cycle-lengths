module
public import DistinctCycleLengths.V2K14GroupRows096
public import DistinctCycleLengths.V2K14GroupRows097
public import DistinctCycleLengths.V2K14GroupRows098
public import DistinctCycleLengths.V2K14GroupRows099
public import DistinctCycleLengths.V2K14GroupRows100
public import DistinctCycleLengths.V2K14GroupRows101
public import DistinctCycleLengths.V2K14GroupRows102
public import DistinctCycleLengths.V2K14GroupRows103
public import DistinctCycleLengths.V2K14GroupRows104
public import DistinctCycleLengths.V2K14GroupRows105
public import DistinctCycleLengths.V2K14GroupRows106
public import DistinctCycleLengths.V2K14GroupRows107
public import DistinctCycleLengths.V2K14GroupRows108
public import DistinctCycleLengths.V2K14GroupRows109
public import DistinctCycleLengths.V2K14GroupRows110
public import DistinctCycleLengths.V2K14GroupRows111

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

theorem V2K14GroupChecked06_covered : ∀ r ∈ V2K14MovingAffine06.rows, RowHistogram r := by
  unfold V2K14MovingAffine06.rows
  apply rows_append _ V2K14GroupRows111_covered
  apply rows_append _ V2K14GroupRows110_covered
  apply rows_append _ V2K14GroupRows109_covered
  apply rows_append _ V2K14GroupRows108_covered
  apply rows_append _ V2K14GroupRows107_covered
  apply rows_append _ V2K14GroupRows106_covered
  apply rows_append _ V2K14GroupRows105_covered
  apply rows_append _ V2K14GroupRows104_covered
  apply rows_append _ V2K14GroupRows103_covered
  apply rows_append _ V2K14GroupRows102_covered
  apply rows_append _ V2K14GroupRows101_covered
  apply rows_append _ V2K14GroupRows100_covered
  apply rows_append _ V2K14GroupRows099_covered
  apply rows_append _ V2K14GroupRows098_covered
  apply rows_append _ V2K14GroupRows097_covered
  exact V2K14GroupRows096_covered

end DistinctCycleLengths.V2K14Moving.GroupChecks
