module
public import DistinctCycleLengths.V2K14GroupRows160
public import DistinctCycleLengths.V2K14GroupRows161
public import DistinctCycleLengths.V2K14GroupRows162
public import DistinctCycleLengths.V2K14GroupRows163
public import DistinctCycleLengths.V2K14GroupRows164
public import DistinctCycleLengths.V2K14GroupRows165
public import DistinctCycleLengths.V2K14GroupRows166
public import DistinctCycleLengths.V2K14GroupRows167
public import DistinctCycleLengths.V2K14GroupRows168
public import DistinctCycleLengths.V2K14GroupRows169
public import DistinctCycleLengths.V2K14GroupRows170
public import DistinctCycleLengths.V2K14GroupRows171
public import DistinctCycleLengths.V2K14GroupRows172
public import DistinctCycleLengths.V2K14GroupRows173
public import DistinctCycleLengths.V2K14GroupRows174
public import DistinctCycleLengths.V2K14GroupRows175

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

theorem V2K14GroupChecked10_covered : ∀ r ∈ V2K14MovingAffine10.rows, RowHistogram r := by
  unfold V2K14MovingAffine10.rows
  apply rows_append _ V2K14GroupRows175_covered
  apply rows_append _ V2K14GroupRows174_covered
  apply rows_append _ V2K14GroupRows173_covered
  apply rows_append _ V2K14GroupRows172_covered
  apply rows_append _ V2K14GroupRows171_covered
  apply rows_append _ V2K14GroupRows170_covered
  apply rows_append _ V2K14GroupRows169_covered
  apply rows_append _ V2K14GroupRows168_covered
  apply rows_append _ V2K14GroupRows167_covered
  apply rows_append _ V2K14GroupRows166_covered
  apply rows_append _ V2K14GroupRows165_covered
  apply rows_append _ V2K14GroupRows164_covered
  apply rows_append _ V2K14GroupRows163_covered
  apply rows_append _ V2K14GroupRows162_covered
  apply rows_append _ V2K14GroupRows161_covered
  exact V2K14GroupRows160_covered

end DistinctCycleLengths.V2K14Moving.GroupChecks
