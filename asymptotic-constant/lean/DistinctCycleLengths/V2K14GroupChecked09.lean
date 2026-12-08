module
public import DistinctCycleLengths.V2K14GroupRows144
public import DistinctCycleLengths.V2K14GroupRows145
public import DistinctCycleLengths.V2K14GroupRows146
public import DistinctCycleLengths.V2K14GroupRows147
public import DistinctCycleLengths.V2K14GroupRows148
public import DistinctCycleLengths.V2K14GroupRows149
public import DistinctCycleLengths.V2K14GroupRows150
public import DistinctCycleLengths.V2K14GroupRows151
public import DistinctCycleLengths.V2K14GroupRows152
public import DistinctCycleLengths.V2K14GroupRows153
public import DistinctCycleLengths.V2K14GroupRows154
public import DistinctCycleLengths.V2K14GroupRows155
public import DistinctCycleLengths.V2K14GroupRows156
public import DistinctCycleLengths.V2K14GroupRows157
public import DistinctCycleLengths.V2K14GroupRows158
public import DistinctCycleLengths.V2K14GroupRows159

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

theorem V2K14GroupChecked09_covered : ∀ r ∈ V2K14MovingAffine09.rows, RowHistogram r := by
  unfold V2K14MovingAffine09.rows
  apply rows_append _ V2K14GroupRows159_covered
  apply rows_append _ V2K14GroupRows158_covered
  apply rows_append _ V2K14GroupRows157_covered
  apply rows_append _ V2K14GroupRows156_covered
  apply rows_append _ V2K14GroupRows155_covered
  apply rows_append _ V2K14GroupRows154_covered
  apply rows_append _ V2K14GroupRows153_covered
  apply rows_append _ V2K14GroupRows152_covered
  apply rows_append _ V2K14GroupRows151_covered
  apply rows_append _ V2K14GroupRows150_covered
  apply rows_append _ V2K14GroupRows149_covered
  apply rows_append _ V2K14GroupRows148_covered
  apply rows_append _ V2K14GroupRows147_covered
  apply rows_append _ V2K14GroupRows146_covered
  apply rows_append _ V2K14GroupRows145_covered
  exact V2K14GroupRows144_covered

end DistinctCycleLengths.V2K14Moving.GroupChecks
