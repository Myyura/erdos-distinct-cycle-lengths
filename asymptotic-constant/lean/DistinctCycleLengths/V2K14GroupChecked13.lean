module
public import DistinctCycleLengths.V2K14GroupRows208
public import DistinctCycleLengths.V2K14GroupRows209
public import DistinctCycleLengths.V2K14GroupRows210
public import DistinctCycleLengths.V2K14GroupRows211
public import DistinctCycleLengths.V2K14GroupRows212
public import DistinctCycleLengths.V2K14GroupRows213
public import DistinctCycleLengths.V2K14GroupRows214
public import DistinctCycleLengths.V2K14GroupRows215
public import DistinctCycleLengths.V2K14GroupRows216
public import DistinctCycleLengths.V2K14GroupRows217
public import DistinctCycleLengths.V2K14GroupRows218
public import DistinctCycleLengths.V2K14GroupRows219
public import DistinctCycleLengths.V2K14GroupRows220
public import DistinctCycleLengths.V2K14GroupRows221
public import DistinctCycleLengths.V2K14GroupRows222
public import DistinctCycleLengths.V2K14GroupRows223

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

theorem V2K14GroupChecked13_covered : ∀ r ∈ V2K14MovingAffine13.rows, RowHistogram r := by
  unfold V2K14MovingAffine13.rows
  apply rows_append _ V2K14GroupRows223_covered
  apply rows_append _ V2K14GroupRows222_covered
  apply rows_append _ V2K14GroupRows221_covered
  apply rows_append _ V2K14GroupRows220_covered
  apply rows_append _ V2K14GroupRows219_covered
  apply rows_append _ V2K14GroupRows218_covered
  apply rows_append _ V2K14GroupRows217_covered
  apply rows_append _ V2K14GroupRows216_covered
  apply rows_append _ V2K14GroupRows215_covered
  apply rows_append _ V2K14GroupRows214_covered
  apply rows_append _ V2K14GroupRows213_covered
  apply rows_append _ V2K14GroupRows212_covered
  apply rows_append _ V2K14GroupRows211_covered
  apply rows_append _ V2K14GroupRows210_covered
  apply rows_append _ V2K14GroupRows209_covered
  exact V2K14GroupRows208_covered

end DistinctCycleLengths.V2K14Moving.GroupChecks
