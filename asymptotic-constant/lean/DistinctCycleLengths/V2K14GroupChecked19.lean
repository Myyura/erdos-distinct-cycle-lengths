module
public import DistinctCycleLengths.V2K14GroupRows304
public import DistinctCycleLengths.V2K14GroupRows305
public import DistinctCycleLengths.V2K14GroupRows306
public import DistinctCycleLengths.V2K14GroupRows307
public import DistinctCycleLengths.V2K14GroupRows308
public import DistinctCycleLengths.V2K14GroupRows309
public import DistinctCycleLengths.V2K14GroupRows310
public import DistinctCycleLengths.V2K14GroupRows311
public import DistinctCycleLengths.V2K14GroupRows312
public import DistinctCycleLengths.V2K14GroupRows313
public import DistinctCycleLengths.V2K14GroupRows314
public import DistinctCycleLengths.V2K14GroupRows315
public import DistinctCycleLengths.V2K14GroupRows316
public import DistinctCycleLengths.V2K14GroupRows317
public import DistinctCycleLengths.V2K14GroupRows318
public import DistinctCycleLengths.V2K14GroupRows319

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

theorem V2K14GroupChecked19_covered : ∀ r ∈ V2K14MovingAffine19.rows, RowHistogram r := by
  unfold V2K14MovingAffine19.rows
  apply rows_append _ V2K14GroupRows319_covered
  apply rows_append _ V2K14GroupRows318_covered
  apply rows_append _ V2K14GroupRows317_covered
  apply rows_append _ V2K14GroupRows316_covered
  apply rows_append _ V2K14GroupRows315_covered
  apply rows_append _ V2K14GroupRows314_covered
  apply rows_append _ V2K14GroupRows313_covered
  apply rows_append _ V2K14GroupRows312_covered
  apply rows_append _ V2K14GroupRows311_covered
  apply rows_append _ V2K14GroupRows310_covered
  apply rows_append _ V2K14GroupRows309_covered
  apply rows_append _ V2K14GroupRows308_covered
  apply rows_append _ V2K14GroupRows307_covered
  apply rows_append _ V2K14GroupRows306_covered
  apply rows_append _ V2K14GroupRows305_covered
  exact V2K14GroupRows304_covered

end DistinctCycleLengths.V2K14Moving.GroupChecks
