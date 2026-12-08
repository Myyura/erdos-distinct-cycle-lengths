module
public import DistinctCycleLengths.V2K14GroupRows272
public import DistinctCycleLengths.V2K14GroupRows273
public import DistinctCycleLengths.V2K14GroupRows274
public import DistinctCycleLengths.V2K14GroupRows275
public import DistinctCycleLengths.V2K14GroupRows276
public import DistinctCycleLengths.V2K14GroupRows277
public import DistinctCycleLengths.V2K14GroupRows278
public import DistinctCycleLengths.V2K14GroupRows279
public import DistinctCycleLengths.V2K14GroupRows280
public import DistinctCycleLengths.V2K14GroupRows281
public import DistinctCycleLengths.V2K14GroupRows282
public import DistinctCycleLengths.V2K14GroupRows283
public import DistinctCycleLengths.V2K14GroupRows284
public import DistinctCycleLengths.V2K14GroupRows285
public import DistinctCycleLengths.V2K14GroupRows286
public import DistinctCycleLengths.V2K14GroupRows287

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

theorem V2K14GroupChecked17_covered : ∀ r ∈ V2K14MovingAffine17.rows, RowHistogram r := by
  unfold V2K14MovingAffine17.rows
  apply rows_append _ V2K14GroupRows287_covered
  apply rows_append _ V2K14GroupRows286_covered
  apply rows_append _ V2K14GroupRows285_covered
  apply rows_append _ V2K14GroupRows284_covered
  apply rows_append _ V2K14GroupRows283_covered
  apply rows_append _ V2K14GroupRows282_covered
  apply rows_append _ V2K14GroupRows281_covered
  apply rows_append _ V2K14GroupRows280_covered
  apply rows_append _ V2K14GroupRows279_covered
  apply rows_append _ V2K14GroupRows278_covered
  apply rows_append _ V2K14GroupRows277_covered
  apply rows_append _ V2K14GroupRows276_covered
  apply rows_append _ V2K14GroupRows275_covered
  apply rows_append _ V2K14GroupRows274_covered
  apply rows_append _ V2K14GroupRows273_covered
  exact V2K14GroupRows272_covered

end DistinctCycleLengths.V2K14Moving.GroupChecks
