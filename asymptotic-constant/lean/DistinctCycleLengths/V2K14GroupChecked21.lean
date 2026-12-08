module
public import DistinctCycleLengths.V2K14GroupRows336
public import DistinctCycleLengths.V2K14GroupRows337
public import DistinctCycleLengths.V2K14GroupRows338
public import DistinctCycleLengths.V2K14GroupRows339
public import DistinctCycleLengths.V2K14GroupRows340
public import DistinctCycleLengths.V2K14GroupRows341
public import DistinctCycleLengths.V2K14GroupRows342
public import DistinctCycleLengths.V2K14GroupRows343
public import DistinctCycleLengths.V2K14GroupRows344
public import DistinctCycleLengths.V2K14GroupRows345
public import DistinctCycleLengths.V2K14GroupRows346
public import DistinctCycleLengths.V2K14GroupRows347
public import DistinctCycleLengths.V2K14GroupRows348
public import DistinctCycleLengths.V2K14GroupRows349
public import DistinctCycleLengths.V2K14GroupRows350
public import DistinctCycleLengths.V2K14GroupRows351

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

theorem V2K14GroupChecked21_covered : ∀ r ∈ V2K14MovingAffine21.rows, RowHistogram r := by
  unfold V2K14MovingAffine21.rows
  apply rows_append _ V2K14GroupRows351_covered
  apply rows_append _ V2K14GroupRows350_covered
  apply rows_append _ V2K14GroupRows349_covered
  apply rows_append _ V2K14GroupRows348_covered
  apply rows_append _ V2K14GroupRows347_covered
  apply rows_append _ V2K14GroupRows346_covered
  apply rows_append _ V2K14GroupRows345_covered
  apply rows_append _ V2K14GroupRows344_covered
  apply rows_append _ V2K14GroupRows343_covered
  apply rows_append _ V2K14GroupRows342_covered
  apply rows_append _ V2K14GroupRows341_covered
  apply rows_append _ V2K14GroupRows340_covered
  apply rows_append _ V2K14GroupRows339_covered
  apply rows_append _ V2K14GroupRows338_covered
  apply rows_append _ V2K14GroupRows337_covered
  exact V2K14GroupRows336_covered

end DistinctCycleLengths.V2K14Moving.GroupChecks
