module
public import DistinctCycleLengths.V2K14GroupRows368
public import DistinctCycleLengths.V2K14GroupRows369
public import DistinctCycleLengths.V2K14GroupRows370
public import DistinctCycleLengths.V2K14GroupRows371
public import DistinctCycleLengths.V2K14GroupRows372
public import DistinctCycleLengths.V2K14GroupRows373
public import DistinctCycleLengths.V2K14GroupRows374
public import DistinctCycleLengths.V2K14GroupRows375
public import DistinctCycleLengths.V2K14GroupRows376
public import DistinctCycleLengths.V2K14GroupRows377
public import DistinctCycleLengths.V2K14GroupRows378
public import DistinctCycleLengths.V2K14GroupRows379
public import DistinctCycleLengths.V2K14GroupRows380
public import DistinctCycleLengths.V2K14GroupRows381
public import DistinctCycleLengths.V2K14GroupRows382
public import DistinctCycleLengths.V2K14GroupRows383

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

theorem V2K14GroupChecked23_covered : ∀ r ∈ V2K14MovingAffine23.rows, RowHistogram r := by
  unfold V2K14MovingAffine23.rows
  apply rows_append _ V2K14GroupRows383_covered
  apply rows_append _ V2K14GroupRows382_covered
  apply rows_append _ V2K14GroupRows381_covered
  apply rows_append _ V2K14GroupRows380_covered
  apply rows_append _ V2K14GroupRows379_covered
  apply rows_append _ V2K14GroupRows378_covered
  apply rows_append _ V2K14GroupRows377_covered
  apply rows_append _ V2K14GroupRows376_covered
  apply rows_append _ V2K14GroupRows375_covered
  apply rows_append _ V2K14GroupRows374_covered
  apply rows_append _ V2K14GroupRows373_covered
  apply rows_append _ V2K14GroupRows372_covered
  apply rows_append _ V2K14GroupRows371_covered
  apply rows_append _ V2K14GroupRows370_covered
  apply rows_append _ V2K14GroupRows369_covered
  exact V2K14GroupRows368_covered

end DistinctCycleLengths.V2K14Moving.GroupChecks
