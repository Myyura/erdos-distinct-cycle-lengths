module
public import DistinctCycleLengths.V2K14GroupRows352
public import DistinctCycleLengths.V2K14GroupRows353
public import DistinctCycleLengths.V2K14GroupRows354
public import DistinctCycleLengths.V2K14GroupRows355
public import DistinctCycleLengths.V2K14GroupRows356
public import DistinctCycleLengths.V2K14GroupRows357
public import DistinctCycleLengths.V2K14GroupRows358
public import DistinctCycleLengths.V2K14GroupRows359
public import DistinctCycleLengths.V2K14GroupRows360
public import DistinctCycleLengths.V2K14GroupRows361
public import DistinctCycleLengths.V2K14GroupRows362
public import DistinctCycleLengths.V2K14GroupRows363
public import DistinctCycleLengths.V2K14GroupRows364
public import DistinctCycleLengths.V2K14GroupRows365
public import DistinctCycleLengths.V2K14GroupRows366
public import DistinctCycleLengths.V2K14GroupRows367

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

theorem V2K14GroupChecked22_covered : ∀ r ∈ V2K14MovingAffine22.rows, RowHistogram r := by
  unfold V2K14MovingAffine22.rows
  apply rows_append _ V2K14GroupRows367_covered
  apply rows_append _ V2K14GroupRows366_covered
  apply rows_append _ V2K14GroupRows365_covered
  apply rows_append _ V2K14GroupRows364_covered
  apply rows_append _ V2K14GroupRows363_covered
  apply rows_append _ V2K14GroupRows362_covered
  apply rows_append _ V2K14GroupRows361_covered
  apply rows_append _ V2K14GroupRows360_covered
  apply rows_append _ V2K14GroupRows359_covered
  apply rows_append _ V2K14GroupRows358_covered
  apply rows_append _ V2K14GroupRows357_covered
  apply rows_append _ V2K14GroupRows356_covered
  apply rows_append _ V2K14GroupRows355_covered
  apply rows_append _ V2K14GroupRows354_covered
  apply rows_append _ V2K14GroupRows353_covered
  exact V2K14GroupRows352_covered

end DistinctCycleLengths.V2K14Moving.GroupChecks
