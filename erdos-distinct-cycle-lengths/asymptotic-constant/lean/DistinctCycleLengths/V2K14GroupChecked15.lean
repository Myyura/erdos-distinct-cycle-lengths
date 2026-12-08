module
public import DistinctCycleLengths.V2K14GroupRows240
public import DistinctCycleLengths.V2K14GroupRows241
public import DistinctCycleLengths.V2K14GroupRows242
public import DistinctCycleLengths.V2K14GroupRows243
public import DistinctCycleLengths.V2K14GroupRows244
public import DistinctCycleLengths.V2K14GroupRows245
public import DistinctCycleLengths.V2K14GroupRows246
public import DistinctCycleLengths.V2K14GroupRows247
public import DistinctCycleLengths.V2K14GroupRows248
public import DistinctCycleLengths.V2K14GroupRows249
public import DistinctCycleLengths.V2K14GroupRows250
public import DistinctCycleLengths.V2K14GroupRows251
public import DistinctCycleLengths.V2K14GroupRows252
public import DistinctCycleLengths.V2K14GroupRows253
public import DistinctCycleLengths.V2K14GroupRows254
public import DistinctCycleLengths.V2K14GroupRows255

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

theorem V2K14GroupChecked15_covered : ∀ r ∈ V2K14MovingAffine15.rows, RowHistogram r := by
  unfold V2K14MovingAffine15.rows
  apply rows_append _ V2K14GroupRows255_covered
  apply rows_append _ V2K14GroupRows254_covered
  apply rows_append _ V2K14GroupRows253_covered
  apply rows_append _ V2K14GroupRows252_covered
  apply rows_append _ V2K14GroupRows251_covered
  apply rows_append _ V2K14GroupRows250_covered
  apply rows_append _ V2K14GroupRows249_covered
  apply rows_append _ V2K14GroupRows248_covered
  apply rows_append _ V2K14GroupRows247_covered
  apply rows_append _ V2K14GroupRows246_covered
  apply rows_append _ V2K14GroupRows245_covered
  apply rows_append _ V2K14GroupRows244_covered
  apply rows_append _ V2K14GroupRows243_covered
  apply rows_append _ V2K14GroupRows242_covered
  apply rows_append _ V2K14GroupRows241_covered
  exact V2K14GroupRows240_covered

end DistinctCycleLengths.V2K14Moving.GroupChecks
