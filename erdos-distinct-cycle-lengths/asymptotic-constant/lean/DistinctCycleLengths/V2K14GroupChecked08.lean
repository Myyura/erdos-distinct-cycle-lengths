module
public import DistinctCycleLengths.V2K14GroupRows128
public import DistinctCycleLengths.V2K14GroupRows129
public import DistinctCycleLengths.V2K14GroupRows130
public import DistinctCycleLengths.V2K14GroupRows131
public import DistinctCycleLengths.V2K14GroupRows132
public import DistinctCycleLengths.V2K14GroupRows133
public import DistinctCycleLengths.V2K14GroupRows134
public import DistinctCycleLengths.V2K14GroupRows135
public import DistinctCycleLengths.V2K14GroupRows136
public import DistinctCycleLengths.V2K14GroupRows137
public import DistinctCycleLengths.V2K14GroupRows138
public import DistinctCycleLengths.V2K14GroupRows139
public import DistinctCycleLengths.V2K14GroupRows140
public import DistinctCycleLengths.V2K14GroupRows141
public import DistinctCycleLengths.V2K14GroupRows142
public import DistinctCycleLengths.V2K14GroupRows143

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

theorem V2K14GroupChecked08_covered : ∀ r ∈ V2K14MovingAffine08.rows, RowHistogram r := by
  unfold V2K14MovingAffine08.rows
  apply rows_append _ V2K14GroupRows143_covered
  apply rows_append _ V2K14GroupRows142_covered
  apply rows_append _ V2K14GroupRows141_covered
  apply rows_append _ V2K14GroupRows140_covered
  apply rows_append _ V2K14GroupRows139_covered
  apply rows_append _ V2K14GroupRows138_covered
  apply rows_append _ V2K14GroupRows137_covered
  apply rows_append _ V2K14GroupRows136_covered
  apply rows_append _ V2K14GroupRows135_covered
  apply rows_append _ V2K14GroupRows134_covered
  apply rows_append _ V2K14GroupRows133_covered
  apply rows_append _ V2K14GroupRows132_covered
  apply rows_append _ V2K14GroupRows131_covered
  apply rows_append _ V2K14GroupRows130_covered
  apply rows_append _ V2K14GroupRows129_covered
  exact V2K14GroupRows128_covered

end DistinctCycleLengths.V2K14Moving.GroupChecks
