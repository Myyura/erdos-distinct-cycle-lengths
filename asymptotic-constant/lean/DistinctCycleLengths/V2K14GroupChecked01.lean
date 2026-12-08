module
public import DistinctCycleLengths.V2K14GroupRows016
public import DistinctCycleLengths.V2K14GroupRows017
public import DistinctCycleLengths.V2K14GroupRows018
public import DistinctCycleLengths.V2K14GroupRows019
public import DistinctCycleLengths.V2K14GroupRows020
public import DistinctCycleLengths.V2K14GroupRows021
public import DistinctCycleLengths.V2K14GroupRows022
public import DistinctCycleLengths.V2K14GroupRows023
public import DistinctCycleLengths.V2K14GroupRows024
public import DistinctCycleLengths.V2K14GroupRows025
public import DistinctCycleLengths.V2K14GroupRows026
public import DistinctCycleLengths.V2K14GroupRows027
public import DistinctCycleLengths.V2K14GroupRows028
public import DistinctCycleLengths.V2K14GroupRows029
public import DistinctCycleLengths.V2K14GroupRows030
public import DistinctCycleLengths.V2K14GroupRows031

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

theorem V2K14GroupChecked01_covered : ∀ r ∈ V2K14MovingAffine01.rows, RowHistogram r := by
  unfold V2K14MovingAffine01.rows
  apply rows_append _ V2K14GroupRows031_covered
  apply rows_append _ V2K14GroupRows030_covered
  apply rows_append _ V2K14GroupRows029_covered
  apply rows_append _ V2K14GroupRows028_covered
  apply rows_append _ V2K14GroupRows027_covered
  apply rows_append _ V2K14GroupRows026_covered
  apply rows_append _ V2K14GroupRows025_covered
  apply rows_append _ V2K14GroupRows024_covered
  apply rows_append _ V2K14GroupRows023_covered
  apply rows_append _ V2K14GroupRows022_covered
  apply rows_append _ V2K14GroupRows021_covered
  apply rows_append _ V2K14GroupRows020_covered
  apply rows_append _ V2K14GroupRows019_covered
  apply rows_append _ V2K14GroupRows018_covered
  apply rows_append _ V2K14GroupRows017_covered
  exact V2K14GroupRows016_covered

end DistinctCycleLengths.V2K14Moving.GroupChecks
