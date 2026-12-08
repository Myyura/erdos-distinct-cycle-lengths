module
public import DistinctCycleLengths.V2K14MovingAffine
public import DistinctCycleLengths.V2K14GroupChecked00
public import DistinctCycleLengths.V2K14GroupChecked01
public import DistinctCycleLengths.V2K14GroupChecked02
public import DistinctCycleLengths.V2K14GroupChecked03
public import DistinctCycleLengths.V2K14GroupChecked04
public import DistinctCycleLengths.V2K14GroupChecked05
public import DistinctCycleLengths.V2K14GroupChecked06
public import DistinctCycleLengths.V2K14GroupChecked07
public import DistinctCycleLengths.V2K14GroupChecked08
public import DistinctCycleLengths.V2K14GroupChecked09
public import DistinctCycleLengths.V2K14GroupChecked10
public import DistinctCycleLengths.V2K14GroupChecked11
public import DistinctCycleLengths.V2K14GroupChecked12
public import DistinctCycleLengths.V2K14GroupChecked13
public import DistinctCycleLengths.V2K14GroupChecked14
public import DistinctCycleLengths.V2K14GroupChecked15
public import DistinctCycleLengths.V2K14GroupChecked16
public import DistinctCycleLengths.V2K14GroupChecked17
public import DistinctCycleLengths.V2K14GroupChecked18
public import DistinctCycleLengths.V2K14GroupChecked19
public import DistinctCycleLengths.V2K14GroupChecked20
public import DistinctCycleLengths.V2K14GroupChecked21
public import DistinctCycleLengths.V2K14GroupChecked22
public import DistinctCycleLengths.V2K14GroupChecked23
public import DistinctCycleLengths.V2K14GroupChecked24

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

theorem verified_affine_histograms : ∀ r ∈ rows, RowHistogram r := by
  unfold rows
  apply rows_append _ V2K14GroupChecked24_covered
  apply rows_append _ V2K14GroupChecked23_covered
  apply rows_append _ V2K14GroupChecked22_covered
  apply rows_append _ V2K14GroupChecked21_covered
  apply rows_append _ V2K14GroupChecked20_covered
  apply rows_append _ V2K14GroupChecked19_covered
  apply rows_append _ V2K14GroupChecked18_covered
  apply rows_append _ V2K14GroupChecked17_covered
  apply rows_append _ V2K14GroupChecked16_covered
  apply rows_append _ V2K14GroupChecked15_covered
  apply rows_append _ V2K14GroupChecked14_covered
  apply rows_append _ V2K14GroupChecked13_covered
  apply rows_append _ V2K14GroupChecked12_covered
  apply rows_append _ V2K14GroupChecked11_covered
  apply rows_append _ V2K14GroupChecked10_covered
  apply rows_append _ V2K14GroupChecked09_covered
  apply rows_append _ V2K14GroupChecked08_covered
  apply rows_append _ V2K14GroupChecked07_covered
  apply rows_append _ V2K14GroupChecked06_covered
  apply rows_append _ V2K14GroupChecked05_covered
  apply rows_append _ V2K14GroupChecked04_covered
  apply rows_append _ V2K14GroupChecked03_covered
  apply rows_append _ V2K14GroupChecked02_covered
  apply rows_append _ V2K14GroupChecked01_covered
  exact V2K14GroupChecked00_covered

end DistinctCycleLengths.V2K14Moving.GroupChecks
