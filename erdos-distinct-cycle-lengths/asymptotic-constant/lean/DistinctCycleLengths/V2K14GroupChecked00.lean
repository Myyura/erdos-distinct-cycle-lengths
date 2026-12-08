module
public import DistinctCycleLengths.V2K14GroupRows000
public import DistinctCycleLengths.V2K14GroupRows001
public import DistinctCycleLengths.V2K14GroupRows002
public import DistinctCycleLengths.V2K14GroupRows003
public import DistinctCycleLengths.V2K14GroupRows004
public import DistinctCycleLengths.V2K14GroupRows005
public import DistinctCycleLengths.V2K14GroupRows006
public import DistinctCycleLengths.V2K14GroupRows007
public import DistinctCycleLengths.V2K14GroupRows008
public import DistinctCycleLengths.V2K14GroupRows009
public import DistinctCycleLengths.V2K14GroupRows010
public import DistinctCycleLengths.V2K14GroupRows011
public import DistinctCycleLengths.V2K14GroupRows012
public import DistinctCycleLengths.V2K14GroupRows013
public import DistinctCycleLengths.V2K14GroupRows014
public import DistinctCycleLengths.V2K14GroupRows015

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

theorem V2K14GroupChecked00_covered : ∀ r ∈ V2K14MovingAffine00.rows, RowHistogram r := by
  unfold V2K14MovingAffine00.rows
  apply rows_append _ V2K14GroupRows015_covered
  apply rows_append _ V2K14GroupRows014_covered
  apply rows_append _ V2K14GroupRows013_covered
  apply rows_append _ V2K14GroupRows012_covered
  apply rows_append _ V2K14GroupRows011_covered
  apply rows_append _ V2K14GroupRows010_covered
  apply rows_append _ V2K14GroupRows009_covered
  apply rows_append _ V2K14GroupRows008_covered
  apply rows_append _ V2K14GroupRows007_covered
  apply rows_append _ V2K14GroupRows006_covered
  apply rows_append _ V2K14GroupRows005_covered
  apply rows_append _ V2K14GroupRows004_covered
  apply rows_append _ V2K14GroupRows003_covered
  apply rows_append _ V2K14GroupRows002_covered
  apply rows_append _ V2K14GroupRows001_covered
  exact V2K14GroupRows000_covered

end DistinctCycleLengths.V2K14Moving.GroupChecks
