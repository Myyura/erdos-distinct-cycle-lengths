module
public import DistinctCycleLengths.V2K14MovingRoundedRows
public import DistinctCycleLengths.V2K14MovingAffine03
public import DistinctCycleLengths.V2K14MovingSourceIndex

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram
open V2K14Fixed

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem affIds03 : V2K14Moving.V2K14MovingAffine03.rows.map AffineRow.sourceIndex = ids03 := by decide +kernel
theorem mass03 : V2K14Moving.V2K14MovingAffine03.rows.all (fun r => decide (rowMass r = mass (rawLookup r.sourceIndex))) = true := by
  decide +kernel

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram
