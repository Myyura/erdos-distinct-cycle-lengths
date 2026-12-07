module
public import DistinctCycleLengths.V2K14SixBounds

/-! Dyadic upper-density certificates on consecutive length intervals. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
theorem stripe00 : cellOk 0 = true := by decide
theorem stripe01 : cellOk 1 = true := by decide
theorem stripe02 : cellOk 2 = true := by decide
theorem stripe03 : cellOk 3 = true := by decide
theorem stripe04 : cellOk 4 = true := by decide
theorem stripe05 : cellOk 5 = true := by decide
theorem stripe06 : cellOk 6 = true := by decide
theorem stripe07 : cellOk 7 = true := by decide
theorem stripe08 : cellOk 8 = true := by decide

end DistinctCycleLengths.V2K14
