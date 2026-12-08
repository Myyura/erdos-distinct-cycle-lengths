module
public import DistinctCycleLengths.V2K14MovingOccupationTarget
public import DistinctCycleLengths.V2K14LedgerCells60
public import Mathlib.Tactic.Eval

/-! Direct comparison with original register transitions. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem digits60 : scanDigits (occupation >>> 1474560) 0 cells60 =
    some (0,0) := by decide +kernel

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram
