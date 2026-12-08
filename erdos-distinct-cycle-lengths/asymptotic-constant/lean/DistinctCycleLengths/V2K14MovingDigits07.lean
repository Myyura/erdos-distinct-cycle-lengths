module
public import DistinctCycleLengths.V2K14MovingOccupationTarget
public import DistinctCycleLengths.V2K14LedgerCells42
public import DistinctCycleLengths.V2K14LedgerCells43
public import DistinctCycleLengths.V2K14LedgerCells44
public import DistinctCycleLengths.V2K14LedgerCells45
public import DistinctCycleLengths.V2K14LedgerCells46
public import DistinctCycleLengths.V2K14LedgerCells47
public import Mathlib.Tactic.Eval

/-! Direct comparison with original register transitions. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem digits42 : scanDigits (occupation >>> 1032192) 0 cells42 =
    some ((occupation >>> 1056768),0) := by decide +kernel

theorem digits43 : scanDigits (occupation >>> 1056768) 0 cells43 =
    some ((occupation >>> 1081344),0) := by decide +kernel

theorem digits44 : scanDigits (occupation >>> 1081344) 0 cells44 =
    some ((occupation >>> 1105920),0) := by decide +kernel

theorem digits45 : scanDigits (occupation >>> 1105920) 0 cells45 =
    some ((occupation >>> 1130496),0) := by decide +kernel

theorem digits46 : scanDigits (occupation >>> 1130496) 0 cells46 =
    some ((occupation >>> 1155072),0) := by decide +kernel

theorem digits47 : scanDigits (occupation >>> 1155072) 0 cells47 =
    some ((occupation >>> 1179648),0) := by decide +kernel

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram
