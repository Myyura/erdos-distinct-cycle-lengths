module
public import DistinctCycleLengths.V2K14MovingOccupationTarget
public import DistinctCycleLengths.V2K14LedgerCells48
public import DistinctCycleLengths.V2K14LedgerCells49
public import DistinctCycleLengths.V2K14LedgerCells50
public import DistinctCycleLengths.V2K14LedgerCells51
public import DistinctCycleLengths.V2K14LedgerCells52
public import DistinctCycleLengths.V2K14LedgerCells53
public import Mathlib.Tactic.Eval

/-! Direct comparison with original register transitions. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem digits48 : scanDigits (occupation >>> 1179648) 0 cells48 =
    some ((occupation >>> 1204224),0) := by decide +kernel

theorem digits49 : scanDigits (occupation >>> 1204224) 0 cells49 =
    some ((occupation >>> 1228800),0) := by decide +kernel

theorem digits50 : scanDigits (occupation >>> 1228800) 0 cells50 =
    some ((occupation >>> 1253376),0) := by decide +kernel

theorem digits51 : scanDigits (occupation >>> 1253376) 0 cells51 =
    some ((occupation >>> 1277952),0) := by decide +kernel

theorem digits52 : scanDigits (occupation >>> 1277952) 0 cells52 =
    some ((occupation >>> 1302528),0) := by decide +kernel

theorem digits53 : scanDigits (occupation >>> 1302528) 0 cells53 =
    some ((occupation >>> 1327104),0) := by decide +kernel

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram
