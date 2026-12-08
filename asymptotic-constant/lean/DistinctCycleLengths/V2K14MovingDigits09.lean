module
public import DistinctCycleLengths.V2K14MovingOccupationTarget
public import DistinctCycleLengths.V2K14LedgerCells54
public import DistinctCycleLengths.V2K14LedgerCells55
public import DistinctCycleLengths.V2K14LedgerCells56
public import DistinctCycleLengths.V2K14LedgerCells57
public import DistinctCycleLengths.V2K14LedgerCells58
public import DistinctCycleLengths.V2K14LedgerCells59
public import Mathlib.Tactic.Eval

/-! Direct comparison with original register transitions. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem digits54 : scanDigits (occupation >>> 1327104) 0 cells54 =
    some ((occupation >>> 1351680),0) := by decide +kernel

theorem digits55 : scanDigits (occupation >>> 1351680) 0 cells55 =
    some ((occupation >>> 1376256),0) := by decide +kernel

theorem digits56 : scanDigits (occupation >>> 1376256) 0 cells56 =
    some ((occupation >>> 1400832),0) := by decide +kernel

theorem digits57 : scanDigits (occupation >>> 1400832) 0 cells57 =
    some ((occupation >>> 1425408),0) := by decide +kernel

theorem digits58 : scanDigits (occupation >>> 1425408) 0 cells58 =
    some ((occupation >>> 1449984),0) := by decide +kernel

theorem digits59 : scanDigits (occupation >>> 1449984) 0 cells59 =
    some ((occupation >>> 1474560),0) := by decide +kernel

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram
