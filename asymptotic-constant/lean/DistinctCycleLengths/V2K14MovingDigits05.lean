module
public import DistinctCycleLengths.V2K14MovingOccupationTarget
public import DistinctCycleLengths.V2K14LedgerCells30
public import DistinctCycleLengths.V2K14LedgerCells31
public import DistinctCycleLengths.V2K14LedgerCells32
public import DistinctCycleLengths.V2K14LedgerCells33
public import DistinctCycleLengths.V2K14LedgerCells34
public import DistinctCycleLengths.V2K14LedgerCells35
public import Mathlib.Tactic.Eval

/-! Direct comparison with original register transitions. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem digits30 : scanDigits (occupation >>> 737280) 13955387206205 cells30 =
    some ((occupation >>> 761856),0) := by decide +kernel

theorem digits31 : scanDigits (occupation >>> 761856) 0 cells31 =
    some ((occupation >>> 786432),0) := by decide +kernel

theorem digits32 : scanDigits (occupation >>> 786432) 0 cells32 =
    some ((occupation >>> 811008),0) := by decide +kernel

theorem digits33 : scanDigits (occupation >>> 811008) 0 cells33 =
    some ((occupation >>> 835584),0) := by decide +kernel

theorem digits34 : scanDigits (occupation >>> 835584) 0 cells34 =
    some ((occupation >>> 860160),0) := by decide +kernel

theorem digits35 : scanDigits (occupation >>> 860160) 0 cells35 =
    some ((occupation >>> 884736),0) := by decide +kernel

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram
