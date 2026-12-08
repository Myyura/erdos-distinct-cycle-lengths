module
public import DistinctCycleLengths.V2K14MovingOccupationTarget
public import DistinctCycleLengths.V2K14LedgerCells36
public import DistinctCycleLengths.V2K14LedgerCells37
public import DistinctCycleLengths.V2K14LedgerCells38
public import DistinctCycleLengths.V2K14LedgerCells39
public import DistinctCycleLengths.V2K14LedgerCells40
public import DistinctCycleLengths.V2K14LedgerCells41
public import Mathlib.Tactic.Eval

/-! Direct comparison with original register transitions. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem digits36 : scanDigits (occupation >>> 884736) 0 cells36 =
    some ((occupation >>> 909312),0) := by decide +kernel

theorem digits37 : scanDigits (occupation >>> 909312) 0 cells37 =
    some ((occupation >>> 933888),0) := by decide +kernel

theorem digits38 : scanDigits (occupation >>> 933888) 0 cells38 =
    some ((occupation >>> 958464),0) := by decide +kernel

theorem digits39 : scanDigits (occupation >>> 958464) 0 cells39 =
    some ((occupation >>> 983040),0) := by decide +kernel

theorem digits40 : scanDigits (occupation >>> 983040) 0 cells40 =
    some ((occupation >>> 1007616),0) := by decide +kernel

theorem digits41 : scanDigits (occupation >>> 1007616) 0 cells41 =
    some ((occupation >>> 1032192),0) := by decide +kernel

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram
