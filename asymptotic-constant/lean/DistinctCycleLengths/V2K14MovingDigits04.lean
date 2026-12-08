module
public import DistinctCycleLengths.V2K14MovingOccupationTarget
public import DistinctCycleLengths.V2K14LedgerCells24
public import DistinctCycleLengths.V2K14LedgerCells25
public import DistinctCycleLengths.V2K14LedgerCells26
public import DistinctCycleLengths.V2K14LedgerCells27
public import DistinctCycleLengths.V2K14LedgerCells28
public import DistinctCycleLengths.V2K14LedgerCells29
public import Mathlib.Tactic.Eval

/-! Direct comparison with original register transitions. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem digits24 : scanDigits (occupation >>> 589824) 1014791282779395818161 cells24 =
    some ((occupation >>> 614400),54233414954027434345) := by decide +kernel

theorem digits25 : scanDigits (occupation >>> 614400) 54233414954027434345 cells25 =
    some ((occupation >>> 638976),68882405925454273399) := by decide +kernel

theorem digits26 : scanDigits (occupation >>> 638976) 68882405925454273399 cells26 =
    some ((occupation >>> 663552),71524796854048600708) := by decide +kernel

theorem digits27 : scanDigits (occupation >>> 663552) 71524796854048600708 cells27 =
    some ((occupation >>> 688128),5390856216343848510) := by decide +kernel

theorem digits28 : scanDigits (occupation >>> 688128) 5390856216343848510 cells28 =
    some ((occupation >>> 712704),52079953967983534389) := by decide +kernel

theorem digits29 : scanDigits (occupation >>> 712704) 52079953967983534389 cells29 =
    some ((occupation >>> 737280),13955387206205) := by decide +kernel

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram
