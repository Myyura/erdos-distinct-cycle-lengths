module
public import DistinctCycleLengths.V2K14MovingOccupationTarget
public import DistinctCycleLengths.V2K14LedgerCells00
public import DistinctCycleLengths.V2K14LedgerCells01
public import DistinctCycleLengths.V2K14LedgerCells02
public import DistinctCycleLengths.V2K14LedgerCells03
public import DistinctCycleLengths.V2K14LedgerCells04
public import DistinctCycleLengths.V2K14LedgerCells05
public import Mathlib.Tactic.Eval

/-! Direct comparison with original register transitions. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem digits00 : scanDigits occupation 0 cells0 =
    some ((occupation >>> 24576),0) := by decide +kernel

theorem digits01 : scanDigits (occupation >>> 24576) 0 cells1 =
    some ((occupation >>> 49152),0) := by decide +kernel

theorem digits02 : scanDigits (occupation >>> 49152) 0 cells2 =
    some ((occupation >>> 73728),0) := by decide +kernel

theorem digits03 : scanDigits (occupation >>> 73728) 0 cells3 =
    some ((occupation >>> 98304),93028959211704942802910) := by decide +kernel

theorem digits04 : scanDigits (occupation >>> 98304) 93028959211704942802910 cells4 =
    some ((occupation >>> 122880),99947161236189904281623) := by decide +kernel

theorem digits05 : scanDigits (occupation >>> 122880) 99947161236189904281623 cells5 =
    some ((occupation >>> 147456),97594700661444834978080) := by decide +kernel

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram
