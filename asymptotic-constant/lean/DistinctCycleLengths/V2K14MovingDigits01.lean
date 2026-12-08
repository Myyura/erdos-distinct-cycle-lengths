module
public import DistinctCycleLengths.V2K14MovingOccupationTarget
public import DistinctCycleLengths.V2K14LedgerCells06
public import DistinctCycleLengths.V2K14LedgerCells07
public import DistinctCycleLengths.V2K14LedgerCells08
public import DistinctCycleLengths.V2K14LedgerCells09
public import DistinctCycleLengths.V2K14LedgerCells10
public import DistinctCycleLengths.V2K14LedgerCells11
public import Mathlib.Tactic.Eval

/-! Direct comparison with original register transitions. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem digits06 : scanDigits (occupation >>> 147456) 97594700661444834978080 cells6 =
    some ((occupation >>> 172032),94830625801845644363035) := by decide +kernel

theorem digits07 : scanDigits (occupation >>> 172032) 94830625801845644363035 cells7 =
    some ((occupation >>> 196608),96514711219545715557386) := by decide +kernel

theorem digits08 : scanDigits (occupation >>> 196608) 96514711219545715557386 cells8 =
    some ((occupation >>> 221184),78708853461490986546417) := by decide +kernel

theorem digits09 : scanDigits (occupation >>> 221184) 78708853461490986546417 cells9 =
    some ((occupation >>> 245760),85305460737111149009653) := by decide +kernel

theorem digits10 : scanDigits (occupation >>> 245760) 85305460737111149009653 cells10 =
    some ((occupation >>> 270336),87695147823612073159654) := by decide +kernel

theorem digits11 : scanDigits (occupation >>> 270336) 87695147823612073159654 cells11 =
    some ((occupation >>> 294912),95925430635503990123973) := by decide +kernel

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram
