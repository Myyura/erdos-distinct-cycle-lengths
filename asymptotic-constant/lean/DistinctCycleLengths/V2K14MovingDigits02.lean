module
public import DistinctCycleLengths.V2K14MovingOccupationTarget
public import DistinctCycleLengths.V2K14LedgerCells12
public import DistinctCycleLengths.V2K14LedgerCells13
public import DistinctCycleLengths.V2K14LedgerCells14
public import DistinctCycleLengths.V2K14LedgerCells15
public import DistinctCycleLengths.V2K14LedgerCells16
public import DistinctCycleLengths.V2K14LedgerCells17
public import Mathlib.Tactic.Eval

/-! Direct comparison with original register transitions. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem digits12 : scanDigits (occupation >>> 294912) 95925430635503990123973 cells12 =
    some ((occupation >>> 319488),95861652834350375389672) := by decide +kernel

theorem digits13 : scanDigits (occupation >>> 319488) 95861652834350375389672 cells13 =
    some ((occupation >>> 344064),84098412421143460526879) := by decide +kernel

theorem digits14 : scanDigits (occupation >>> 344064) 84098412421143460526879 cells14 =
    some ((occupation >>> 368640),80525228550001327134728) := by decide +kernel

theorem digits15 : scanDigits (occupation >>> 368640) 80525228550001327134728 cells15 =
    some ((occupation >>> 393216),63561678308814562456564) := by decide +kernel

theorem digits16 : scanDigits (occupation >>> 393216) 63561678308814562456564 cells16 =
    some ((occupation >>> 417792),41097771393372113198108) := by decide +kernel

theorem digits17 : scanDigits (occupation >>> 417792) 41097771393372113198108 cells17 =
    some ((occupation >>> 442368),30094769101523448612038) := by decide +kernel

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram
