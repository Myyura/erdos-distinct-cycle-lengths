module
public import DistinctCycleLengths.V2K14MovingOccupationTarget
public import DistinctCycleLengths.V2K14LedgerCells18
public import DistinctCycleLengths.V2K14LedgerCells19
public import DistinctCycleLengths.V2K14LedgerCells20
public import DistinctCycleLengths.V2K14LedgerCells21
public import DistinctCycleLengths.V2K14LedgerCells22
public import DistinctCycleLengths.V2K14LedgerCells23
public import Mathlib.Tactic.Eval

/-! Direct comparison with original register transitions. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem digits18 : scanDigits (occupation >>> 442368) 30094769101523448612038 cells18 =
    some ((occupation >>> 466944),25657053431366066228427) := by decide +kernel

theorem digits19 : scanDigits (occupation >>> 466944) 25657053431366066228427 cells19 =
    some ((occupation >>> 491520),18406804268854484399975) := by decide +kernel

theorem digits20 : scanDigits (occupation >>> 491520) 18406804268854484399975 cells20 =
    some ((occupation >>> 516096),10255840078266536472684) := by decide +kernel

theorem digits21 : scanDigits (occupation >>> 516096) 10255840078266536472684 cells21 =
    some ((occupation >>> 540672),8863882554416169598577) := by decide +kernel

theorem digits22 : scanDigits (occupation >>> 540672) 8863882554416169598577 cells22 =
    some ((occupation >>> 565248),1612234323309481331880) := by decide +kernel

theorem digits23 : scanDigits (occupation >>> 565248) 1612234323309481331880 cells23 =
    some ((occupation >>> 589824),1014791282779395818161) := by decide +kernel

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram
