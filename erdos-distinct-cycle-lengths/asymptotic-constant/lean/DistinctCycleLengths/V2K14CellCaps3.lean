module
public import DistinctCycleLengths.V2K14LedgerCells48
public import DistinctCycleLengths.V2K14LedgerCells49
public import DistinctCycleLengths.V2K14LedgerCells50
public import DistinctCycleLengths.V2K14LedgerCells51
public import DistinctCycleLengths.V2K14LedgerCells52
public import DistinctCycleLengths.V2K14LedgerCells53
public import DistinctCycleLengths.V2K14LedgerCells54
public import DistinctCycleLengths.V2K14LedgerCells55
public import DistinctCycleLengths.V2K14LedgerCells56
public import DistinctCycleLengths.V2K14LedgerCells57
public import DistinctCycleLengths.V2K14LedgerCells58
public import DistinctCycleLengths.V2K14LedgerCells59
public import DistinctCycleLengths.V2K14LedgerCells60

/-! Width and upper residual checks on the original integer cells. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger

theorem cellLimits48 : cells48.length = 256 ∧
    cells48.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits49 : cells49.length = 256 ∧
    cells49.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits50 : cells50.length = 256 ∧
    cells50.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits51 : cells51.length = 256 ∧
    cells51.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits52 : cells52.length = 256 ∧
    cells52.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits53 : cells53.length = 256 ∧
    cells53.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits54 : cells54.length = 256 ∧
    cells54.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits55 : cells55.length = 256 ∧
    cells55.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits56 : cells56.length = 256 ∧
    cells56.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits57 : cells57.length = 256 ∧
    cells57.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits58 : cells58.length = 256 ∧
    cells58.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits59 : cells59.length = 256 ∧
    cells59.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits60 : cells60.length = 5 ∧
    cells60.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel

end DistinctCycleLengths.V2K14.Ledger
