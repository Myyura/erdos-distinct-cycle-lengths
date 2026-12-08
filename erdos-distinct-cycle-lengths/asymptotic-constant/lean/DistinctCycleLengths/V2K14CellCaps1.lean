module
public import DistinctCycleLengths.V2K14LedgerCells16
public import DistinctCycleLengths.V2K14LedgerCells17
public import DistinctCycleLengths.V2K14LedgerCells18
public import DistinctCycleLengths.V2K14LedgerCells19
public import DistinctCycleLengths.V2K14LedgerCells20
public import DistinctCycleLengths.V2K14LedgerCells21
public import DistinctCycleLengths.V2K14LedgerCells22
public import DistinctCycleLengths.V2K14LedgerCells23
public import DistinctCycleLengths.V2K14LedgerCells24
public import DistinctCycleLengths.V2K14LedgerCells25
public import DistinctCycleLengths.V2K14LedgerCells26
public import DistinctCycleLengths.V2K14LedgerCells27
public import DistinctCycleLengths.V2K14LedgerCells28
public import DistinctCycleLengths.V2K14LedgerCells29
public import DistinctCycleLengths.V2K14LedgerCells30
public import DistinctCycleLengths.V2K14LedgerCells31

/-! Width and upper residual checks on the original integer cells. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger

theorem cellLimits16 : cells16.length = 256 ∧
    cells16.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits17 : cells17.length = 256 ∧
    cells17.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits18 : cells18.length = 256 ∧
    cells18.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits19 : cells19.length = 256 ∧
    cells19.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits20 : cells20.length = 256 ∧
    cells20.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits21 : cells21.length = 256 ∧
    cells21.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits22 : cells22.length = 256 ∧
    cells22.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits23 : cells23.length = 256 ∧
    cells23.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits24 : cells24.length = 256 ∧
    cells24.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits25 : cells25.length = 256 ∧
    cells25.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits26 : cells26.length = 256 ∧
    cells26.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits27 : cells27.length = 256 ∧
    cells27.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits28 : cells28.length = 256 ∧
    cells28.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits29 : cells29.length = 256 ∧
    cells29.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits30 : cells30.length = 256 ∧
    cells30.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits31 : cells31.length = 256 ∧
    cells31.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel

end DistinctCycleLengths.V2K14.Ledger
