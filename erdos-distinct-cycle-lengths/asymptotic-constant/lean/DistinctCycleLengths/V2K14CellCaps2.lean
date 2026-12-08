module
public import DistinctCycleLengths.V2K14LedgerCells32
public import DistinctCycleLengths.V2K14LedgerCells33
public import DistinctCycleLengths.V2K14LedgerCells34
public import DistinctCycleLengths.V2K14LedgerCells35
public import DistinctCycleLengths.V2K14LedgerCells36
public import DistinctCycleLengths.V2K14LedgerCells37
public import DistinctCycleLengths.V2K14LedgerCells38
public import DistinctCycleLengths.V2K14LedgerCells39
public import DistinctCycleLengths.V2K14LedgerCells40
public import DistinctCycleLengths.V2K14LedgerCells41
public import DistinctCycleLengths.V2K14LedgerCells42
public import DistinctCycleLengths.V2K14LedgerCells43
public import DistinctCycleLengths.V2K14LedgerCells44
public import DistinctCycleLengths.V2K14LedgerCells45
public import DistinctCycleLengths.V2K14LedgerCells46
public import DistinctCycleLengths.V2K14LedgerCells47

/-! Width and upper residual checks on the original integer cells. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger

theorem cellLimits32 : cells32.length = 256 ∧
    cells32.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits33 : cells33.length = 256 ∧
    cells33.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits34 : cells34.length = 256 ∧
    cells34.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits35 : cells35.length = 256 ∧
    cells35.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits36 : cells36.length = 256 ∧
    cells36.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits37 : cells37.length = 256 ∧
    cells37.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits38 : cells38.length = 256 ∧
    cells38.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits39 : cells39.length = 256 ∧
    cells39.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits40 : cells40.length = 256 ∧
    cells40.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits41 : cells41.length = 256 ∧
    cells41.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits42 : cells42.length = 256 ∧
    cells42.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits43 : cells43.length = 256 ∧
    cells43.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits44 : cells44.length = 256 ∧
    cells44.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits45 : cells45.length = 256 ∧
    cells45.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits46 : cells46.length = 256 ∧
    cells46.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits47 : cells47.length = 256 ∧
    cells47.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel

end DistinctCycleLengths.V2K14.Ledger
