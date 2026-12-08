module
public import DistinctCycleLengths.V2K14LedgerCells00
public import DistinctCycleLengths.V2K14LedgerCells01
public import DistinctCycleLengths.V2K14LedgerCells02
public import DistinctCycleLengths.V2K14LedgerCells03
public import DistinctCycleLengths.V2K14LedgerCells04
public import DistinctCycleLengths.V2K14LedgerCells05
public import DistinctCycleLengths.V2K14LedgerCells06
public import DistinctCycleLengths.V2K14LedgerCells07
public import DistinctCycleLengths.V2K14LedgerCells08
public import DistinctCycleLengths.V2K14LedgerCells09
public import DistinctCycleLengths.V2K14LedgerCells10
public import DistinctCycleLengths.V2K14LedgerCells11
public import DistinctCycleLengths.V2K14LedgerCells12
public import DistinctCycleLengths.V2K14LedgerCells13
public import DistinctCycleLengths.V2K14LedgerCells14
public import DistinctCycleLengths.V2K14LedgerCells15

/-! Width and upper residual checks on the original integer cells. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger

theorem cellLimits0 : cells0.length = 256 ∧
    cells0.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits1 : cells1.length = 256 ∧
    cells1.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits2 : cells2.length = 256 ∧
    cells2.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits3 : cells3.length = 256 ∧
    cells3.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits4 : cells4.length = 256 ∧
    cells4.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits5 : cells5.length = 256 ∧
    cells5.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits6 : cells6.length = 256 ∧
    cells6.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits7 : cells7.length = 256 ∧
    cells7.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits8 : cells8.length = 256 ∧
    cells8.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits9 : cells9.length = 256 ∧
    cells9.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits10 : cells10.length = 256 ∧
    cells10.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits11 : cells11.length = 256 ∧
    cells11.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits12 : cells12.length = 256 ∧
    cells12.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits13 : cells13.length = 256 ∧
    cells13.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits14 : cells14.length = 256 ∧
    cells14.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel
theorem cellLimits15 : cells15.length = 256 ∧
    cells15.all (fun p => decide (p.2 ≤ 10^23)) = true := by decide +kernel

end DistinctCycleLengths.V2K14.Ledger
