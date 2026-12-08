module
public import DistinctCycleLengths.V2K14CertifiedLedger
public import DistinctCycleLengths.V2K14CellCaps0
public import DistinctCycleLengths.V2K14CellCaps1
public import DistinctCycleLengths.V2K14CellCaps2
public import DistinctCycleLengths.V2K14CellCaps3

/-! The actual length of the register and the bound on its fixed residual entries. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger

theorem cell_count : cells.length = 15365 := by
  simp only [cells,List.length_append,cellLimits0.1,cellLimits1.1,cellLimits2.1,cellLimits3.1,cellLimits4.1,cellLimits5.1,cellLimits6.1,cellLimits7.1,cellLimits8.1,cellLimits9.1,cellLimits10.1,cellLimits11.1,cellLimits12.1,cellLimits13.1,cellLimits14.1,cellLimits15.1,cellLimits16.1,cellLimits17.1,cellLimits18.1,cellLimits19.1,cellLimits20.1,cellLimits21.1,cellLimits22.1,cellLimits23.1,cellLimits24.1,cellLimits25.1,cellLimits26.1,cellLimits27.1,cellLimits28.1,cellLimits29.1,cellLimits30.1,cellLimits31.1,cellLimits32.1,cellLimits33.1,cellLimits34.1,cellLimits35.1,cellLimits36.1,cellLimits37.1,cellLimits38.1,cellLimits39.1,cellLimits40.1,cellLimits41.1,cellLimits42.1,cellLimits43.1,cellLimits44.1,cellLimits45.1,cellLimits46.1,cellLimits47.1,cellLimits48.1,cellLimits49.1,cellLimits50.1,cellLimits51.1,cellLimits52.1,cellLimits53.1,cellLimits54.1,cellLimits55.1,cellLimits56.1,cellLimits57.1,cellLimits58.1,cellLimits59.1,cellLimits60.1]

theorem cell_residual_le : cells.all (fun p => decide (p.2 ≤ 10^23)) = true := by
  simp only [cells,List.all_append,cellLimits0.2,cellLimits1.2,cellLimits2.2,cellLimits3.2,cellLimits4.2,cellLimits5.2,cellLimits6.2,cellLimits7.2,cellLimits8.2,cellLimits9.2,cellLimits10.2,cellLimits11.2,cellLimits12.2,cellLimits13.2,cellLimits14.2,cellLimits15.2,cellLimits16.2,cellLimits17.2,cellLimits18.2,cellLimits19.2,cellLimits20.2,cellLimits21.2,cellLimits22.2,cellLimits23.2,cellLimits24.2,cellLimits25.2,cellLimits26.2,cellLimits27.2,cellLimits28.2,cellLimits29.2,cellLimits30.2,cellLimits31.2,cellLimits32.2,cellLimits33.2,cellLimits34.2,cellLimits35.2,cellLimits36.2,cellLimits37.2,cellLimits38.2,cellLimits39.2,cellLimits40.2,cellLimits41.2,cellLimits42.2,cellLimits43.2,cellLimits44.2,cellLimits45.2,cellLimits46.2,cellLimits47.2,cellLimits48.2,cellLimits49.2,cellLimits50.2,cellLimits51.2,cellLimits52.2,cellLimits53.2,cellLimits54.2,cellLimits55.2,cellLimits56.2,cellLimits57.2,cellLimits58.2,cellLimits59.2,cellLimits60.2,Bool.and_self]

end DistinctCycleLengths.V2K14.Ledger
