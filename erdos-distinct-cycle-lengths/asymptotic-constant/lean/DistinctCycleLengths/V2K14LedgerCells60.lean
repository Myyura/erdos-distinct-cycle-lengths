module
public import DistinctCycleLengths.V2K14Ledger

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger
def cells60 : List (ℤ × ℤ) := [
  (0,100000000000000000000000),
  (0,100000000000000000000000),
  (0,100000000000000000000000),
  (0,100000000000000000000000),
  (0,100000000000000000000000)]
theorem cellsOK60 : Scan 0 cells60 0 := by decide +kernel

end DistinctCycleLengths.V2K14.Ledger
