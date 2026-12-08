module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells60

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage60 (i : Nat) : Nat := (capPage60[i%256]?).getD 0

private theorem subCap60_0 : readsCaps readCapPage60 15360 ((cells60.drop 0).take 5) = some 15365 :=
  by decide +kernel
theorem registeredCap60 : readsCaps capLookup 15360 cells60 = some 15365 := by
  apply reads_congr readCapPage60 capLookup
  · intro i lo hi
    have len : cells60.length=5 := by decide +kernel
    rw [len] at hi
    have page : i/256=60 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage60 15360 (cells60.drop 0) = some 15365
    apply reads_split _ _ _ _ 0 5 _ subCap60_0
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
