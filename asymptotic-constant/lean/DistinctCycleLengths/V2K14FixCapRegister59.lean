module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells59

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage59 (i : Nat) : Nat := (capPage59[i%256]?).getD 0

private theorem subCap59_0 : readsCaps readCapPage59 15104 ((cells59.drop 0).take 16) = some 15120 :=
  by decide +kernel
private theorem subCap59_16 : readsCaps readCapPage59 15120 ((cells59.drop 16).take 16) = some 15136 :=
  by decide +kernel
private theorem subCap59_32 : readsCaps readCapPage59 15136 ((cells59.drop 32).take 16) = some 15152 :=
  by decide +kernel
private theorem subCap59_48 : readsCaps readCapPage59 15152 ((cells59.drop 48).take 16) = some 15168 :=
  by decide +kernel
private theorem subCap59_64 : readsCaps readCapPage59 15168 ((cells59.drop 64).take 16) = some 15184 :=
  by decide +kernel
private theorem subCap59_80 : readsCaps readCapPage59 15184 ((cells59.drop 80).take 16) = some 15200 :=
  by decide +kernel
private theorem subCap59_96 : readsCaps readCapPage59 15200 ((cells59.drop 96).take 16) = some 15216 :=
  by decide +kernel
private theorem subCap59_112 : readsCaps readCapPage59 15216 ((cells59.drop 112).take 16) = some 15232 :=
  by decide +kernel
private theorem subCap59_128 : readsCaps readCapPage59 15232 ((cells59.drop 128).take 16) = some 15248 :=
  by decide +kernel
private theorem subCap59_144 : readsCaps readCapPage59 15248 ((cells59.drop 144).take 16) = some 15264 :=
  by decide +kernel
private theorem subCap59_160 : readsCaps readCapPage59 15264 ((cells59.drop 160).take 16) = some 15280 :=
  by decide +kernel
private theorem subCap59_176 : readsCaps readCapPage59 15280 ((cells59.drop 176).take 16) = some 15296 :=
  by decide +kernel
private theorem subCap59_192 : readsCaps readCapPage59 15296 ((cells59.drop 192).take 16) = some 15312 :=
  by decide +kernel
private theorem subCap59_208 : readsCaps readCapPage59 15312 ((cells59.drop 208).take 16) = some 15328 :=
  by decide +kernel
private theorem subCap59_224 : readsCaps readCapPage59 15328 ((cells59.drop 224).take 16) = some 15344 :=
  by decide +kernel
private theorem subCap59_240 : readsCaps readCapPage59 15344 ((cells59.drop 240).take 16) = some 15360 :=
  by decide +kernel
theorem registeredCap59 : readsCaps capLookup 15104 cells59 = some 15360 := by
  apply reads_congr readCapPage59 capLookup
  · intro i lo hi
    have len : cells59.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=59 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage59 15104 (cells59.drop 0) = some 15360
    apply reads_split _ _ _ _ 0 16 _ subCap59_0
    apply reads_split _ _ _ _ 16 16 _ subCap59_16
    apply reads_split _ _ _ _ 32 16 _ subCap59_32
    apply reads_split _ _ _ _ 48 16 _ subCap59_48
    apply reads_split _ _ _ _ 64 16 _ subCap59_64
    apply reads_split _ _ _ _ 80 16 _ subCap59_80
    apply reads_split _ _ _ _ 96 16 _ subCap59_96
    apply reads_split _ _ _ _ 112 16 _ subCap59_112
    apply reads_split _ _ _ _ 128 16 _ subCap59_128
    apply reads_split _ _ _ _ 144 16 _ subCap59_144
    apply reads_split _ _ _ _ 160 16 _ subCap59_160
    apply reads_split _ _ _ _ 176 16 _ subCap59_176
    apply reads_split _ _ _ _ 192 16 _ subCap59_192
    apply reads_split _ _ _ _ 208 16 _ subCap59_208
    apply reads_split _ _ _ _ 224 16 _ subCap59_224
    apply reads_split _ _ _ _ 240 16 _ subCap59_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
