module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells50

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage50 (i : Nat) : Nat := (capPage50[i%256]?).getD 0

private theorem subCap50_0 : readsCaps readCapPage50 12800 ((cells50.drop 0).take 16) = some 12816 :=
  by decide +kernel
private theorem subCap50_16 : readsCaps readCapPage50 12816 ((cells50.drop 16).take 16) = some 12832 :=
  by decide +kernel
private theorem subCap50_32 : readsCaps readCapPage50 12832 ((cells50.drop 32).take 16) = some 12848 :=
  by decide +kernel
private theorem subCap50_48 : readsCaps readCapPage50 12848 ((cells50.drop 48).take 16) = some 12864 :=
  by decide +kernel
private theorem subCap50_64 : readsCaps readCapPage50 12864 ((cells50.drop 64).take 16) = some 12880 :=
  by decide +kernel
private theorem subCap50_80 : readsCaps readCapPage50 12880 ((cells50.drop 80).take 16) = some 12896 :=
  by decide +kernel
private theorem subCap50_96 : readsCaps readCapPage50 12896 ((cells50.drop 96).take 16) = some 12912 :=
  by decide +kernel
private theorem subCap50_112 : readsCaps readCapPage50 12912 ((cells50.drop 112).take 16) = some 12928 :=
  by decide +kernel
private theorem subCap50_128 : readsCaps readCapPage50 12928 ((cells50.drop 128).take 16) = some 12944 :=
  by decide +kernel
private theorem subCap50_144 : readsCaps readCapPage50 12944 ((cells50.drop 144).take 16) = some 12960 :=
  by decide +kernel
private theorem subCap50_160 : readsCaps readCapPage50 12960 ((cells50.drop 160).take 16) = some 12976 :=
  by decide +kernel
private theorem subCap50_176 : readsCaps readCapPage50 12976 ((cells50.drop 176).take 16) = some 12992 :=
  by decide +kernel
private theorem subCap50_192 : readsCaps readCapPage50 12992 ((cells50.drop 192).take 16) = some 13008 :=
  by decide +kernel
private theorem subCap50_208 : readsCaps readCapPage50 13008 ((cells50.drop 208).take 16) = some 13024 :=
  by decide +kernel
private theorem subCap50_224 : readsCaps readCapPage50 13024 ((cells50.drop 224).take 16) = some 13040 :=
  by decide +kernel
private theorem subCap50_240 : readsCaps readCapPage50 13040 ((cells50.drop 240).take 16) = some 13056 :=
  by decide +kernel
theorem registeredCap50 : readsCaps capLookup 12800 cells50 = some 13056 := by
  apply reads_congr readCapPage50 capLookup
  · intro i lo hi
    have len : cells50.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=50 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage50 12800 (cells50.drop 0) = some 13056
    apply reads_split _ _ _ _ 0 16 _ subCap50_0
    apply reads_split _ _ _ _ 16 16 _ subCap50_16
    apply reads_split _ _ _ _ 32 16 _ subCap50_32
    apply reads_split _ _ _ _ 48 16 _ subCap50_48
    apply reads_split _ _ _ _ 64 16 _ subCap50_64
    apply reads_split _ _ _ _ 80 16 _ subCap50_80
    apply reads_split _ _ _ _ 96 16 _ subCap50_96
    apply reads_split _ _ _ _ 112 16 _ subCap50_112
    apply reads_split _ _ _ _ 128 16 _ subCap50_128
    apply reads_split _ _ _ _ 144 16 _ subCap50_144
    apply reads_split _ _ _ _ 160 16 _ subCap50_160
    apply reads_split _ _ _ _ 176 16 _ subCap50_176
    apply reads_split _ _ _ _ 192 16 _ subCap50_192
    apply reads_split _ _ _ _ 208 16 _ subCap50_208
    apply reads_split _ _ _ _ 224 16 _ subCap50_224
    apply reads_split _ _ _ _ 240 16 _ subCap50_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
