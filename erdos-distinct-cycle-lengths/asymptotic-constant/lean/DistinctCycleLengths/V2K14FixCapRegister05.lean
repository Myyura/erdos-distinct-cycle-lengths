module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells05

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage5 (i : Nat) : Nat := (capPage5[i%256]?).getD 0

private theorem subCap5_0 : readsCaps readCapPage5 1280 ((cells5.drop 0).take 16) = some 1296 :=
  by decide +kernel
private theorem subCap5_16 : readsCaps readCapPage5 1296 ((cells5.drop 16).take 16) = some 1312 :=
  by decide +kernel
private theorem subCap5_32 : readsCaps readCapPage5 1312 ((cells5.drop 32).take 16) = some 1328 :=
  by decide +kernel
private theorem subCap5_48 : readsCaps readCapPage5 1328 ((cells5.drop 48).take 16) = some 1344 :=
  by decide +kernel
private theorem subCap5_64 : readsCaps readCapPage5 1344 ((cells5.drop 64).take 16) = some 1360 :=
  by decide +kernel
private theorem subCap5_80 : readsCaps readCapPage5 1360 ((cells5.drop 80).take 16) = some 1376 :=
  by decide +kernel
private theorem subCap5_96 : readsCaps readCapPage5 1376 ((cells5.drop 96).take 16) = some 1392 :=
  by decide +kernel
private theorem subCap5_112 : readsCaps readCapPage5 1392 ((cells5.drop 112).take 16) = some 1408 :=
  by decide +kernel
private theorem subCap5_128 : readsCaps readCapPage5 1408 ((cells5.drop 128).take 16) = some 1424 :=
  by decide +kernel
private theorem subCap5_144 : readsCaps readCapPage5 1424 ((cells5.drop 144).take 16) = some 1440 :=
  by decide +kernel
private theorem subCap5_160 : readsCaps readCapPage5 1440 ((cells5.drop 160).take 16) = some 1456 :=
  by decide +kernel
private theorem subCap5_176 : readsCaps readCapPage5 1456 ((cells5.drop 176).take 16) = some 1472 :=
  by decide +kernel
private theorem subCap5_192 : readsCaps readCapPage5 1472 ((cells5.drop 192).take 16) = some 1488 :=
  by decide +kernel
private theorem subCap5_208 : readsCaps readCapPage5 1488 ((cells5.drop 208).take 16) = some 1504 :=
  by decide +kernel
private theorem subCap5_224 : readsCaps readCapPage5 1504 ((cells5.drop 224).take 16) = some 1520 :=
  by decide +kernel
private theorem subCap5_240 : readsCaps readCapPage5 1520 ((cells5.drop 240).take 16) = some 1536 :=
  by decide +kernel
theorem registeredCap5 : readsCaps capLookup 1280 cells5 = some 1536 := by
  apply reads_congr readCapPage5 capLookup
  · intro i lo hi
    have len : cells5.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=5 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage5 1280 (cells5.drop 0) = some 1536
    apply reads_split _ _ _ _ 0 16 _ subCap5_0
    apply reads_split _ _ _ _ 16 16 _ subCap5_16
    apply reads_split _ _ _ _ 32 16 _ subCap5_32
    apply reads_split _ _ _ _ 48 16 _ subCap5_48
    apply reads_split _ _ _ _ 64 16 _ subCap5_64
    apply reads_split _ _ _ _ 80 16 _ subCap5_80
    apply reads_split _ _ _ _ 96 16 _ subCap5_96
    apply reads_split _ _ _ _ 112 16 _ subCap5_112
    apply reads_split _ _ _ _ 128 16 _ subCap5_128
    apply reads_split _ _ _ _ 144 16 _ subCap5_144
    apply reads_split _ _ _ _ 160 16 _ subCap5_160
    apply reads_split _ _ _ _ 176 16 _ subCap5_176
    apply reads_split _ _ _ _ 192 16 _ subCap5_192
    apply reads_split _ _ _ _ 208 16 _ subCap5_208
    apply reads_split _ _ _ _ 224 16 _ subCap5_224
    apply reads_split _ _ _ _ 240 16 _ subCap5_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
