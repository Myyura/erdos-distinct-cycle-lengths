module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells52

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage52 (i : Nat) : Nat := (capPage52[i%256]?).getD 0

private theorem subCap52_0 : readsCaps readCapPage52 13312 ((cells52.drop 0).take 16) = some 13328 :=
  by decide +kernel
private theorem subCap52_16 : readsCaps readCapPage52 13328 ((cells52.drop 16).take 16) = some 13344 :=
  by decide +kernel
private theorem subCap52_32 : readsCaps readCapPage52 13344 ((cells52.drop 32).take 16) = some 13360 :=
  by decide +kernel
private theorem subCap52_48 : readsCaps readCapPage52 13360 ((cells52.drop 48).take 16) = some 13376 :=
  by decide +kernel
private theorem subCap52_64 : readsCaps readCapPage52 13376 ((cells52.drop 64).take 16) = some 13392 :=
  by decide +kernel
private theorem subCap52_80 : readsCaps readCapPage52 13392 ((cells52.drop 80).take 16) = some 13408 :=
  by decide +kernel
private theorem subCap52_96 : readsCaps readCapPage52 13408 ((cells52.drop 96).take 16) = some 13424 :=
  by decide +kernel
private theorem subCap52_112 : readsCaps readCapPage52 13424 ((cells52.drop 112).take 16) = some 13440 :=
  by decide +kernel
private theorem subCap52_128 : readsCaps readCapPage52 13440 ((cells52.drop 128).take 16) = some 13456 :=
  by decide +kernel
private theorem subCap52_144 : readsCaps readCapPage52 13456 ((cells52.drop 144).take 16) = some 13472 :=
  by decide +kernel
private theorem subCap52_160 : readsCaps readCapPage52 13472 ((cells52.drop 160).take 16) = some 13488 :=
  by decide +kernel
private theorem subCap52_176 : readsCaps readCapPage52 13488 ((cells52.drop 176).take 16) = some 13504 :=
  by decide +kernel
private theorem subCap52_192 : readsCaps readCapPage52 13504 ((cells52.drop 192).take 16) = some 13520 :=
  by decide +kernel
private theorem subCap52_208 : readsCaps readCapPage52 13520 ((cells52.drop 208).take 16) = some 13536 :=
  by decide +kernel
private theorem subCap52_224 : readsCaps readCapPage52 13536 ((cells52.drop 224).take 16) = some 13552 :=
  by decide +kernel
private theorem subCap52_240 : readsCaps readCapPage52 13552 ((cells52.drop 240).take 16) = some 13568 :=
  by decide +kernel
theorem registeredCap52 : readsCaps capLookup 13312 cells52 = some 13568 := by
  apply reads_congr readCapPage52 capLookup
  · intro i lo hi
    have len : cells52.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=52 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage52 13312 (cells52.drop 0) = some 13568
    apply reads_split _ _ _ _ 0 16 _ subCap52_0
    apply reads_split _ _ _ _ 16 16 _ subCap52_16
    apply reads_split _ _ _ _ 32 16 _ subCap52_32
    apply reads_split _ _ _ _ 48 16 _ subCap52_48
    apply reads_split _ _ _ _ 64 16 _ subCap52_64
    apply reads_split _ _ _ _ 80 16 _ subCap52_80
    apply reads_split _ _ _ _ 96 16 _ subCap52_96
    apply reads_split _ _ _ _ 112 16 _ subCap52_112
    apply reads_split _ _ _ _ 128 16 _ subCap52_128
    apply reads_split _ _ _ _ 144 16 _ subCap52_144
    apply reads_split _ _ _ _ 160 16 _ subCap52_160
    apply reads_split _ _ _ _ 176 16 _ subCap52_176
    apply reads_split _ _ _ _ 192 16 _ subCap52_192
    apply reads_split _ _ _ _ 208 16 _ subCap52_208
    apply reads_split _ _ _ _ 224 16 _ subCap52_224
    apply reads_split _ _ _ _ 240 16 _ subCap52_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
