module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells13

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage13 (i : Nat) : Nat := (capPage13[i%256]?).getD 0

private theorem subCap13_0 : readsCaps readCapPage13 3328 ((cells13.drop 0).take 16) = some 3344 :=
  by decide +kernel
private theorem subCap13_16 : readsCaps readCapPage13 3344 ((cells13.drop 16).take 16) = some 3360 :=
  by decide +kernel
private theorem subCap13_32 : readsCaps readCapPage13 3360 ((cells13.drop 32).take 16) = some 3376 :=
  by decide +kernel
private theorem subCap13_48 : readsCaps readCapPage13 3376 ((cells13.drop 48).take 16) = some 3392 :=
  by decide +kernel
private theorem subCap13_64 : readsCaps readCapPage13 3392 ((cells13.drop 64).take 16) = some 3408 :=
  by decide +kernel
private theorem subCap13_80 : readsCaps readCapPage13 3408 ((cells13.drop 80).take 16) = some 3424 :=
  by decide +kernel
private theorem subCap13_96 : readsCaps readCapPage13 3424 ((cells13.drop 96).take 16) = some 3440 :=
  by decide +kernel
private theorem subCap13_112 : readsCaps readCapPage13 3440 ((cells13.drop 112).take 16) = some 3456 :=
  by decide +kernel
private theorem subCap13_128 : readsCaps readCapPage13 3456 ((cells13.drop 128).take 16) = some 3472 :=
  by decide +kernel
private theorem subCap13_144 : readsCaps readCapPage13 3472 ((cells13.drop 144).take 16) = some 3488 :=
  by decide +kernel
private theorem subCap13_160 : readsCaps readCapPage13 3488 ((cells13.drop 160).take 16) = some 3504 :=
  by decide +kernel
private theorem subCap13_176 : readsCaps readCapPage13 3504 ((cells13.drop 176).take 16) = some 3520 :=
  by decide +kernel
private theorem subCap13_192 : readsCaps readCapPage13 3520 ((cells13.drop 192).take 16) = some 3536 :=
  by decide +kernel
private theorem subCap13_208 : readsCaps readCapPage13 3536 ((cells13.drop 208).take 16) = some 3552 :=
  by decide +kernel
private theorem subCap13_224 : readsCaps readCapPage13 3552 ((cells13.drop 224).take 16) = some 3568 :=
  by decide +kernel
private theorem subCap13_240 : readsCaps readCapPage13 3568 ((cells13.drop 240).take 16) = some 3584 :=
  by decide +kernel
theorem registeredCap13 : readsCaps capLookup 3328 cells13 = some 3584 := by
  apply reads_congr readCapPage13 capLookup
  · intro i lo hi
    have len : cells13.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=13 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage13 3328 (cells13.drop 0) = some 3584
    apply reads_split _ _ _ _ 0 16 _ subCap13_0
    apply reads_split _ _ _ _ 16 16 _ subCap13_16
    apply reads_split _ _ _ _ 32 16 _ subCap13_32
    apply reads_split _ _ _ _ 48 16 _ subCap13_48
    apply reads_split _ _ _ _ 64 16 _ subCap13_64
    apply reads_split _ _ _ _ 80 16 _ subCap13_80
    apply reads_split _ _ _ _ 96 16 _ subCap13_96
    apply reads_split _ _ _ _ 112 16 _ subCap13_112
    apply reads_split _ _ _ _ 128 16 _ subCap13_128
    apply reads_split _ _ _ _ 144 16 _ subCap13_144
    apply reads_split _ _ _ _ 160 16 _ subCap13_160
    apply reads_split _ _ _ _ 176 16 _ subCap13_176
    apply reads_split _ _ _ _ 192 16 _ subCap13_192
    apply reads_split _ _ _ _ 208 16 _ subCap13_208
    apply reads_split _ _ _ _ 224 16 _ subCap13_224
    apply reads_split _ _ _ _ 240 16 _ subCap13_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
