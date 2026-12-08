module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells44

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage44 (i : Nat) : Nat := (capPage44[i%256]?).getD 0

private theorem subCap44_0 : readsCaps readCapPage44 11264 ((cells44.drop 0).take 16) = some 11280 :=
  by decide +kernel
private theorem subCap44_16 : readsCaps readCapPage44 11280 ((cells44.drop 16).take 16) = some 11296 :=
  by decide +kernel
private theorem subCap44_32 : readsCaps readCapPage44 11296 ((cells44.drop 32).take 16) = some 11312 :=
  by decide +kernel
private theorem subCap44_48 : readsCaps readCapPage44 11312 ((cells44.drop 48).take 16) = some 11328 :=
  by decide +kernel
private theorem subCap44_64 : readsCaps readCapPage44 11328 ((cells44.drop 64).take 16) = some 11344 :=
  by decide +kernel
private theorem subCap44_80 : readsCaps readCapPage44 11344 ((cells44.drop 80).take 16) = some 11360 :=
  by decide +kernel
private theorem subCap44_96 : readsCaps readCapPage44 11360 ((cells44.drop 96).take 16) = some 11376 :=
  by decide +kernel
private theorem subCap44_112 : readsCaps readCapPage44 11376 ((cells44.drop 112).take 16) = some 11392 :=
  by decide +kernel
private theorem subCap44_128 : readsCaps readCapPage44 11392 ((cells44.drop 128).take 16) = some 11408 :=
  by decide +kernel
private theorem subCap44_144 : readsCaps readCapPage44 11408 ((cells44.drop 144).take 16) = some 11424 :=
  by decide +kernel
private theorem subCap44_160 : readsCaps readCapPage44 11424 ((cells44.drop 160).take 16) = some 11440 :=
  by decide +kernel
private theorem subCap44_176 : readsCaps readCapPage44 11440 ((cells44.drop 176).take 16) = some 11456 :=
  by decide +kernel
private theorem subCap44_192 : readsCaps readCapPage44 11456 ((cells44.drop 192).take 16) = some 11472 :=
  by decide +kernel
private theorem subCap44_208 : readsCaps readCapPage44 11472 ((cells44.drop 208).take 16) = some 11488 :=
  by decide +kernel
private theorem subCap44_224 : readsCaps readCapPage44 11488 ((cells44.drop 224).take 16) = some 11504 :=
  by decide +kernel
private theorem subCap44_240 : readsCaps readCapPage44 11504 ((cells44.drop 240).take 16) = some 11520 :=
  by decide +kernel
theorem registeredCap44 : readsCaps capLookup 11264 cells44 = some 11520 := by
  apply reads_congr readCapPage44 capLookup
  · intro i lo hi
    have len : cells44.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=44 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage44 11264 (cells44.drop 0) = some 11520
    apply reads_split _ _ _ _ 0 16 _ subCap44_0
    apply reads_split _ _ _ _ 16 16 _ subCap44_16
    apply reads_split _ _ _ _ 32 16 _ subCap44_32
    apply reads_split _ _ _ _ 48 16 _ subCap44_48
    apply reads_split _ _ _ _ 64 16 _ subCap44_64
    apply reads_split _ _ _ _ 80 16 _ subCap44_80
    apply reads_split _ _ _ _ 96 16 _ subCap44_96
    apply reads_split _ _ _ _ 112 16 _ subCap44_112
    apply reads_split _ _ _ _ 128 16 _ subCap44_128
    apply reads_split _ _ _ _ 144 16 _ subCap44_144
    apply reads_split _ _ _ _ 160 16 _ subCap44_160
    apply reads_split _ _ _ _ 176 16 _ subCap44_176
    apply reads_split _ _ _ _ 192 16 _ subCap44_192
    apply reads_split _ _ _ _ 208 16 _ subCap44_208
    apply reads_split _ _ _ _ 224 16 _ subCap44_224
    apply reads_split _ _ _ _ 240 16 _ subCap44_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
