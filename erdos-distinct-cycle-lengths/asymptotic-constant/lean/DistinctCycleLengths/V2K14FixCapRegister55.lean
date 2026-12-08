module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells55

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage55 (i : Nat) : Nat := (capPage55[i%256]?).getD 0

private theorem subCap55_0 : readsCaps readCapPage55 14080 ((cells55.drop 0).take 16) = some 14096 :=
  by decide +kernel
private theorem subCap55_16 : readsCaps readCapPage55 14096 ((cells55.drop 16).take 16) = some 14112 :=
  by decide +kernel
private theorem subCap55_32 : readsCaps readCapPage55 14112 ((cells55.drop 32).take 16) = some 14128 :=
  by decide +kernel
private theorem subCap55_48 : readsCaps readCapPage55 14128 ((cells55.drop 48).take 16) = some 14144 :=
  by decide +kernel
private theorem subCap55_64 : readsCaps readCapPage55 14144 ((cells55.drop 64).take 16) = some 14160 :=
  by decide +kernel
private theorem subCap55_80 : readsCaps readCapPage55 14160 ((cells55.drop 80).take 16) = some 14176 :=
  by decide +kernel
private theorem subCap55_96 : readsCaps readCapPage55 14176 ((cells55.drop 96).take 16) = some 14192 :=
  by decide +kernel
private theorem subCap55_112 : readsCaps readCapPage55 14192 ((cells55.drop 112).take 16) = some 14208 :=
  by decide +kernel
private theorem subCap55_128 : readsCaps readCapPage55 14208 ((cells55.drop 128).take 16) = some 14224 :=
  by decide +kernel
private theorem subCap55_144 : readsCaps readCapPage55 14224 ((cells55.drop 144).take 16) = some 14240 :=
  by decide +kernel
private theorem subCap55_160 : readsCaps readCapPage55 14240 ((cells55.drop 160).take 16) = some 14256 :=
  by decide +kernel
private theorem subCap55_176 : readsCaps readCapPage55 14256 ((cells55.drop 176).take 16) = some 14272 :=
  by decide +kernel
private theorem subCap55_192 : readsCaps readCapPage55 14272 ((cells55.drop 192).take 16) = some 14288 :=
  by decide +kernel
private theorem subCap55_208 : readsCaps readCapPage55 14288 ((cells55.drop 208).take 16) = some 14304 :=
  by decide +kernel
private theorem subCap55_224 : readsCaps readCapPage55 14304 ((cells55.drop 224).take 16) = some 14320 :=
  by decide +kernel
private theorem subCap55_240 : readsCaps readCapPage55 14320 ((cells55.drop 240).take 16) = some 14336 :=
  by decide +kernel
theorem registeredCap55 : readsCaps capLookup 14080 cells55 = some 14336 := by
  apply reads_congr readCapPage55 capLookup
  · intro i lo hi
    have len : cells55.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=55 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage55 14080 (cells55.drop 0) = some 14336
    apply reads_split _ _ _ _ 0 16 _ subCap55_0
    apply reads_split _ _ _ _ 16 16 _ subCap55_16
    apply reads_split _ _ _ _ 32 16 _ subCap55_32
    apply reads_split _ _ _ _ 48 16 _ subCap55_48
    apply reads_split _ _ _ _ 64 16 _ subCap55_64
    apply reads_split _ _ _ _ 80 16 _ subCap55_80
    apply reads_split _ _ _ _ 96 16 _ subCap55_96
    apply reads_split _ _ _ _ 112 16 _ subCap55_112
    apply reads_split _ _ _ _ 128 16 _ subCap55_128
    apply reads_split _ _ _ _ 144 16 _ subCap55_144
    apply reads_split _ _ _ _ 160 16 _ subCap55_160
    apply reads_split _ _ _ _ 176 16 _ subCap55_176
    apply reads_split _ _ _ _ 192 16 _ subCap55_192
    apply reads_split _ _ _ _ 208 16 _ subCap55_208
    apply reads_split _ _ _ _ 224 16 _ subCap55_224
    apply reads_split _ _ _ _ 240 16 _ subCap55_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
