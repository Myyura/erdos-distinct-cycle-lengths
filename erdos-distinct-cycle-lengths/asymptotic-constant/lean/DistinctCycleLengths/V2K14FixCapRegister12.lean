module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells12

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage12 (i : Nat) : Nat := (capPage12[i%256]?).getD 0

private theorem subCap12_0 : readsCaps readCapPage12 3072 ((cells12.drop 0).take 16) = some 3088 :=
  by decide +kernel
private theorem subCap12_16 : readsCaps readCapPage12 3088 ((cells12.drop 16).take 16) = some 3104 :=
  by decide +kernel
private theorem subCap12_32 : readsCaps readCapPage12 3104 ((cells12.drop 32).take 16) = some 3120 :=
  by decide +kernel
private theorem subCap12_48 : readsCaps readCapPage12 3120 ((cells12.drop 48).take 16) = some 3136 :=
  by decide +kernel
private theorem subCap12_64 : readsCaps readCapPage12 3136 ((cells12.drop 64).take 16) = some 3152 :=
  by decide +kernel
private theorem subCap12_80 : readsCaps readCapPage12 3152 ((cells12.drop 80).take 16) = some 3168 :=
  by decide +kernel
private theorem subCap12_96 : readsCaps readCapPage12 3168 ((cells12.drop 96).take 16) = some 3184 :=
  by decide +kernel
private theorem subCap12_112 : readsCaps readCapPage12 3184 ((cells12.drop 112).take 16) = some 3200 :=
  by decide +kernel
private theorem subCap12_128 : readsCaps readCapPage12 3200 ((cells12.drop 128).take 16) = some 3216 :=
  by decide +kernel
private theorem subCap12_144 : readsCaps readCapPage12 3216 ((cells12.drop 144).take 16) = some 3232 :=
  by decide +kernel
private theorem subCap12_160 : readsCaps readCapPage12 3232 ((cells12.drop 160).take 16) = some 3248 :=
  by decide +kernel
private theorem subCap12_176 : readsCaps readCapPage12 3248 ((cells12.drop 176).take 16) = some 3264 :=
  by decide +kernel
private theorem subCap12_192 : readsCaps readCapPage12 3264 ((cells12.drop 192).take 16) = some 3280 :=
  by decide +kernel
private theorem subCap12_208 : readsCaps readCapPage12 3280 ((cells12.drop 208).take 16) = some 3296 :=
  by decide +kernel
private theorem subCap12_224 : readsCaps readCapPage12 3296 ((cells12.drop 224).take 16) = some 3312 :=
  by decide +kernel
private theorem subCap12_240 : readsCaps readCapPage12 3312 ((cells12.drop 240).take 16) = some 3328 :=
  by decide +kernel
theorem registeredCap12 : readsCaps capLookup 3072 cells12 = some 3328 := by
  apply reads_congr readCapPage12 capLookup
  · intro i lo hi
    have len : cells12.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=12 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage12 3072 (cells12.drop 0) = some 3328
    apply reads_split _ _ _ _ 0 16 _ subCap12_0
    apply reads_split _ _ _ _ 16 16 _ subCap12_16
    apply reads_split _ _ _ _ 32 16 _ subCap12_32
    apply reads_split _ _ _ _ 48 16 _ subCap12_48
    apply reads_split _ _ _ _ 64 16 _ subCap12_64
    apply reads_split _ _ _ _ 80 16 _ subCap12_80
    apply reads_split _ _ _ _ 96 16 _ subCap12_96
    apply reads_split _ _ _ _ 112 16 _ subCap12_112
    apply reads_split _ _ _ _ 128 16 _ subCap12_128
    apply reads_split _ _ _ _ 144 16 _ subCap12_144
    apply reads_split _ _ _ _ 160 16 _ subCap12_160
    apply reads_split _ _ _ _ 176 16 _ subCap12_176
    apply reads_split _ _ _ _ 192 16 _ subCap12_192
    apply reads_split _ _ _ _ 208 16 _ subCap12_208
    apply reads_split _ _ _ _ 224 16 _ subCap12_224
    apply reads_split _ _ _ _ 240 16 _ subCap12_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
