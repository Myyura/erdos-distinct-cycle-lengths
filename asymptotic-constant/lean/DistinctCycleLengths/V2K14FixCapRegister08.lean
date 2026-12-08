module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells08

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage8 (i : Nat) : Nat := (capPage8[i%256]?).getD 0

private theorem subCap8_0 : readsCaps readCapPage8 2048 ((cells8.drop 0).take 16) = some 2064 :=
  by decide +kernel
private theorem subCap8_16 : readsCaps readCapPage8 2064 ((cells8.drop 16).take 16) = some 2080 :=
  by decide +kernel
private theorem subCap8_32 : readsCaps readCapPage8 2080 ((cells8.drop 32).take 16) = some 2096 :=
  by decide +kernel
private theorem subCap8_48 : readsCaps readCapPage8 2096 ((cells8.drop 48).take 16) = some 2112 :=
  by decide +kernel
private theorem subCap8_64 : readsCaps readCapPage8 2112 ((cells8.drop 64).take 16) = some 2128 :=
  by decide +kernel
private theorem subCap8_80 : readsCaps readCapPage8 2128 ((cells8.drop 80).take 16) = some 2144 :=
  by decide +kernel
private theorem subCap8_96 : readsCaps readCapPage8 2144 ((cells8.drop 96).take 16) = some 2160 :=
  by decide +kernel
private theorem subCap8_112 : readsCaps readCapPage8 2160 ((cells8.drop 112).take 16) = some 2176 :=
  by decide +kernel
private theorem subCap8_128 : readsCaps readCapPage8 2176 ((cells8.drop 128).take 16) = some 2192 :=
  by decide +kernel
private theorem subCap8_144 : readsCaps readCapPage8 2192 ((cells8.drop 144).take 16) = some 2208 :=
  by decide +kernel
private theorem subCap8_160 : readsCaps readCapPage8 2208 ((cells8.drop 160).take 16) = some 2224 :=
  by decide +kernel
private theorem subCap8_176 : readsCaps readCapPage8 2224 ((cells8.drop 176).take 16) = some 2240 :=
  by decide +kernel
private theorem subCap8_192 : readsCaps readCapPage8 2240 ((cells8.drop 192).take 16) = some 2256 :=
  by decide +kernel
private theorem subCap8_208 : readsCaps readCapPage8 2256 ((cells8.drop 208).take 16) = some 2272 :=
  by decide +kernel
private theorem subCap8_224 : readsCaps readCapPage8 2272 ((cells8.drop 224).take 16) = some 2288 :=
  by decide +kernel
private theorem subCap8_240 : readsCaps readCapPage8 2288 ((cells8.drop 240).take 16) = some 2304 :=
  by decide +kernel
theorem registeredCap8 : readsCaps capLookup 2048 cells8 = some 2304 := by
  apply reads_congr readCapPage8 capLookup
  · intro i lo hi
    have len : cells8.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=8 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage8 2048 (cells8.drop 0) = some 2304
    apply reads_split _ _ _ _ 0 16 _ subCap8_0
    apply reads_split _ _ _ _ 16 16 _ subCap8_16
    apply reads_split _ _ _ _ 32 16 _ subCap8_32
    apply reads_split _ _ _ _ 48 16 _ subCap8_48
    apply reads_split _ _ _ _ 64 16 _ subCap8_64
    apply reads_split _ _ _ _ 80 16 _ subCap8_80
    apply reads_split _ _ _ _ 96 16 _ subCap8_96
    apply reads_split _ _ _ _ 112 16 _ subCap8_112
    apply reads_split _ _ _ _ 128 16 _ subCap8_128
    apply reads_split _ _ _ _ 144 16 _ subCap8_144
    apply reads_split _ _ _ _ 160 16 _ subCap8_160
    apply reads_split _ _ _ _ 176 16 _ subCap8_176
    apply reads_split _ _ _ _ 192 16 _ subCap8_192
    apply reads_split _ _ _ _ 208 16 _ subCap8_208
    apply reads_split _ _ _ _ 224 16 _ subCap8_224
    apply reads_split _ _ _ _ 240 16 _ subCap8_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
