module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells51

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage51 (i : Nat) : Nat := (capPage51[i%256]?).getD 0

private theorem subCap51_0 : readsCaps readCapPage51 13056 ((cells51.drop 0).take 16) = some 13072 :=
  by decide +kernel
private theorem subCap51_16 : readsCaps readCapPage51 13072 ((cells51.drop 16).take 16) = some 13088 :=
  by decide +kernel
private theorem subCap51_32 : readsCaps readCapPage51 13088 ((cells51.drop 32).take 16) = some 13104 :=
  by decide +kernel
private theorem subCap51_48 : readsCaps readCapPage51 13104 ((cells51.drop 48).take 16) = some 13120 :=
  by decide +kernel
private theorem subCap51_64 : readsCaps readCapPage51 13120 ((cells51.drop 64).take 16) = some 13136 :=
  by decide +kernel
private theorem subCap51_80 : readsCaps readCapPage51 13136 ((cells51.drop 80).take 16) = some 13152 :=
  by decide +kernel
private theorem subCap51_96 : readsCaps readCapPage51 13152 ((cells51.drop 96).take 16) = some 13168 :=
  by decide +kernel
private theorem subCap51_112 : readsCaps readCapPage51 13168 ((cells51.drop 112).take 16) = some 13184 :=
  by decide +kernel
private theorem subCap51_128 : readsCaps readCapPage51 13184 ((cells51.drop 128).take 16) = some 13200 :=
  by decide +kernel
private theorem subCap51_144 : readsCaps readCapPage51 13200 ((cells51.drop 144).take 16) = some 13216 :=
  by decide +kernel
private theorem subCap51_160 : readsCaps readCapPage51 13216 ((cells51.drop 160).take 16) = some 13232 :=
  by decide +kernel
private theorem subCap51_176 : readsCaps readCapPage51 13232 ((cells51.drop 176).take 16) = some 13248 :=
  by decide +kernel
private theorem subCap51_192 : readsCaps readCapPage51 13248 ((cells51.drop 192).take 16) = some 13264 :=
  by decide +kernel
private theorem subCap51_208 : readsCaps readCapPage51 13264 ((cells51.drop 208).take 16) = some 13280 :=
  by decide +kernel
private theorem subCap51_224 : readsCaps readCapPage51 13280 ((cells51.drop 224).take 16) = some 13296 :=
  by decide +kernel
private theorem subCap51_240 : readsCaps readCapPage51 13296 ((cells51.drop 240).take 16) = some 13312 :=
  by decide +kernel
theorem registeredCap51 : readsCaps capLookup 13056 cells51 = some 13312 := by
  apply reads_congr readCapPage51 capLookup
  · intro i lo hi
    have len : cells51.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=51 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage51 13056 (cells51.drop 0) = some 13312
    apply reads_split _ _ _ _ 0 16 _ subCap51_0
    apply reads_split _ _ _ _ 16 16 _ subCap51_16
    apply reads_split _ _ _ _ 32 16 _ subCap51_32
    apply reads_split _ _ _ _ 48 16 _ subCap51_48
    apply reads_split _ _ _ _ 64 16 _ subCap51_64
    apply reads_split _ _ _ _ 80 16 _ subCap51_80
    apply reads_split _ _ _ _ 96 16 _ subCap51_96
    apply reads_split _ _ _ _ 112 16 _ subCap51_112
    apply reads_split _ _ _ _ 128 16 _ subCap51_128
    apply reads_split _ _ _ _ 144 16 _ subCap51_144
    apply reads_split _ _ _ _ 160 16 _ subCap51_160
    apply reads_split _ _ _ _ 176 16 _ subCap51_176
    apply reads_split _ _ _ _ 192 16 _ subCap51_192
    apply reads_split _ _ _ _ 208 16 _ subCap51_208
    apply reads_split _ _ _ _ 224 16 _ subCap51_224
    apply reads_split _ _ _ _ 240 16 _ subCap51_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
