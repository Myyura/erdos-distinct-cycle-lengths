module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells20

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage20 (i : Nat) : Nat := (capPage20[i%256]?).getD 0

private theorem subCap20_0 : readsCaps readCapPage20 5120 ((cells20.drop 0).take 16) = some 5136 :=
  by decide +kernel
private theorem subCap20_16 : readsCaps readCapPage20 5136 ((cells20.drop 16).take 16) = some 5152 :=
  by decide +kernel
private theorem subCap20_32 : readsCaps readCapPage20 5152 ((cells20.drop 32).take 16) = some 5168 :=
  by decide +kernel
private theorem subCap20_48 : readsCaps readCapPage20 5168 ((cells20.drop 48).take 16) = some 5184 :=
  by decide +kernel
private theorem subCap20_64 : readsCaps readCapPage20 5184 ((cells20.drop 64).take 16) = some 5200 :=
  by decide +kernel
private theorem subCap20_80 : readsCaps readCapPage20 5200 ((cells20.drop 80).take 16) = some 5216 :=
  by decide +kernel
private theorem subCap20_96 : readsCaps readCapPage20 5216 ((cells20.drop 96).take 16) = some 5232 :=
  by decide +kernel
private theorem subCap20_112 : readsCaps readCapPage20 5232 ((cells20.drop 112).take 16) = some 5248 :=
  by decide +kernel
private theorem subCap20_128 : readsCaps readCapPage20 5248 ((cells20.drop 128).take 16) = some 5264 :=
  by decide +kernel
private theorem subCap20_144 : readsCaps readCapPage20 5264 ((cells20.drop 144).take 16) = some 5280 :=
  by decide +kernel
private theorem subCap20_160 : readsCaps readCapPage20 5280 ((cells20.drop 160).take 16) = some 5296 :=
  by decide +kernel
private theorem subCap20_176 : readsCaps readCapPage20 5296 ((cells20.drop 176).take 16) = some 5312 :=
  by decide +kernel
private theorem subCap20_192 : readsCaps readCapPage20 5312 ((cells20.drop 192).take 16) = some 5328 :=
  by decide +kernel
private theorem subCap20_208 : readsCaps readCapPage20 5328 ((cells20.drop 208).take 16) = some 5344 :=
  by decide +kernel
private theorem subCap20_224 : readsCaps readCapPage20 5344 ((cells20.drop 224).take 16) = some 5360 :=
  by decide +kernel
private theorem subCap20_240 : readsCaps readCapPage20 5360 ((cells20.drop 240).take 16) = some 5376 :=
  by decide +kernel
theorem registeredCap20 : readsCaps capLookup 5120 cells20 = some 5376 := by
  apply reads_congr readCapPage20 capLookup
  · intro i lo hi
    have len : cells20.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=20 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage20 5120 (cells20.drop 0) = some 5376
    apply reads_split _ _ _ _ 0 16 _ subCap20_0
    apply reads_split _ _ _ _ 16 16 _ subCap20_16
    apply reads_split _ _ _ _ 32 16 _ subCap20_32
    apply reads_split _ _ _ _ 48 16 _ subCap20_48
    apply reads_split _ _ _ _ 64 16 _ subCap20_64
    apply reads_split _ _ _ _ 80 16 _ subCap20_80
    apply reads_split _ _ _ _ 96 16 _ subCap20_96
    apply reads_split _ _ _ _ 112 16 _ subCap20_112
    apply reads_split _ _ _ _ 128 16 _ subCap20_128
    apply reads_split _ _ _ _ 144 16 _ subCap20_144
    apply reads_split _ _ _ _ 160 16 _ subCap20_160
    apply reads_split _ _ _ _ 176 16 _ subCap20_176
    apply reads_split _ _ _ _ 192 16 _ subCap20_192
    apply reads_split _ _ _ _ 208 16 _ subCap20_208
    apply reads_split _ _ _ _ 224 16 _ subCap20_224
    apply reads_split _ _ _ _ 240 16 _ subCap20_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
