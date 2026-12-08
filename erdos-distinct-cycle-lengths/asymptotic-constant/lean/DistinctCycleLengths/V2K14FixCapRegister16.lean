module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells16

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage16 (i : Nat) : Nat := (capPage16[i%256]?).getD 0

private theorem subCap16_0 : readsCaps readCapPage16 4096 ((cells16.drop 0).take 16) = some 4112 :=
  by decide +kernel
private theorem subCap16_16 : readsCaps readCapPage16 4112 ((cells16.drop 16).take 16) = some 4128 :=
  by decide +kernel
private theorem subCap16_32 : readsCaps readCapPage16 4128 ((cells16.drop 32).take 16) = some 4144 :=
  by decide +kernel
private theorem subCap16_48 : readsCaps readCapPage16 4144 ((cells16.drop 48).take 16) = some 4160 :=
  by decide +kernel
private theorem subCap16_64 : readsCaps readCapPage16 4160 ((cells16.drop 64).take 16) = some 4176 :=
  by decide +kernel
private theorem subCap16_80 : readsCaps readCapPage16 4176 ((cells16.drop 80).take 16) = some 4192 :=
  by decide +kernel
private theorem subCap16_96 : readsCaps readCapPage16 4192 ((cells16.drop 96).take 16) = some 4208 :=
  by decide +kernel
private theorem subCap16_112 : readsCaps readCapPage16 4208 ((cells16.drop 112).take 16) = some 4224 :=
  by decide +kernel
private theorem subCap16_128 : readsCaps readCapPage16 4224 ((cells16.drop 128).take 16) = some 4240 :=
  by decide +kernel
private theorem subCap16_144 : readsCaps readCapPage16 4240 ((cells16.drop 144).take 16) = some 4256 :=
  by decide +kernel
private theorem subCap16_160 : readsCaps readCapPage16 4256 ((cells16.drop 160).take 16) = some 4272 :=
  by decide +kernel
private theorem subCap16_176 : readsCaps readCapPage16 4272 ((cells16.drop 176).take 16) = some 4288 :=
  by decide +kernel
private theorem subCap16_192 : readsCaps readCapPage16 4288 ((cells16.drop 192).take 16) = some 4304 :=
  by decide +kernel
private theorem subCap16_208 : readsCaps readCapPage16 4304 ((cells16.drop 208).take 16) = some 4320 :=
  by decide +kernel
private theorem subCap16_224 : readsCaps readCapPage16 4320 ((cells16.drop 224).take 16) = some 4336 :=
  by decide +kernel
private theorem subCap16_240 : readsCaps readCapPage16 4336 ((cells16.drop 240).take 16) = some 4352 :=
  by decide +kernel
theorem registeredCap16 : readsCaps capLookup 4096 cells16 = some 4352 := by
  apply reads_congr readCapPage16 capLookup
  · intro i lo hi
    have len : cells16.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=16 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage16 4096 (cells16.drop 0) = some 4352
    apply reads_split _ _ _ _ 0 16 _ subCap16_0
    apply reads_split _ _ _ _ 16 16 _ subCap16_16
    apply reads_split _ _ _ _ 32 16 _ subCap16_32
    apply reads_split _ _ _ _ 48 16 _ subCap16_48
    apply reads_split _ _ _ _ 64 16 _ subCap16_64
    apply reads_split _ _ _ _ 80 16 _ subCap16_80
    apply reads_split _ _ _ _ 96 16 _ subCap16_96
    apply reads_split _ _ _ _ 112 16 _ subCap16_112
    apply reads_split _ _ _ _ 128 16 _ subCap16_128
    apply reads_split _ _ _ _ 144 16 _ subCap16_144
    apply reads_split _ _ _ _ 160 16 _ subCap16_160
    apply reads_split _ _ _ _ 176 16 _ subCap16_176
    apply reads_split _ _ _ _ 192 16 _ subCap16_192
    apply reads_split _ _ _ _ 208 16 _ subCap16_208
    apply reads_split _ _ _ _ 224 16 _ subCap16_224
    apply reads_split _ _ _ _ 240 16 _ subCap16_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
