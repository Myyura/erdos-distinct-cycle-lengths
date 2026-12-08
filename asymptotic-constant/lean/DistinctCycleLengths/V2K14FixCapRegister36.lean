module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells36

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage36 (i : Nat) : Nat := (capPage36[i%256]?).getD 0

private theorem subCap36_0 : readsCaps readCapPage36 9216 ((cells36.drop 0).take 16) = some 9232 :=
  by decide +kernel
private theorem subCap36_16 : readsCaps readCapPage36 9232 ((cells36.drop 16).take 16) = some 9248 :=
  by decide +kernel
private theorem subCap36_32 : readsCaps readCapPage36 9248 ((cells36.drop 32).take 16) = some 9264 :=
  by decide +kernel
private theorem subCap36_48 : readsCaps readCapPage36 9264 ((cells36.drop 48).take 16) = some 9280 :=
  by decide +kernel
private theorem subCap36_64 : readsCaps readCapPage36 9280 ((cells36.drop 64).take 16) = some 9296 :=
  by decide +kernel
private theorem subCap36_80 : readsCaps readCapPage36 9296 ((cells36.drop 80).take 16) = some 9312 :=
  by decide +kernel
private theorem subCap36_96 : readsCaps readCapPage36 9312 ((cells36.drop 96).take 16) = some 9328 :=
  by decide +kernel
private theorem subCap36_112 : readsCaps readCapPage36 9328 ((cells36.drop 112).take 16) = some 9344 :=
  by decide +kernel
private theorem subCap36_128 : readsCaps readCapPage36 9344 ((cells36.drop 128).take 16) = some 9360 :=
  by decide +kernel
private theorem subCap36_144 : readsCaps readCapPage36 9360 ((cells36.drop 144).take 16) = some 9376 :=
  by decide +kernel
private theorem subCap36_160 : readsCaps readCapPage36 9376 ((cells36.drop 160).take 16) = some 9392 :=
  by decide +kernel
private theorem subCap36_176 : readsCaps readCapPage36 9392 ((cells36.drop 176).take 16) = some 9408 :=
  by decide +kernel
private theorem subCap36_192 : readsCaps readCapPage36 9408 ((cells36.drop 192).take 16) = some 9424 :=
  by decide +kernel
private theorem subCap36_208 : readsCaps readCapPage36 9424 ((cells36.drop 208).take 16) = some 9440 :=
  by decide +kernel
private theorem subCap36_224 : readsCaps readCapPage36 9440 ((cells36.drop 224).take 16) = some 9456 :=
  by decide +kernel
private theorem subCap36_240 : readsCaps readCapPage36 9456 ((cells36.drop 240).take 16) = some 9472 :=
  by decide +kernel
theorem registeredCap36 : readsCaps capLookup 9216 cells36 = some 9472 := by
  apply reads_congr readCapPage36 capLookup
  · intro i lo hi
    have len : cells36.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=36 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage36 9216 (cells36.drop 0) = some 9472
    apply reads_split _ _ _ _ 0 16 _ subCap36_0
    apply reads_split _ _ _ _ 16 16 _ subCap36_16
    apply reads_split _ _ _ _ 32 16 _ subCap36_32
    apply reads_split _ _ _ _ 48 16 _ subCap36_48
    apply reads_split _ _ _ _ 64 16 _ subCap36_64
    apply reads_split _ _ _ _ 80 16 _ subCap36_80
    apply reads_split _ _ _ _ 96 16 _ subCap36_96
    apply reads_split _ _ _ _ 112 16 _ subCap36_112
    apply reads_split _ _ _ _ 128 16 _ subCap36_128
    apply reads_split _ _ _ _ 144 16 _ subCap36_144
    apply reads_split _ _ _ _ 160 16 _ subCap36_160
    apply reads_split _ _ _ _ 176 16 _ subCap36_176
    apply reads_split _ _ _ _ 192 16 _ subCap36_192
    apply reads_split _ _ _ _ 208 16 _ subCap36_208
    apply reads_split _ _ _ _ 224 16 _ subCap36_224
    apply reads_split _ _ _ _ 240 16 _ subCap36_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
