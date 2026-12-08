module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells28

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage28 (i : Nat) : Nat := (capPage28[i%256]?).getD 0

private theorem subCap28_0 : readsCaps readCapPage28 7168 ((cells28.drop 0).take 16) = some 7184 :=
  by decide +kernel
private theorem subCap28_16 : readsCaps readCapPage28 7184 ((cells28.drop 16).take 16) = some 7200 :=
  by decide +kernel
private theorem subCap28_32 : readsCaps readCapPage28 7200 ((cells28.drop 32).take 16) = some 7216 :=
  by decide +kernel
private theorem subCap28_48 : readsCaps readCapPage28 7216 ((cells28.drop 48).take 16) = some 7232 :=
  by decide +kernel
private theorem subCap28_64 : readsCaps readCapPage28 7232 ((cells28.drop 64).take 16) = some 7248 :=
  by decide +kernel
private theorem subCap28_80 : readsCaps readCapPage28 7248 ((cells28.drop 80).take 16) = some 7264 :=
  by decide +kernel
private theorem subCap28_96 : readsCaps readCapPage28 7264 ((cells28.drop 96).take 16) = some 7280 :=
  by decide +kernel
private theorem subCap28_112 : readsCaps readCapPage28 7280 ((cells28.drop 112).take 16) = some 7296 :=
  by decide +kernel
private theorem subCap28_128 : readsCaps readCapPage28 7296 ((cells28.drop 128).take 16) = some 7312 :=
  by decide +kernel
private theorem subCap28_144 : readsCaps readCapPage28 7312 ((cells28.drop 144).take 16) = some 7328 :=
  by decide +kernel
private theorem subCap28_160 : readsCaps readCapPage28 7328 ((cells28.drop 160).take 16) = some 7344 :=
  by decide +kernel
private theorem subCap28_176 : readsCaps readCapPage28 7344 ((cells28.drop 176).take 16) = some 7360 :=
  by decide +kernel
private theorem subCap28_192 : readsCaps readCapPage28 7360 ((cells28.drop 192).take 16) = some 7376 :=
  by decide +kernel
private theorem subCap28_208 : readsCaps readCapPage28 7376 ((cells28.drop 208).take 16) = some 7392 :=
  by decide +kernel
private theorem subCap28_224 : readsCaps readCapPage28 7392 ((cells28.drop 224).take 16) = some 7408 :=
  by decide +kernel
private theorem subCap28_240 : readsCaps readCapPage28 7408 ((cells28.drop 240).take 16) = some 7424 :=
  by decide +kernel
theorem registeredCap28 : readsCaps capLookup 7168 cells28 = some 7424 := by
  apply reads_congr readCapPage28 capLookup
  · intro i lo hi
    have len : cells28.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=28 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage28 7168 (cells28.drop 0) = some 7424
    apply reads_split _ _ _ _ 0 16 _ subCap28_0
    apply reads_split _ _ _ _ 16 16 _ subCap28_16
    apply reads_split _ _ _ _ 32 16 _ subCap28_32
    apply reads_split _ _ _ _ 48 16 _ subCap28_48
    apply reads_split _ _ _ _ 64 16 _ subCap28_64
    apply reads_split _ _ _ _ 80 16 _ subCap28_80
    apply reads_split _ _ _ _ 96 16 _ subCap28_96
    apply reads_split _ _ _ _ 112 16 _ subCap28_112
    apply reads_split _ _ _ _ 128 16 _ subCap28_128
    apply reads_split _ _ _ _ 144 16 _ subCap28_144
    apply reads_split _ _ _ _ 160 16 _ subCap28_160
    apply reads_split _ _ _ _ 176 16 _ subCap28_176
    apply reads_split _ _ _ _ 192 16 _ subCap28_192
    apply reads_split _ _ _ _ 208 16 _ subCap28_208
    apply reads_split _ _ _ _ 224 16 _ subCap28_224
    apply reads_split _ _ _ _ 240 16 _ subCap28_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
