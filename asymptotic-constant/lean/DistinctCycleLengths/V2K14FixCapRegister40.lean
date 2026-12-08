module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells40

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage40 (i : Nat) : Nat := (capPage40[i%256]?).getD 0

private theorem subCap40_0 : readsCaps readCapPage40 10240 ((cells40.drop 0).take 16) = some 10256 :=
  by decide +kernel
private theorem subCap40_16 : readsCaps readCapPage40 10256 ((cells40.drop 16).take 16) = some 10272 :=
  by decide +kernel
private theorem subCap40_32 : readsCaps readCapPage40 10272 ((cells40.drop 32).take 16) = some 10288 :=
  by decide +kernel
private theorem subCap40_48 : readsCaps readCapPage40 10288 ((cells40.drop 48).take 16) = some 10304 :=
  by decide +kernel
private theorem subCap40_64 : readsCaps readCapPage40 10304 ((cells40.drop 64).take 16) = some 10320 :=
  by decide +kernel
private theorem subCap40_80 : readsCaps readCapPage40 10320 ((cells40.drop 80).take 16) = some 10336 :=
  by decide +kernel
private theorem subCap40_96 : readsCaps readCapPage40 10336 ((cells40.drop 96).take 16) = some 10352 :=
  by decide +kernel
private theorem subCap40_112 : readsCaps readCapPage40 10352 ((cells40.drop 112).take 16) = some 10368 :=
  by decide +kernel
private theorem subCap40_128 : readsCaps readCapPage40 10368 ((cells40.drop 128).take 16) = some 10384 :=
  by decide +kernel
private theorem subCap40_144 : readsCaps readCapPage40 10384 ((cells40.drop 144).take 16) = some 10400 :=
  by decide +kernel
private theorem subCap40_160 : readsCaps readCapPage40 10400 ((cells40.drop 160).take 16) = some 10416 :=
  by decide +kernel
private theorem subCap40_176 : readsCaps readCapPage40 10416 ((cells40.drop 176).take 16) = some 10432 :=
  by decide +kernel
private theorem subCap40_192 : readsCaps readCapPage40 10432 ((cells40.drop 192).take 16) = some 10448 :=
  by decide +kernel
private theorem subCap40_208 : readsCaps readCapPage40 10448 ((cells40.drop 208).take 16) = some 10464 :=
  by decide +kernel
private theorem subCap40_224 : readsCaps readCapPage40 10464 ((cells40.drop 224).take 16) = some 10480 :=
  by decide +kernel
private theorem subCap40_240 : readsCaps readCapPage40 10480 ((cells40.drop 240).take 16) = some 10496 :=
  by decide +kernel
theorem registeredCap40 : readsCaps capLookup 10240 cells40 = some 10496 := by
  apply reads_congr readCapPage40 capLookup
  · intro i lo hi
    have len : cells40.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=40 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage40 10240 (cells40.drop 0) = some 10496
    apply reads_split _ _ _ _ 0 16 _ subCap40_0
    apply reads_split _ _ _ _ 16 16 _ subCap40_16
    apply reads_split _ _ _ _ 32 16 _ subCap40_32
    apply reads_split _ _ _ _ 48 16 _ subCap40_48
    apply reads_split _ _ _ _ 64 16 _ subCap40_64
    apply reads_split _ _ _ _ 80 16 _ subCap40_80
    apply reads_split _ _ _ _ 96 16 _ subCap40_96
    apply reads_split _ _ _ _ 112 16 _ subCap40_112
    apply reads_split _ _ _ _ 128 16 _ subCap40_128
    apply reads_split _ _ _ _ 144 16 _ subCap40_144
    apply reads_split _ _ _ _ 160 16 _ subCap40_160
    apply reads_split _ _ _ _ 176 16 _ subCap40_176
    apply reads_split _ _ _ _ 192 16 _ subCap40_192
    apply reads_split _ _ _ _ 208 16 _ subCap40_208
    apply reads_split _ _ _ _ 224 16 _ subCap40_224
    apply reads_split _ _ _ _ 240 16 _ subCap40_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
