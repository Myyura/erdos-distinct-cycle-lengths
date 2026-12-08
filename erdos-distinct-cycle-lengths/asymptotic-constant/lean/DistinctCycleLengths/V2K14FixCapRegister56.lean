module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells56

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage56 (i : Nat) : Nat := (capPage56[i%256]?).getD 0

private theorem subCap56_0 : readsCaps readCapPage56 14336 ((cells56.drop 0).take 16) = some 14352 :=
  by decide +kernel
private theorem subCap56_16 : readsCaps readCapPage56 14352 ((cells56.drop 16).take 16) = some 14368 :=
  by decide +kernel
private theorem subCap56_32 : readsCaps readCapPage56 14368 ((cells56.drop 32).take 16) = some 14384 :=
  by decide +kernel
private theorem subCap56_48 : readsCaps readCapPage56 14384 ((cells56.drop 48).take 16) = some 14400 :=
  by decide +kernel
private theorem subCap56_64 : readsCaps readCapPage56 14400 ((cells56.drop 64).take 16) = some 14416 :=
  by decide +kernel
private theorem subCap56_80 : readsCaps readCapPage56 14416 ((cells56.drop 80).take 16) = some 14432 :=
  by decide +kernel
private theorem subCap56_96 : readsCaps readCapPage56 14432 ((cells56.drop 96).take 16) = some 14448 :=
  by decide +kernel
private theorem subCap56_112 : readsCaps readCapPage56 14448 ((cells56.drop 112).take 16) = some 14464 :=
  by decide +kernel
private theorem subCap56_128 : readsCaps readCapPage56 14464 ((cells56.drop 128).take 16) = some 14480 :=
  by decide +kernel
private theorem subCap56_144 : readsCaps readCapPage56 14480 ((cells56.drop 144).take 16) = some 14496 :=
  by decide +kernel
private theorem subCap56_160 : readsCaps readCapPage56 14496 ((cells56.drop 160).take 16) = some 14512 :=
  by decide +kernel
private theorem subCap56_176 : readsCaps readCapPage56 14512 ((cells56.drop 176).take 16) = some 14528 :=
  by decide +kernel
private theorem subCap56_192 : readsCaps readCapPage56 14528 ((cells56.drop 192).take 16) = some 14544 :=
  by decide +kernel
private theorem subCap56_208 : readsCaps readCapPage56 14544 ((cells56.drop 208).take 16) = some 14560 :=
  by decide +kernel
private theorem subCap56_224 : readsCaps readCapPage56 14560 ((cells56.drop 224).take 16) = some 14576 :=
  by decide +kernel
private theorem subCap56_240 : readsCaps readCapPage56 14576 ((cells56.drop 240).take 16) = some 14592 :=
  by decide +kernel
theorem registeredCap56 : readsCaps capLookup 14336 cells56 = some 14592 := by
  apply reads_congr readCapPage56 capLookup
  · intro i lo hi
    have len : cells56.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=56 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage56 14336 (cells56.drop 0) = some 14592
    apply reads_split _ _ _ _ 0 16 _ subCap56_0
    apply reads_split _ _ _ _ 16 16 _ subCap56_16
    apply reads_split _ _ _ _ 32 16 _ subCap56_32
    apply reads_split _ _ _ _ 48 16 _ subCap56_48
    apply reads_split _ _ _ _ 64 16 _ subCap56_64
    apply reads_split _ _ _ _ 80 16 _ subCap56_80
    apply reads_split _ _ _ _ 96 16 _ subCap56_96
    apply reads_split _ _ _ _ 112 16 _ subCap56_112
    apply reads_split _ _ _ _ 128 16 _ subCap56_128
    apply reads_split _ _ _ _ 144 16 _ subCap56_144
    apply reads_split _ _ _ _ 160 16 _ subCap56_160
    apply reads_split _ _ _ _ 176 16 _ subCap56_176
    apply reads_split _ _ _ _ 192 16 _ subCap56_192
    apply reads_split _ _ _ _ 208 16 _ subCap56_208
    apply reads_split _ _ _ _ 224 16 _ subCap56_224
    apply reads_split _ _ _ _ 240 16 _ subCap56_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
