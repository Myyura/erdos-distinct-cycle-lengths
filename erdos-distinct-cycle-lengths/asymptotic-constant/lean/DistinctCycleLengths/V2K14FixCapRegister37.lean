module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells37

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage37 (i : Nat) : Nat := (capPage37[i%256]?).getD 0

private theorem subCap37_0 : readsCaps readCapPage37 9472 ((cells37.drop 0).take 16) = some 9488 :=
  by decide +kernel
private theorem subCap37_16 : readsCaps readCapPage37 9488 ((cells37.drop 16).take 16) = some 9504 :=
  by decide +kernel
private theorem subCap37_32 : readsCaps readCapPage37 9504 ((cells37.drop 32).take 16) = some 9520 :=
  by decide +kernel
private theorem subCap37_48 : readsCaps readCapPage37 9520 ((cells37.drop 48).take 16) = some 9536 :=
  by decide +kernel
private theorem subCap37_64 : readsCaps readCapPage37 9536 ((cells37.drop 64).take 16) = some 9552 :=
  by decide +kernel
private theorem subCap37_80 : readsCaps readCapPage37 9552 ((cells37.drop 80).take 16) = some 9568 :=
  by decide +kernel
private theorem subCap37_96 : readsCaps readCapPage37 9568 ((cells37.drop 96).take 16) = some 9584 :=
  by decide +kernel
private theorem subCap37_112 : readsCaps readCapPage37 9584 ((cells37.drop 112).take 16) = some 9600 :=
  by decide +kernel
private theorem subCap37_128 : readsCaps readCapPage37 9600 ((cells37.drop 128).take 16) = some 9616 :=
  by decide +kernel
private theorem subCap37_144 : readsCaps readCapPage37 9616 ((cells37.drop 144).take 16) = some 9632 :=
  by decide +kernel
private theorem subCap37_160 : readsCaps readCapPage37 9632 ((cells37.drop 160).take 16) = some 9648 :=
  by decide +kernel
private theorem subCap37_176 : readsCaps readCapPage37 9648 ((cells37.drop 176).take 16) = some 9664 :=
  by decide +kernel
private theorem subCap37_192 : readsCaps readCapPage37 9664 ((cells37.drop 192).take 16) = some 9680 :=
  by decide +kernel
private theorem subCap37_208 : readsCaps readCapPage37 9680 ((cells37.drop 208).take 16) = some 9696 :=
  by decide +kernel
private theorem subCap37_224 : readsCaps readCapPage37 9696 ((cells37.drop 224).take 16) = some 9712 :=
  by decide +kernel
private theorem subCap37_240 : readsCaps readCapPage37 9712 ((cells37.drop 240).take 16) = some 9728 :=
  by decide +kernel
theorem registeredCap37 : readsCaps capLookup 9472 cells37 = some 9728 := by
  apply reads_congr readCapPage37 capLookup
  · intro i lo hi
    have len : cells37.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=37 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage37 9472 (cells37.drop 0) = some 9728
    apply reads_split _ _ _ _ 0 16 _ subCap37_0
    apply reads_split _ _ _ _ 16 16 _ subCap37_16
    apply reads_split _ _ _ _ 32 16 _ subCap37_32
    apply reads_split _ _ _ _ 48 16 _ subCap37_48
    apply reads_split _ _ _ _ 64 16 _ subCap37_64
    apply reads_split _ _ _ _ 80 16 _ subCap37_80
    apply reads_split _ _ _ _ 96 16 _ subCap37_96
    apply reads_split _ _ _ _ 112 16 _ subCap37_112
    apply reads_split _ _ _ _ 128 16 _ subCap37_128
    apply reads_split _ _ _ _ 144 16 _ subCap37_144
    apply reads_split _ _ _ _ 160 16 _ subCap37_160
    apply reads_split _ _ _ _ 176 16 _ subCap37_176
    apply reads_split _ _ _ _ 192 16 _ subCap37_192
    apply reads_split _ _ _ _ 208 16 _ subCap37_208
    apply reads_split _ _ _ _ 224 16 _ subCap37_224
    apply reads_split _ _ _ _ 240 16 _ subCap37_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
