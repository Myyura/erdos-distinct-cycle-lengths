module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells38

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage38 (i : Nat) : Nat := (capPage38[i%256]?).getD 0

private theorem subCap38_0 : readsCaps readCapPage38 9728 ((cells38.drop 0).take 16) = some 9744 :=
  by decide +kernel
private theorem subCap38_16 : readsCaps readCapPage38 9744 ((cells38.drop 16).take 16) = some 9760 :=
  by decide +kernel
private theorem subCap38_32 : readsCaps readCapPage38 9760 ((cells38.drop 32).take 16) = some 9776 :=
  by decide +kernel
private theorem subCap38_48 : readsCaps readCapPage38 9776 ((cells38.drop 48).take 16) = some 9792 :=
  by decide +kernel
private theorem subCap38_64 : readsCaps readCapPage38 9792 ((cells38.drop 64).take 16) = some 9808 :=
  by decide +kernel
private theorem subCap38_80 : readsCaps readCapPage38 9808 ((cells38.drop 80).take 16) = some 9824 :=
  by decide +kernel
private theorem subCap38_96 : readsCaps readCapPage38 9824 ((cells38.drop 96).take 16) = some 9840 :=
  by decide +kernel
private theorem subCap38_112 : readsCaps readCapPage38 9840 ((cells38.drop 112).take 16) = some 9856 :=
  by decide +kernel
private theorem subCap38_128 : readsCaps readCapPage38 9856 ((cells38.drop 128).take 16) = some 9872 :=
  by decide +kernel
private theorem subCap38_144 : readsCaps readCapPage38 9872 ((cells38.drop 144).take 16) = some 9888 :=
  by decide +kernel
private theorem subCap38_160 : readsCaps readCapPage38 9888 ((cells38.drop 160).take 16) = some 9904 :=
  by decide +kernel
private theorem subCap38_176 : readsCaps readCapPage38 9904 ((cells38.drop 176).take 16) = some 9920 :=
  by decide +kernel
private theorem subCap38_192 : readsCaps readCapPage38 9920 ((cells38.drop 192).take 16) = some 9936 :=
  by decide +kernel
private theorem subCap38_208 : readsCaps readCapPage38 9936 ((cells38.drop 208).take 16) = some 9952 :=
  by decide +kernel
private theorem subCap38_224 : readsCaps readCapPage38 9952 ((cells38.drop 224).take 16) = some 9968 :=
  by decide +kernel
private theorem subCap38_240 : readsCaps readCapPage38 9968 ((cells38.drop 240).take 16) = some 9984 :=
  by decide +kernel
theorem registeredCap38 : readsCaps capLookup 9728 cells38 = some 9984 := by
  apply reads_congr readCapPage38 capLookup
  · intro i lo hi
    have len : cells38.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=38 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage38 9728 (cells38.drop 0) = some 9984
    apply reads_split _ _ _ _ 0 16 _ subCap38_0
    apply reads_split _ _ _ _ 16 16 _ subCap38_16
    apply reads_split _ _ _ _ 32 16 _ subCap38_32
    apply reads_split _ _ _ _ 48 16 _ subCap38_48
    apply reads_split _ _ _ _ 64 16 _ subCap38_64
    apply reads_split _ _ _ _ 80 16 _ subCap38_80
    apply reads_split _ _ _ _ 96 16 _ subCap38_96
    apply reads_split _ _ _ _ 112 16 _ subCap38_112
    apply reads_split _ _ _ _ 128 16 _ subCap38_128
    apply reads_split _ _ _ _ 144 16 _ subCap38_144
    apply reads_split _ _ _ _ 160 16 _ subCap38_160
    apply reads_split _ _ _ _ 176 16 _ subCap38_176
    apply reads_split _ _ _ _ 192 16 _ subCap38_192
    apply reads_split _ _ _ _ 208 16 _ subCap38_208
    apply reads_split _ _ _ _ 224 16 _ subCap38_224
    apply reads_split _ _ _ _ 240 16 _ subCap38_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
