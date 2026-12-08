module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells31

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage31 (i : Nat) : Nat := (capPage31[i%256]?).getD 0

private theorem subCap31_0 : readsCaps readCapPage31 7936 ((cells31.drop 0).take 16) = some 7952 :=
  by decide +kernel
private theorem subCap31_16 : readsCaps readCapPage31 7952 ((cells31.drop 16).take 16) = some 7968 :=
  by decide +kernel
private theorem subCap31_32 : readsCaps readCapPage31 7968 ((cells31.drop 32).take 16) = some 7984 :=
  by decide +kernel
private theorem subCap31_48 : readsCaps readCapPage31 7984 ((cells31.drop 48).take 16) = some 8000 :=
  by decide +kernel
private theorem subCap31_64 : readsCaps readCapPage31 8000 ((cells31.drop 64).take 16) = some 8016 :=
  by decide +kernel
private theorem subCap31_80 : readsCaps readCapPage31 8016 ((cells31.drop 80).take 16) = some 8032 :=
  by decide +kernel
private theorem subCap31_96 : readsCaps readCapPage31 8032 ((cells31.drop 96).take 16) = some 8048 :=
  by decide +kernel
private theorem subCap31_112 : readsCaps readCapPage31 8048 ((cells31.drop 112).take 16) = some 8064 :=
  by decide +kernel
private theorem subCap31_128 : readsCaps readCapPage31 8064 ((cells31.drop 128).take 16) = some 8080 :=
  by decide +kernel
private theorem subCap31_144 : readsCaps readCapPage31 8080 ((cells31.drop 144).take 16) = some 8096 :=
  by decide +kernel
private theorem subCap31_160 : readsCaps readCapPage31 8096 ((cells31.drop 160).take 16) = some 8112 :=
  by decide +kernel
private theorem subCap31_176 : readsCaps readCapPage31 8112 ((cells31.drop 176).take 16) = some 8128 :=
  by decide +kernel
private theorem subCap31_192 : readsCaps readCapPage31 8128 ((cells31.drop 192).take 16) = some 8144 :=
  by decide +kernel
private theorem subCap31_208 : readsCaps readCapPage31 8144 ((cells31.drop 208).take 16) = some 8160 :=
  by decide +kernel
private theorem subCap31_224 : readsCaps readCapPage31 8160 ((cells31.drop 224).take 16) = some 8176 :=
  by decide +kernel
private theorem subCap31_240 : readsCaps readCapPage31 8176 ((cells31.drop 240).take 16) = some 8192 :=
  by decide +kernel
theorem registeredCap31 : readsCaps capLookup 7936 cells31 = some 8192 := by
  apply reads_congr readCapPage31 capLookup
  · intro i lo hi
    have len : cells31.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=31 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage31 7936 (cells31.drop 0) = some 8192
    apply reads_split _ _ _ _ 0 16 _ subCap31_0
    apply reads_split _ _ _ _ 16 16 _ subCap31_16
    apply reads_split _ _ _ _ 32 16 _ subCap31_32
    apply reads_split _ _ _ _ 48 16 _ subCap31_48
    apply reads_split _ _ _ _ 64 16 _ subCap31_64
    apply reads_split _ _ _ _ 80 16 _ subCap31_80
    apply reads_split _ _ _ _ 96 16 _ subCap31_96
    apply reads_split _ _ _ _ 112 16 _ subCap31_112
    apply reads_split _ _ _ _ 128 16 _ subCap31_128
    apply reads_split _ _ _ _ 144 16 _ subCap31_144
    apply reads_split _ _ _ _ 160 16 _ subCap31_160
    apply reads_split _ _ _ _ 176 16 _ subCap31_176
    apply reads_split _ _ _ _ 192 16 _ subCap31_192
    apply reads_split _ _ _ _ 208 16 _ subCap31_208
    apply reads_split _ _ _ _ 224 16 _ subCap31_224
    apply reads_split _ _ _ _ 240 16 _ subCap31_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
