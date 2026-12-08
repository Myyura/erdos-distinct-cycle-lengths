module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells03

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage3 (i : Nat) : Nat := (capPage3[i%256]?).getD 0

private theorem subCap3_0 : readsCaps readCapPage3 768 ((cells3.drop 0).take 16) = some 784 :=
  by decide +kernel
private theorem subCap3_16 : readsCaps readCapPage3 784 ((cells3.drop 16).take 16) = some 800 :=
  by decide +kernel
private theorem subCap3_32 : readsCaps readCapPage3 800 ((cells3.drop 32).take 16) = some 816 :=
  by decide +kernel
private theorem subCap3_48 : readsCaps readCapPage3 816 ((cells3.drop 48).take 16) = some 832 :=
  by decide +kernel
private theorem subCap3_64 : readsCaps readCapPage3 832 ((cells3.drop 64).take 16) = some 848 :=
  by decide +kernel
private theorem subCap3_80 : readsCaps readCapPage3 848 ((cells3.drop 80).take 16) = some 864 :=
  by decide +kernel
private theorem subCap3_96 : readsCaps readCapPage3 864 ((cells3.drop 96).take 16) = some 880 :=
  by decide +kernel
private theorem subCap3_112 : readsCaps readCapPage3 880 ((cells3.drop 112).take 16) = some 896 :=
  by decide +kernel
private theorem subCap3_128 : readsCaps readCapPage3 896 ((cells3.drop 128).take 16) = some 912 :=
  by decide +kernel
private theorem subCap3_144 : readsCaps readCapPage3 912 ((cells3.drop 144).take 16) = some 928 :=
  by decide +kernel
private theorem subCap3_160 : readsCaps readCapPage3 928 ((cells3.drop 160).take 16) = some 944 :=
  by decide +kernel
private theorem subCap3_176 : readsCaps readCapPage3 944 ((cells3.drop 176).take 16) = some 960 :=
  by decide +kernel
private theorem subCap3_192 : readsCaps readCapPage3 960 ((cells3.drop 192).take 16) = some 976 :=
  by decide +kernel
private theorem subCap3_208 : readsCaps readCapPage3 976 ((cells3.drop 208).take 16) = some 992 :=
  by decide +kernel
private theorem subCap3_224 : readsCaps readCapPage3 992 ((cells3.drop 224).take 16) = some 1008 :=
  by decide +kernel
private theorem subCap3_240 : readsCaps readCapPage3 1008 ((cells3.drop 240).take 16) = some 1024 :=
  by decide +kernel
theorem registeredCap3 : readsCaps capLookup 768 cells3 = some 1024 := by
  apply reads_congr readCapPage3 capLookup
  · intro i lo hi
    have len : cells3.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=3 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage3 768 (cells3.drop 0) = some 1024
    apply reads_split _ _ _ _ 0 16 _ subCap3_0
    apply reads_split _ _ _ _ 16 16 _ subCap3_16
    apply reads_split _ _ _ _ 32 16 _ subCap3_32
    apply reads_split _ _ _ _ 48 16 _ subCap3_48
    apply reads_split _ _ _ _ 64 16 _ subCap3_64
    apply reads_split _ _ _ _ 80 16 _ subCap3_80
    apply reads_split _ _ _ _ 96 16 _ subCap3_96
    apply reads_split _ _ _ _ 112 16 _ subCap3_112
    apply reads_split _ _ _ _ 128 16 _ subCap3_128
    apply reads_split _ _ _ _ 144 16 _ subCap3_144
    apply reads_split _ _ _ _ 160 16 _ subCap3_160
    apply reads_split _ _ _ _ 176 16 _ subCap3_176
    apply reads_split _ _ _ _ 192 16 _ subCap3_192
    apply reads_split _ _ _ _ 208 16 _ subCap3_208
    apply reads_split _ _ _ _ 224 16 _ subCap3_224
    apply reads_split _ _ _ _ 240 16 _ subCap3_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
