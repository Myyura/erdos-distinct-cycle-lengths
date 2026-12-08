module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells04

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage4 (i : Nat) : Nat := (capPage4[i%256]?).getD 0

private theorem subCap4_0 : readsCaps readCapPage4 1024 ((cells4.drop 0).take 16) = some 1040 :=
  by decide +kernel
private theorem subCap4_16 : readsCaps readCapPage4 1040 ((cells4.drop 16).take 16) = some 1056 :=
  by decide +kernel
private theorem subCap4_32 : readsCaps readCapPage4 1056 ((cells4.drop 32).take 16) = some 1072 :=
  by decide +kernel
private theorem subCap4_48 : readsCaps readCapPage4 1072 ((cells4.drop 48).take 16) = some 1088 :=
  by decide +kernel
private theorem subCap4_64 : readsCaps readCapPage4 1088 ((cells4.drop 64).take 16) = some 1104 :=
  by decide +kernel
private theorem subCap4_80 : readsCaps readCapPage4 1104 ((cells4.drop 80).take 16) = some 1120 :=
  by decide +kernel
private theorem subCap4_96 : readsCaps readCapPage4 1120 ((cells4.drop 96).take 16) = some 1136 :=
  by decide +kernel
private theorem subCap4_112 : readsCaps readCapPage4 1136 ((cells4.drop 112).take 16) = some 1152 :=
  by decide +kernel
private theorem subCap4_128 : readsCaps readCapPage4 1152 ((cells4.drop 128).take 16) = some 1168 :=
  by decide +kernel
private theorem subCap4_144 : readsCaps readCapPage4 1168 ((cells4.drop 144).take 16) = some 1184 :=
  by decide +kernel
private theorem subCap4_160 : readsCaps readCapPage4 1184 ((cells4.drop 160).take 16) = some 1200 :=
  by decide +kernel
private theorem subCap4_176 : readsCaps readCapPage4 1200 ((cells4.drop 176).take 16) = some 1216 :=
  by decide +kernel
private theorem subCap4_192 : readsCaps readCapPage4 1216 ((cells4.drop 192).take 16) = some 1232 :=
  by decide +kernel
private theorem subCap4_208 : readsCaps readCapPage4 1232 ((cells4.drop 208).take 16) = some 1248 :=
  by decide +kernel
private theorem subCap4_224 : readsCaps readCapPage4 1248 ((cells4.drop 224).take 16) = some 1264 :=
  by decide +kernel
private theorem subCap4_240 : readsCaps readCapPage4 1264 ((cells4.drop 240).take 16) = some 1280 :=
  by decide +kernel
theorem registeredCap4 : readsCaps capLookup 1024 cells4 = some 1280 := by
  apply reads_congr readCapPage4 capLookup
  · intro i lo hi
    have len : cells4.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=4 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage4 1024 (cells4.drop 0) = some 1280
    apply reads_split _ _ _ _ 0 16 _ subCap4_0
    apply reads_split _ _ _ _ 16 16 _ subCap4_16
    apply reads_split _ _ _ _ 32 16 _ subCap4_32
    apply reads_split _ _ _ _ 48 16 _ subCap4_48
    apply reads_split _ _ _ _ 64 16 _ subCap4_64
    apply reads_split _ _ _ _ 80 16 _ subCap4_80
    apply reads_split _ _ _ _ 96 16 _ subCap4_96
    apply reads_split _ _ _ _ 112 16 _ subCap4_112
    apply reads_split _ _ _ _ 128 16 _ subCap4_128
    apply reads_split _ _ _ _ 144 16 _ subCap4_144
    apply reads_split _ _ _ _ 160 16 _ subCap4_160
    apply reads_split _ _ _ _ 176 16 _ subCap4_176
    apply reads_split _ _ _ _ 192 16 _ subCap4_192
    apply reads_split _ _ _ _ 208 16 _ subCap4_208
    apply reads_split _ _ _ _ 224 16 _ subCap4_224
    apply reads_split _ _ _ _ 240 16 _ subCap4_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
