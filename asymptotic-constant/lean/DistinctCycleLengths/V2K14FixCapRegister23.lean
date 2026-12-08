module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells23

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage23 (i : Nat) : Nat := (capPage23[i%256]?).getD 0

private theorem subCap23_0 : readsCaps readCapPage23 5888 ((cells23.drop 0).take 16) = some 5904 :=
  by decide +kernel
private theorem subCap23_16 : readsCaps readCapPage23 5904 ((cells23.drop 16).take 16) = some 5920 :=
  by decide +kernel
private theorem subCap23_32 : readsCaps readCapPage23 5920 ((cells23.drop 32).take 16) = some 5936 :=
  by decide +kernel
private theorem subCap23_48 : readsCaps readCapPage23 5936 ((cells23.drop 48).take 16) = some 5952 :=
  by decide +kernel
private theorem subCap23_64 : readsCaps readCapPage23 5952 ((cells23.drop 64).take 16) = some 5968 :=
  by decide +kernel
private theorem subCap23_80 : readsCaps readCapPage23 5968 ((cells23.drop 80).take 16) = some 5984 :=
  by decide +kernel
private theorem subCap23_96 : readsCaps readCapPage23 5984 ((cells23.drop 96).take 16) = some 6000 :=
  by decide +kernel
private theorem subCap23_112 : readsCaps readCapPage23 6000 ((cells23.drop 112).take 16) = some 6016 :=
  by decide +kernel
private theorem subCap23_128 : readsCaps readCapPage23 6016 ((cells23.drop 128).take 16) = some 6032 :=
  by decide +kernel
private theorem subCap23_144 : readsCaps readCapPage23 6032 ((cells23.drop 144).take 16) = some 6048 :=
  by decide +kernel
private theorem subCap23_160 : readsCaps readCapPage23 6048 ((cells23.drop 160).take 16) = some 6064 :=
  by decide +kernel
private theorem subCap23_176 : readsCaps readCapPage23 6064 ((cells23.drop 176).take 16) = some 6080 :=
  by decide +kernel
private theorem subCap23_192 : readsCaps readCapPage23 6080 ((cells23.drop 192).take 16) = some 6096 :=
  by decide +kernel
private theorem subCap23_208 : readsCaps readCapPage23 6096 ((cells23.drop 208).take 16) = some 6112 :=
  by decide +kernel
private theorem subCap23_224 : readsCaps readCapPage23 6112 ((cells23.drop 224).take 16) = some 6128 :=
  by decide +kernel
private theorem subCap23_240 : readsCaps readCapPage23 6128 ((cells23.drop 240).take 16) = some 6144 :=
  by decide +kernel
theorem registeredCap23 : readsCaps capLookup 5888 cells23 = some 6144 := by
  apply reads_congr readCapPage23 capLookup
  · intro i lo hi
    have len : cells23.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=23 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage23 5888 (cells23.drop 0) = some 6144
    apply reads_split _ _ _ _ 0 16 _ subCap23_0
    apply reads_split _ _ _ _ 16 16 _ subCap23_16
    apply reads_split _ _ _ _ 32 16 _ subCap23_32
    apply reads_split _ _ _ _ 48 16 _ subCap23_48
    apply reads_split _ _ _ _ 64 16 _ subCap23_64
    apply reads_split _ _ _ _ 80 16 _ subCap23_80
    apply reads_split _ _ _ _ 96 16 _ subCap23_96
    apply reads_split _ _ _ _ 112 16 _ subCap23_112
    apply reads_split _ _ _ _ 128 16 _ subCap23_128
    apply reads_split _ _ _ _ 144 16 _ subCap23_144
    apply reads_split _ _ _ _ 160 16 _ subCap23_160
    apply reads_split _ _ _ _ 176 16 _ subCap23_176
    apply reads_split _ _ _ _ 192 16 _ subCap23_192
    apply reads_split _ _ _ _ 208 16 _ subCap23_208
    apply reads_split _ _ _ _ 224 16 _ subCap23_224
    apply reads_split _ _ _ _ 240 16 _ subCap23_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
