module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells34

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage34 (i : Nat) : Nat := (capPage34[i%256]?).getD 0

private theorem subCap34_0 : readsCaps readCapPage34 8704 ((cells34.drop 0).take 16) = some 8720 :=
  by decide +kernel
private theorem subCap34_16 : readsCaps readCapPage34 8720 ((cells34.drop 16).take 16) = some 8736 :=
  by decide +kernel
private theorem subCap34_32 : readsCaps readCapPage34 8736 ((cells34.drop 32).take 16) = some 8752 :=
  by decide +kernel
private theorem subCap34_48 : readsCaps readCapPage34 8752 ((cells34.drop 48).take 16) = some 8768 :=
  by decide +kernel
private theorem subCap34_64 : readsCaps readCapPage34 8768 ((cells34.drop 64).take 16) = some 8784 :=
  by decide +kernel
private theorem subCap34_80 : readsCaps readCapPage34 8784 ((cells34.drop 80).take 16) = some 8800 :=
  by decide +kernel
private theorem subCap34_96 : readsCaps readCapPage34 8800 ((cells34.drop 96).take 16) = some 8816 :=
  by decide +kernel
private theorem subCap34_112 : readsCaps readCapPage34 8816 ((cells34.drop 112).take 16) = some 8832 :=
  by decide +kernel
private theorem subCap34_128 : readsCaps readCapPage34 8832 ((cells34.drop 128).take 16) = some 8848 :=
  by decide +kernel
private theorem subCap34_144 : readsCaps readCapPage34 8848 ((cells34.drop 144).take 16) = some 8864 :=
  by decide +kernel
private theorem subCap34_160 : readsCaps readCapPage34 8864 ((cells34.drop 160).take 16) = some 8880 :=
  by decide +kernel
private theorem subCap34_176 : readsCaps readCapPage34 8880 ((cells34.drop 176).take 16) = some 8896 :=
  by decide +kernel
private theorem subCap34_192 : readsCaps readCapPage34 8896 ((cells34.drop 192).take 16) = some 8912 :=
  by decide +kernel
private theorem subCap34_208 : readsCaps readCapPage34 8912 ((cells34.drop 208).take 16) = some 8928 :=
  by decide +kernel
private theorem subCap34_224 : readsCaps readCapPage34 8928 ((cells34.drop 224).take 16) = some 8944 :=
  by decide +kernel
private theorem subCap34_240 : readsCaps readCapPage34 8944 ((cells34.drop 240).take 16) = some 8960 :=
  by decide +kernel
theorem registeredCap34 : readsCaps capLookup 8704 cells34 = some 8960 := by
  apply reads_congr readCapPage34 capLookup
  · intro i lo hi
    have len : cells34.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=34 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage34 8704 (cells34.drop 0) = some 8960
    apply reads_split _ _ _ _ 0 16 _ subCap34_0
    apply reads_split _ _ _ _ 16 16 _ subCap34_16
    apply reads_split _ _ _ _ 32 16 _ subCap34_32
    apply reads_split _ _ _ _ 48 16 _ subCap34_48
    apply reads_split _ _ _ _ 64 16 _ subCap34_64
    apply reads_split _ _ _ _ 80 16 _ subCap34_80
    apply reads_split _ _ _ _ 96 16 _ subCap34_96
    apply reads_split _ _ _ _ 112 16 _ subCap34_112
    apply reads_split _ _ _ _ 128 16 _ subCap34_128
    apply reads_split _ _ _ _ 144 16 _ subCap34_144
    apply reads_split _ _ _ _ 160 16 _ subCap34_160
    apply reads_split _ _ _ _ 176 16 _ subCap34_176
    apply reads_split _ _ _ _ 192 16 _ subCap34_192
    apply reads_split _ _ _ _ 208 16 _ subCap34_208
    apply reads_split _ _ _ _ 224 16 _ subCap34_224
    apply reads_split _ _ _ _ 240 16 _ subCap34_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
