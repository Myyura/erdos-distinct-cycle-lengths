module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells27

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage27 (i : Nat) : Nat := (capPage27[i%256]?).getD 0

private theorem subCap27_0 : readsCaps readCapPage27 6912 ((cells27.drop 0).take 16) = some 6928 :=
  by decide +kernel
private theorem subCap27_16 : readsCaps readCapPage27 6928 ((cells27.drop 16).take 16) = some 6944 :=
  by decide +kernel
private theorem subCap27_32 : readsCaps readCapPage27 6944 ((cells27.drop 32).take 16) = some 6960 :=
  by decide +kernel
private theorem subCap27_48 : readsCaps readCapPage27 6960 ((cells27.drop 48).take 16) = some 6976 :=
  by decide +kernel
private theorem subCap27_64 : readsCaps readCapPage27 6976 ((cells27.drop 64).take 16) = some 6992 :=
  by decide +kernel
private theorem subCap27_80 : readsCaps readCapPage27 6992 ((cells27.drop 80).take 16) = some 7008 :=
  by decide +kernel
private theorem subCap27_96 : readsCaps readCapPage27 7008 ((cells27.drop 96).take 16) = some 7024 :=
  by decide +kernel
private theorem subCap27_112 : readsCaps readCapPage27 7024 ((cells27.drop 112).take 16) = some 7040 :=
  by decide +kernel
private theorem subCap27_128 : readsCaps readCapPage27 7040 ((cells27.drop 128).take 16) = some 7056 :=
  by decide +kernel
private theorem subCap27_144 : readsCaps readCapPage27 7056 ((cells27.drop 144).take 16) = some 7072 :=
  by decide +kernel
private theorem subCap27_160 : readsCaps readCapPage27 7072 ((cells27.drop 160).take 16) = some 7088 :=
  by decide +kernel
private theorem subCap27_176 : readsCaps readCapPage27 7088 ((cells27.drop 176).take 16) = some 7104 :=
  by decide +kernel
private theorem subCap27_192 : readsCaps readCapPage27 7104 ((cells27.drop 192).take 16) = some 7120 :=
  by decide +kernel
private theorem subCap27_208 : readsCaps readCapPage27 7120 ((cells27.drop 208).take 16) = some 7136 :=
  by decide +kernel
private theorem subCap27_224 : readsCaps readCapPage27 7136 ((cells27.drop 224).take 16) = some 7152 :=
  by decide +kernel
private theorem subCap27_240 : readsCaps readCapPage27 7152 ((cells27.drop 240).take 16) = some 7168 :=
  by decide +kernel
theorem registeredCap27 : readsCaps capLookup 6912 cells27 = some 7168 := by
  apply reads_congr readCapPage27 capLookup
  · intro i lo hi
    have len : cells27.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=27 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage27 6912 (cells27.drop 0) = some 7168
    apply reads_split _ _ _ _ 0 16 _ subCap27_0
    apply reads_split _ _ _ _ 16 16 _ subCap27_16
    apply reads_split _ _ _ _ 32 16 _ subCap27_32
    apply reads_split _ _ _ _ 48 16 _ subCap27_48
    apply reads_split _ _ _ _ 64 16 _ subCap27_64
    apply reads_split _ _ _ _ 80 16 _ subCap27_80
    apply reads_split _ _ _ _ 96 16 _ subCap27_96
    apply reads_split _ _ _ _ 112 16 _ subCap27_112
    apply reads_split _ _ _ _ 128 16 _ subCap27_128
    apply reads_split _ _ _ _ 144 16 _ subCap27_144
    apply reads_split _ _ _ _ 160 16 _ subCap27_160
    apply reads_split _ _ _ _ 176 16 _ subCap27_176
    apply reads_split _ _ _ _ 192 16 _ subCap27_192
    apply reads_split _ _ _ _ 208 16 _ subCap27_208
    apply reads_split _ _ _ _ 224 16 _ subCap27_224
    apply reads_split _ _ _ _ 240 16 _ subCap27_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
