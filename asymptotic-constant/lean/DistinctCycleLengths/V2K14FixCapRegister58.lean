module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells58

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage58 (i : Nat) : Nat := (capPage58[i%256]?).getD 0

private theorem subCap58_0 : readsCaps readCapPage58 14848 ((cells58.drop 0).take 16) = some 14864 :=
  by decide +kernel
private theorem subCap58_16 : readsCaps readCapPage58 14864 ((cells58.drop 16).take 16) = some 14880 :=
  by decide +kernel
private theorem subCap58_32 : readsCaps readCapPage58 14880 ((cells58.drop 32).take 16) = some 14896 :=
  by decide +kernel
private theorem subCap58_48 : readsCaps readCapPage58 14896 ((cells58.drop 48).take 16) = some 14912 :=
  by decide +kernel
private theorem subCap58_64 : readsCaps readCapPage58 14912 ((cells58.drop 64).take 16) = some 14928 :=
  by decide +kernel
private theorem subCap58_80 : readsCaps readCapPage58 14928 ((cells58.drop 80).take 16) = some 14944 :=
  by decide +kernel
private theorem subCap58_96 : readsCaps readCapPage58 14944 ((cells58.drop 96).take 16) = some 14960 :=
  by decide +kernel
private theorem subCap58_112 : readsCaps readCapPage58 14960 ((cells58.drop 112).take 16) = some 14976 :=
  by decide +kernel
private theorem subCap58_128 : readsCaps readCapPage58 14976 ((cells58.drop 128).take 16) = some 14992 :=
  by decide +kernel
private theorem subCap58_144 : readsCaps readCapPage58 14992 ((cells58.drop 144).take 16) = some 15008 :=
  by decide +kernel
private theorem subCap58_160 : readsCaps readCapPage58 15008 ((cells58.drop 160).take 16) = some 15024 :=
  by decide +kernel
private theorem subCap58_176 : readsCaps readCapPage58 15024 ((cells58.drop 176).take 16) = some 15040 :=
  by decide +kernel
private theorem subCap58_192 : readsCaps readCapPage58 15040 ((cells58.drop 192).take 16) = some 15056 :=
  by decide +kernel
private theorem subCap58_208 : readsCaps readCapPage58 15056 ((cells58.drop 208).take 16) = some 15072 :=
  by decide +kernel
private theorem subCap58_224 : readsCaps readCapPage58 15072 ((cells58.drop 224).take 16) = some 15088 :=
  by decide +kernel
private theorem subCap58_240 : readsCaps readCapPage58 15088 ((cells58.drop 240).take 16) = some 15104 :=
  by decide +kernel
theorem registeredCap58 : readsCaps capLookup 14848 cells58 = some 15104 := by
  apply reads_congr readCapPage58 capLookup
  · intro i lo hi
    have len : cells58.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=58 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage58 14848 (cells58.drop 0) = some 15104
    apply reads_split _ _ _ _ 0 16 _ subCap58_0
    apply reads_split _ _ _ _ 16 16 _ subCap58_16
    apply reads_split _ _ _ _ 32 16 _ subCap58_32
    apply reads_split _ _ _ _ 48 16 _ subCap58_48
    apply reads_split _ _ _ _ 64 16 _ subCap58_64
    apply reads_split _ _ _ _ 80 16 _ subCap58_80
    apply reads_split _ _ _ _ 96 16 _ subCap58_96
    apply reads_split _ _ _ _ 112 16 _ subCap58_112
    apply reads_split _ _ _ _ 128 16 _ subCap58_128
    apply reads_split _ _ _ _ 144 16 _ subCap58_144
    apply reads_split _ _ _ _ 160 16 _ subCap58_160
    apply reads_split _ _ _ _ 176 16 _ subCap58_176
    apply reads_split _ _ _ _ 192 16 _ subCap58_192
    apply reads_split _ _ _ _ 208 16 _ subCap58_208
    apply reads_split _ _ _ _ 224 16 _ subCap58_224
    apply reads_split _ _ _ _ 240 16 _ subCap58_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
