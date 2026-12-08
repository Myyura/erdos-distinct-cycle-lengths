module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells19

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage19 (i : Nat) : Nat := (capPage19[i%256]?).getD 0

private theorem subCap19_0 : readsCaps readCapPage19 4864 ((cells19.drop 0).take 16) = some 4880 :=
  by decide +kernel
private theorem subCap19_16 : readsCaps readCapPage19 4880 ((cells19.drop 16).take 16) = some 4896 :=
  by decide +kernel
private theorem subCap19_32 : readsCaps readCapPage19 4896 ((cells19.drop 32).take 16) = some 4912 :=
  by decide +kernel
private theorem subCap19_48 : readsCaps readCapPage19 4912 ((cells19.drop 48).take 16) = some 4928 :=
  by decide +kernel
private theorem subCap19_64 : readsCaps readCapPage19 4928 ((cells19.drop 64).take 16) = some 4944 :=
  by decide +kernel
private theorem subCap19_80 : readsCaps readCapPage19 4944 ((cells19.drop 80).take 16) = some 4960 :=
  by decide +kernel
private theorem subCap19_96 : readsCaps readCapPage19 4960 ((cells19.drop 96).take 16) = some 4976 :=
  by decide +kernel
private theorem subCap19_112 : readsCaps readCapPage19 4976 ((cells19.drop 112).take 16) = some 4992 :=
  by decide +kernel
private theorem subCap19_128 : readsCaps readCapPage19 4992 ((cells19.drop 128).take 16) = some 5008 :=
  by decide +kernel
private theorem subCap19_144 : readsCaps readCapPage19 5008 ((cells19.drop 144).take 16) = some 5024 :=
  by decide +kernel
private theorem subCap19_160 : readsCaps readCapPage19 5024 ((cells19.drop 160).take 16) = some 5040 :=
  by decide +kernel
private theorem subCap19_176 : readsCaps readCapPage19 5040 ((cells19.drop 176).take 16) = some 5056 :=
  by decide +kernel
private theorem subCap19_192 : readsCaps readCapPage19 5056 ((cells19.drop 192).take 16) = some 5072 :=
  by decide +kernel
private theorem subCap19_208 : readsCaps readCapPage19 5072 ((cells19.drop 208).take 16) = some 5088 :=
  by decide +kernel
private theorem subCap19_224 : readsCaps readCapPage19 5088 ((cells19.drop 224).take 16) = some 5104 :=
  by decide +kernel
private theorem subCap19_240 : readsCaps readCapPage19 5104 ((cells19.drop 240).take 16) = some 5120 :=
  by decide +kernel
theorem registeredCap19 : readsCaps capLookup 4864 cells19 = some 5120 := by
  apply reads_congr readCapPage19 capLookup
  · intro i lo hi
    have len : cells19.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=19 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage19 4864 (cells19.drop 0) = some 5120
    apply reads_split _ _ _ _ 0 16 _ subCap19_0
    apply reads_split _ _ _ _ 16 16 _ subCap19_16
    apply reads_split _ _ _ _ 32 16 _ subCap19_32
    apply reads_split _ _ _ _ 48 16 _ subCap19_48
    apply reads_split _ _ _ _ 64 16 _ subCap19_64
    apply reads_split _ _ _ _ 80 16 _ subCap19_80
    apply reads_split _ _ _ _ 96 16 _ subCap19_96
    apply reads_split _ _ _ _ 112 16 _ subCap19_112
    apply reads_split _ _ _ _ 128 16 _ subCap19_128
    apply reads_split _ _ _ _ 144 16 _ subCap19_144
    apply reads_split _ _ _ _ 160 16 _ subCap19_160
    apply reads_split _ _ _ _ 176 16 _ subCap19_176
    apply reads_split _ _ _ _ 192 16 _ subCap19_192
    apply reads_split _ _ _ _ 208 16 _ subCap19_208
    apply reads_split _ _ _ _ 224 16 _ subCap19_224
    apply reads_split _ _ _ _ 240 16 _ subCap19_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
