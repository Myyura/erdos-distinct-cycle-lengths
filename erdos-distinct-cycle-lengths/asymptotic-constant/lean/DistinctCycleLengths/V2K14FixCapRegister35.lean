module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells35

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage35 (i : Nat) : Nat := (capPage35[i%256]?).getD 0

private theorem subCap35_0 : readsCaps readCapPage35 8960 ((cells35.drop 0).take 16) = some 8976 :=
  by decide +kernel
private theorem subCap35_16 : readsCaps readCapPage35 8976 ((cells35.drop 16).take 16) = some 8992 :=
  by decide +kernel
private theorem subCap35_32 : readsCaps readCapPage35 8992 ((cells35.drop 32).take 16) = some 9008 :=
  by decide +kernel
private theorem subCap35_48 : readsCaps readCapPage35 9008 ((cells35.drop 48).take 16) = some 9024 :=
  by decide +kernel
private theorem subCap35_64 : readsCaps readCapPage35 9024 ((cells35.drop 64).take 16) = some 9040 :=
  by decide +kernel
private theorem subCap35_80 : readsCaps readCapPage35 9040 ((cells35.drop 80).take 16) = some 9056 :=
  by decide +kernel
private theorem subCap35_96 : readsCaps readCapPage35 9056 ((cells35.drop 96).take 16) = some 9072 :=
  by decide +kernel
private theorem subCap35_112 : readsCaps readCapPage35 9072 ((cells35.drop 112).take 16) = some 9088 :=
  by decide +kernel
private theorem subCap35_128 : readsCaps readCapPage35 9088 ((cells35.drop 128).take 16) = some 9104 :=
  by decide +kernel
private theorem subCap35_144 : readsCaps readCapPage35 9104 ((cells35.drop 144).take 16) = some 9120 :=
  by decide +kernel
private theorem subCap35_160 : readsCaps readCapPage35 9120 ((cells35.drop 160).take 16) = some 9136 :=
  by decide +kernel
private theorem subCap35_176 : readsCaps readCapPage35 9136 ((cells35.drop 176).take 16) = some 9152 :=
  by decide +kernel
private theorem subCap35_192 : readsCaps readCapPage35 9152 ((cells35.drop 192).take 16) = some 9168 :=
  by decide +kernel
private theorem subCap35_208 : readsCaps readCapPage35 9168 ((cells35.drop 208).take 16) = some 9184 :=
  by decide +kernel
private theorem subCap35_224 : readsCaps readCapPage35 9184 ((cells35.drop 224).take 16) = some 9200 :=
  by decide +kernel
private theorem subCap35_240 : readsCaps readCapPage35 9200 ((cells35.drop 240).take 16) = some 9216 :=
  by decide +kernel
theorem registeredCap35 : readsCaps capLookup 8960 cells35 = some 9216 := by
  apply reads_congr readCapPage35 capLookup
  · intro i lo hi
    have len : cells35.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=35 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage35 8960 (cells35.drop 0) = some 9216
    apply reads_split _ _ _ _ 0 16 _ subCap35_0
    apply reads_split _ _ _ _ 16 16 _ subCap35_16
    apply reads_split _ _ _ _ 32 16 _ subCap35_32
    apply reads_split _ _ _ _ 48 16 _ subCap35_48
    apply reads_split _ _ _ _ 64 16 _ subCap35_64
    apply reads_split _ _ _ _ 80 16 _ subCap35_80
    apply reads_split _ _ _ _ 96 16 _ subCap35_96
    apply reads_split _ _ _ _ 112 16 _ subCap35_112
    apply reads_split _ _ _ _ 128 16 _ subCap35_128
    apply reads_split _ _ _ _ 144 16 _ subCap35_144
    apply reads_split _ _ _ _ 160 16 _ subCap35_160
    apply reads_split _ _ _ _ 176 16 _ subCap35_176
    apply reads_split _ _ _ _ 192 16 _ subCap35_192
    apply reads_split _ _ _ _ 208 16 _ subCap35_208
    apply reads_split _ _ _ _ 224 16 _ subCap35_224
    apply reads_split _ _ _ _ 240 16 _ subCap35_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
