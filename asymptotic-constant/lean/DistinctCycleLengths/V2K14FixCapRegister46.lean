module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells46

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage46 (i : Nat) : Nat := (capPage46[i%256]?).getD 0

private theorem subCap46_0 : readsCaps readCapPage46 11776 ((cells46.drop 0).take 16) = some 11792 :=
  by decide +kernel
private theorem subCap46_16 : readsCaps readCapPage46 11792 ((cells46.drop 16).take 16) = some 11808 :=
  by decide +kernel
private theorem subCap46_32 : readsCaps readCapPage46 11808 ((cells46.drop 32).take 16) = some 11824 :=
  by decide +kernel
private theorem subCap46_48 : readsCaps readCapPage46 11824 ((cells46.drop 48).take 16) = some 11840 :=
  by decide +kernel
private theorem subCap46_64 : readsCaps readCapPage46 11840 ((cells46.drop 64).take 16) = some 11856 :=
  by decide +kernel
private theorem subCap46_80 : readsCaps readCapPage46 11856 ((cells46.drop 80).take 16) = some 11872 :=
  by decide +kernel
private theorem subCap46_96 : readsCaps readCapPage46 11872 ((cells46.drop 96).take 16) = some 11888 :=
  by decide +kernel
private theorem subCap46_112 : readsCaps readCapPage46 11888 ((cells46.drop 112).take 16) = some 11904 :=
  by decide +kernel
private theorem subCap46_128 : readsCaps readCapPage46 11904 ((cells46.drop 128).take 16) = some 11920 :=
  by decide +kernel
private theorem subCap46_144 : readsCaps readCapPage46 11920 ((cells46.drop 144).take 16) = some 11936 :=
  by decide +kernel
private theorem subCap46_160 : readsCaps readCapPage46 11936 ((cells46.drop 160).take 16) = some 11952 :=
  by decide +kernel
private theorem subCap46_176 : readsCaps readCapPage46 11952 ((cells46.drop 176).take 16) = some 11968 :=
  by decide +kernel
private theorem subCap46_192 : readsCaps readCapPage46 11968 ((cells46.drop 192).take 16) = some 11984 :=
  by decide +kernel
private theorem subCap46_208 : readsCaps readCapPage46 11984 ((cells46.drop 208).take 16) = some 12000 :=
  by decide +kernel
private theorem subCap46_224 : readsCaps readCapPage46 12000 ((cells46.drop 224).take 16) = some 12016 :=
  by decide +kernel
private theorem subCap46_240 : readsCaps readCapPage46 12016 ((cells46.drop 240).take 16) = some 12032 :=
  by decide +kernel
theorem registeredCap46 : readsCaps capLookup 11776 cells46 = some 12032 := by
  apply reads_congr readCapPage46 capLookup
  · intro i lo hi
    have len : cells46.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=46 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage46 11776 (cells46.drop 0) = some 12032
    apply reads_split _ _ _ _ 0 16 _ subCap46_0
    apply reads_split _ _ _ _ 16 16 _ subCap46_16
    apply reads_split _ _ _ _ 32 16 _ subCap46_32
    apply reads_split _ _ _ _ 48 16 _ subCap46_48
    apply reads_split _ _ _ _ 64 16 _ subCap46_64
    apply reads_split _ _ _ _ 80 16 _ subCap46_80
    apply reads_split _ _ _ _ 96 16 _ subCap46_96
    apply reads_split _ _ _ _ 112 16 _ subCap46_112
    apply reads_split _ _ _ _ 128 16 _ subCap46_128
    apply reads_split _ _ _ _ 144 16 _ subCap46_144
    apply reads_split _ _ _ _ 160 16 _ subCap46_160
    apply reads_split _ _ _ _ 176 16 _ subCap46_176
    apply reads_split _ _ _ _ 192 16 _ subCap46_192
    apply reads_split _ _ _ _ 208 16 _ subCap46_208
    apply reads_split _ _ _ _ 224 16 _ subCap46_224
    apply reads_split _ _ _ _ 240 16 _ subCap46_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
