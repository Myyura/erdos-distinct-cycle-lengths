module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells15

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage15 (i : Nat) : Nat := (capPage15[i%256]?).getD 0

private theorem subCap15_0 : readsCaps readCapPage15 3840 ((cells15.drop 0).take 16) = some 3856 :=
  by decide +kernel
private theorem subCap15_16 : readsCaps readCapPage15 3856 ((cells15.drop 16).take 16) = some 3872 :=
  by decide +kernel
private theorem subCap15_32 : readsCaps readCapPage15 3872 ((cells15.drop 32).take 16) = some 3888 :=
  by decide +kernel
private theorem subCap15_48 : readsCaps readCapPage15 3888 ((cells15.drop 48).take 16) = some 3904 :=
  by decide +kernel
private theorem subCap15_64 : readsCaps readCapPage15 3904 ((cells15.drop 64).take 16) = some 3920 :=
  by decide +kernel
private theorem subCap15_80 : readsCaps readCapPage15 3920 ((cells15.drop 80).take 16) = some 3936 :=
  by decide +kernel
private theorem subCap15_96 : readsCaps readCapPage15 3936 ((cells15.drop 96).take 16) = some 3952 :=
  by decide +kernel
private theorem subCap15_112 : readsCaps readCapPage15 3952 ((cells15.drop 112).take 16) = some 3968 :=
  by decide +kernel
private theorem subCap15_128 : readsCaps readCapPage15 3968 ((cells15.drop 128).take 16) = some 3984 :=
  by decide +kernel
private theorem subCap15_144 : readsCaps readCapPage15 3984 ((cells15.drop 144).take 16) = some 4000 :=
  by decide +kernel
private theorem subCap15_160 : readsCaps readCapPage15 4000 ((cells15.drop 160).take 16) = some 4016 :=
  by decide +kernel
private theorem subCap15_176 : readsCaps readCapPage15 4016 ((cells15.drop 176).take 16) = some 4032 :=
  by decide +kernel
private theorem subCap15_192 : readsCaps readCapPage15 4032 ((cells15.drop 192).take 16) = some 4048 :=
  by decide +kernel
private theorem subCap15_208 : readsCaps readCapPage15 4048 ((cells15.drop 208).take 16) = some 4064 :=
  by decide +kernel
private theorem subCap15_224 : readsCaps readCapPage15 4064 ((cells15.drop 224).take 16) = some 4080 :=
  by decide +kernel
private theorem subCap15_240 : readsCaps readCapPage15 4080 ((cells15.drop 240).take 16) = some 4096 :=
  by decide +kernel
theorem registeredCap15 : readsCaps capLookup 3840 cells15 = some 4096 := by
  apply reads_congr readCapPage15 capLookup
  · intro i lo hi
    have len : cells15.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=15 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage15 3840 (cells15.drop 0) = some 4096
    apply reads_split _ _ _ _ 0 16 _ subCap15_0
    apply reads_split _ _ _ _ 16 16 _ subCap15_16
    apply reads_split _ _ _ _ 32 16 _ subCap15_32
    apply reads_split _ _ _ _ 48 16 _ subCap15_48
    apply reads_split _ _ _ _ 64 16 _ subCap15_64
    apply reads_split _ _ _ _ 80 16 _ subCap15_80
    apply reads_split _ _ _ _ 96 16 _ subCap15_96
    apply reads_split _ _ _ _ 112 16 _ subCap15_112
    apply reads_split _ _ _ _ 128 16 _ subCap15_128
    apply reads_split _ _ _ _ 144 16 _ subCap15_144
    apply reads_split _ _ _ _ 160 16 _ subCap15_160
    apply reads_split _ _ _ _ 176 16 _ subCap15_176
    apply reads_split _ _ _ _ 192 16 _ subCap15_192
    apply reads_split _ _ _ _ 208 16 _ subCap15_208
    apply reads_split _ _ _ _ 224 16 _ subCap15_224
    apply reads_split _ _ _ _ 240 16 _ subCap15_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
