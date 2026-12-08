module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells26

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage26 (i : Nat) : Nat := (capPage26[i%256]?).getD 0

private theorem subCap26_0 : readsCaps readCapPage26 6656 ((cells26.drop 0).take 16) = some 6672 :=
  by decide +kernel
private theorem subCap26_16 : readsCaps readCapPage26 6672 ((cells26.drop 16).take 16) = some 6688 :=
  by decide +kernel
private theorem subCap26_32 : readsCaps readCapPage26 6688 ((cells26.drop 32).take 16) = some 6704 :=
  by decide +kernel
private theorem subCap26_48 : readsCaps readCapPage26 6704 ((cells26.drop 48).take 16) = some 6720 :=
  by decide +kernel
private theorem subCap26_64 : readsCaps readCapPage26 6720 ((cells26.drop 64).take 16) = some 6736 :=
  by decide +kernel
private theorem subCap26_80 : readsCaps readCapPage26 6736 ((cells26.drop 80).take 16) = some 6752 :=
  by decide +kernel
private theorem subCap26_96 : readsCaps readCapPage26 6752 ((cells26.drop 96).take 16) = some 6768 :=
  by decide +kernel
private theorem subCap26_112 : readsCaps readCapPage26 6768 ((cells26.drop 112).take 16) = some 6784 :=
  by decide +kernel
private theorem subCap26_128 : readsCaps readCapPage26 6784 ((cells26.drop 128).take 16) = some 6800 :=
  by decide +kernel
private theorem subCap26_144 : readsCaps readCapPage26 6800 ((cells26.drop 144).take 16) = some 6816 :=
  by decide +kernel
private theorem subCap26_160 : readsCaps readCapPage26 6816 ((cells26.drop 160).take 16) = some 6832 :=
  by decide +kernel
private theorem subCap26_176 : readsCaps readCapPage26 6832 ((cells26.drop 176).take 16) = some 6848 :=
  by decide +kernel
private theorem subCap26_192 : readsCaps readCapPage26 6848 ((cells26.drop 192).take 16) = some 6864 :=
  by decide +kernel
private theorem subCap26_208 : readsCaps readCapPage26 6864 ((cells26.drop 208).take 16) = some 6880 :=
  by decide +kernel
private theorem subCap26_224 : readsCaps readCapPage26 6880 ((cells26.drop 224).take 16) = some 6896 :=
  by decide +kernel
private theorem subCap26_240 : readsCaps readCapPage26 6896 ((cells26.drop 240).take 16) = some 6912 :=
  by decide +kernel
theorem registeredCap26 : readsCaps capLookup 6656 cells26 = some 6912 := by
  apply reads_congr readCapPage26 capLookup
  · intro i lo hi
    have len : cells26.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=26 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage26 6656 (cells26.drop 0) = some 6912
    apply reads_split _ _ _ _ 0 16 _ subCap26_0
    apply reads_split _ _ _ _ 16 16 _ subCap26_16
    apply reads_split _ _ _ _ 32 16 _ subCap26_32
    apply reads_split _ _ _ _ 48 16 _ subCap26_48
    apply reads_split _ _ _ _ 64 16 _ subCap26_64
    apply reads_split _ _ _ _ 80 16 _ subCap26_80
    apply reads_split _ _ _ _ 96 16 _ subCap26_96
    apply reads_split _ _ _ _ 112 16 _ subCap26_112
    apply reads_split _ _ _ _ 128 16 _ subCap26_128
    apply reads_split _ _ _ _ 144 16 _ subCap26_144
    apply reads_split _ _ _ _ 160 16 _ subCap26_160
    apply reads_split _ _ _ _ 176 16 _ subCap26_176
    apply reads_split _ _ _ _ 192 16 _ subCap26_192
    apply reads_split _ _ _ _ 208 16 _ subCap26_208
    apply reads_split _ _ _ _ 224 16 _ subCap26_224
    apply reads_split _ _ _ _ 240 16 _ subCap26_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
