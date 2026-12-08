module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells11

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage11 (i : Nat) : Nat := (capPage11[i%256]?).getD 0

private theorem subCap11_0 : readsCaps readCapPage11 2816 ((cells11.drop 0).take 16) = some 2832 :=
  by decide +kernel
private theorem subCap11_16 : readsCaps readCapPage11 2832 ((cells11.drop 16).take 16) = some 2848 :=
  by decide +kernel
private theorem subCap11_32 : readsCaps readCapPage11 2848 ((cells11.drop 32).take 16) = some 2864 :=
  by decide +kernel
private theorem subCap11_48 : readsCaps readCapPage11 2864 ((cells11.drop 48).take 16) = some 2880 :=
  by decide +kernel
private theorem subCap11_64 : readsCaps readCapPage11 2880 ((cells11.drop 64).take 16) = some 2896 :=
  by decide +kernel
private theorem subCap11_80 : readsCaps readCapPage11 2896 ((cells11.drop 80).take 16) = some 2912 :=
  by decide +kernel
private theorem subCap11_96 : readsCaps readCapPage11 2912 ((cells11.drop 96).take 16) = some 2928 :=
  by decide +kernel
private theorem subCap11_112 : readsCaps readCapPage11 2928 ((cells11.drop 112).take 16) = some 2944 :=
  by decide +kernel
private theorem subCap11_128 : readsCaps readCapPage11 2944 ((cells11.drop 128).take 16) = some 2960 :=
  by decide +kernel
private theorem subCap11_144 : readsCaps readCapPage11 2960 ((cells11.drop 144).take 16) = some 2976 :=
  by decide +kernel
private theorem subCap11_160 : readsCaps readCapPage11 2976 ((cells11.drop 160).take 16) = some 2992 :=
  by decide +kernel
private theorem subCap11_176 : readsCaps readCapPage11 2992 ((cells11.drop 176).take 16) = some 3008 :=
  by decide +kernel
private theorem subCap11_192 : readsCaps readCapPage11 3008 ((cells11.drop 192).take 16) = some 3024 :=
  by decide +kernel
private theorem subCap11_208 : readsCaps readCapPage11 3024 ((cells11.drop 208).take 16) = some 3040 :=
  by decide +kernel
private theorem subCap11_224 : readsCaps readCapPage11 3040 ((cells11.drop 224).take 16) = some 3056 :=
  by decide +kernel
private theorem subCap11_240 : readsCaps readCapPage11 3056 ((cells11.drop 240).take 16) = some 3072 :=
  by decide +kernel
theorem registeredCap11 : readsCaps capLookup 2816 cells11 = some 3072 := by
  apply reads_congr readCapPage11 capLookup
  · intro i lo hi
    have len : cells11.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=11 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage11 2816 (cells11.drop 0) = some 3072
    apply reads_split _ _ _ _ 0 16 _ subCap11_0
    apply reads_split _ _ _ _ 16 16 _ subCap11_16
    apply reads_split _ _ _ _ 32 16 _ subCap11_32
    apply reads_split _ _ _ _ 48 16 _ subCap11_48
    apply reads_split _ _ _ _ 64 16 _ subCap11_64
    apply reads_split _ _ _ _ 80 16 _ subCap11_80
    apply reads_split _ _ _ _ 96 16 _ subCap11_96
    apply reads_split _ _ _ _ 112 16 _ subCap11_112
    apply reads_split _ _ _ _ 128 16 _ subCap11_128
    apply reads_split _ _ _ _ 144 16 _ subCap11_144
    apply reads_split _ _ _ _ 160 16 _ subCap11_160
    apply reads_split _ _ _ _ 176 16 _ subCap11_176
    apply reads_split _ _ _ _ 192 16 _ subCap11_192
    apply reads_split _ _ _ _ 208 16 _ subCap11_208
    apply reads_split _ _ _ _ 224 16 _ subCap11_224
    apply reads_split _ _ _ _ 240 16 _ subCap11_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
