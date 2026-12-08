module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells10

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage10 (i : Nat) : Nat := (capPage10[i%256]?).getD 0

private theorem subCap10_0 : readsCaps readCapPage10 2560 ((cells10.drop 0).take 16) = some 2576 :=
  by decide +kernel
private theorem subCap10_16 : readsCaps readCapPage10 2576 ((cells10.drop 16).take 16) = some 2592 :=
  by decide +kernel
private theorem subCap10_32 : readsCaps readCapPage10 2592 ((cells10.drop 32).take 16) = some 2608 :=
  by decide +kernel
private theorem subCap10_48 : readsCaps readCapPage10 2608 ((cells10.drop 48).take 16) = some 2624 :=
  by decide +kernel
private theorem subCap10_64 : readsCaps readCapPage10 2624 ((cells10.drop 64).take 16) = some 2640 :=
  by decide +kernel
private theorem subCap10_80 : readsCaps readCapPage10 2640 ((cells10.drop 80).take 16) = some 2656 :=
  by decide +kernel
private theorem subCap10_96 : readsCaps readCapPage10 2656 ((cells10.drop 96).take 16) = some 2672 :=
  by decide +kernel
private theorem subCap10_112 : readsCaps readCapPage10 2672 ((cells10.drop 112).take 16) = some 2688 :=
  by decide +kernel
private theorem subCap10_128 : readsCaps readCapPage10 2688 ((cells10.drop 128).take 16) = some 2704 :=
  by decide +kernel
private theorem subCap10_144 : readsCaps readCapPage10 2704 ((cells10.drop 144).take 16) = some 2720 :=
  by decide +kernel
private theorem subCap10_160 : readsCaps readCapPage10 2720 ((cells10.drop 160).take 16) = some 2736 :=
  by decide +kernel
private theorem subCap10_176 : readsCaps readCapPage10 2736 ((cells10.drop 176).take 16) = some 2752 :=
  by decide +kernel
private theorem subCap10_192 : readsCaps readCapPage10 2752 ((cells10.drop 192).take 16) = some 2768 :=
  by decide +kernel
private theorem subCap10_208 : readsCaps readCapPage10 2768 ((cells10.drop 208).take 16) = some 2784 :=
  by decide +kernel
private theorem subCap10_224 : readsCaps readCapPage10 2784 ((cells10.drop 224).take 16) = some 2800 :=
  by decide +kernel
private theorem subCap10_240 : readsCaps readCapPage10 2800 ((cells10.drop 240).take 16) = some 2816 :=
  by decide +kernel
theorem registeredCap10 : readsCaps capLookup 2560 cells10 = some 2816 := by
  apply reads_congr readCapPage10 capLookup
  · intro i lo hi
    have len : cells10.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=10 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage10 2560 (cells10.drop 0) = some 2816
    apply reads_split _ _ _ _ 0 16 _ subCap10_0
    apply reads_split _ _ _ _ 16 16 _ subCap10_16
    apply reads_split _ _ _ _ 32 16 _ subCap10_32
    apply reads_split _ _ _ _ 48 16 _ subCap10_48
    apply reads_split _ _ _ _ 64 16 _ subCap10_64
    apply reads_split _ _ _ _ 80 16 _ subCap10_80
    apply reads_split _ _ _ _ 96 16 _ subCap10_96
    apply reads_split _ _ _ _ 112 16 _ subCap10_112
    apply reads_split _ _ _ _ 128 16 _ subCap10_128
    apply reads_split _ _ _ _ 144 16 _ subCap10_144
    apply reads_split _ _ _ _ 160 16 _ subCap10_160
    apply reads_split _ _ _ _ 176 16 _ subCap10_176
    apply reads_split _ _ _ _ 192 16 _ subCap10_192
    apply reads_split _ _ _ _ 208 16 _ subCap10_208
    apply reads_split _ _ _ _ 224 16 _ subCap10_224
    apply reads_split _ _ _ _ 240 16 _ subCap10_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
