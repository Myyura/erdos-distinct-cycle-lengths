module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells02

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage2 (i : Nat) : Nat := (capPage2[i%256]?).getD 0

private theorem subCap2_0 : readsCaps readCapPage2 512 ((cells2.drop 0).take 16) = some 528 :=
  by decide +kernel
private theorem subCap2_16 : readsCaps readCapPage2 528 ((cells2.drop 16).take 16) = some 544 :=
  by decide +kernel
private theorem subCap2_32 : readsCaps readCapPage2 544 ((cells2.drop 32).take 16) = some 560 :=
  by decide +kernel
private theorem subCap2_48 : readsCaps readCapPage2 560 ((cells2.drop 48).take 16) = some 576 :=
  by decide +kernel
private theorem subCap2_64 : readsCaps readCapPage2 576 ((cells2.drop 64).take 16) = some 592 :=
  by decide +kernel
private theorem subCap2_80 : readsCaps readCapPage2 592 ((cells2.drop 80).take 16) = some 608 :=
  by decide +kernel
private theorem subCap2_96 : readsCaps readCapPage2 608 ((cells2.drop 96).take 16) = some 624 :=
  by decide +kernel
private theorem subCap2_112 : readsCaps readCapPage2 624 ((cells2.drop 112).take 16) = some 640 :=
  by decide +kernel
private theorem subCap2_128 : readsCaps readCapPage2 640 ((cells2.drop 128).take 16) = some 656 :=
  by decide +kernel
private theorem subCap2_144 : readsCaps readCapPage2 656 ((cells2.drop 144).take 16) = some 672 :=
  by decide +kernel
private theorem subCap2_160 : readsCaps readCapPage2 672 ((cells2.drop 160).take 16) = some 688 :=
  by decide +kernel
private theorem subCap2_176 : readsCaps readCapPage2 688 ((cells2.drop 176).take 16) = some 704 :=
  by decide +kernel
private theorem subCap2_192 : readsCaps readCapPage2 704 ((cells2.drop 192).take 16) = some 720 :=
  by decide +kernel
private theorem subCap2_208 : readsCaps readCapPage2 720 ((cells2.drop 208).take 16) = some 736 :=
  by decide +kernel
private theorem subCap2_224 : readsCaps readCapPage2 736 ((cells2.drop 224).take 16) = some 752 :=
  by decide +kernel
private theorem subCap2_240 : readsCaps readCapPage2 752 ((cells2.drop 240).take 16) = some 768 :=
  by decide +kernel
theorem registeredCap2 : readsCaps capLookup 512 cells2 = some 768 := by
  apply reads_congr readCapPage2 capLookup
  · intro i lo hi
    have len : cells2.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=2 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage2 512 (cells2.drop 0) = some 768
    apply reads_split _ _ _ _ 0 16 _ subCap2_0
    apply reads_split _ _ _ _ 16 16 _ subCap2_16
    apply reads_split _ _ _ _ 32 16 _ subCap2_32
    apply reads_split _ _ _ _ 48 16 _ subCap2_48
    apply reads_split _ _ _ _ 64 16 _ subCap2_64
    apply reads_split _ _ _ _ 80 16 _ subCap2_80
    apply reads_split _ _ _ _ 96 16 _ subCap2_96
    apply reads_split _ _ _ _ 112 16 _ subCap2_112
    apply reads_split _ _ _ _ 128 16 _ subCap2_128
    apply reads_split _ _ _ _ 144 16 _ subCap2_144
    apply reads_split _ _ _ _ 160 16 _ subCap2_160
    apply reads_split _ _ _ _ 176 16 _ subCap2_176
    apply reads_split _ _ _ _ 192 16 _ subCap2_192
    apply reads_split _ _ _ _ 208 16 _ subCap2_208
    apply reads_split _ _ _ _ 224 16 _ subCap2_224
    apply reads_split _ _ _ _ 240 16 _ subCap2_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
