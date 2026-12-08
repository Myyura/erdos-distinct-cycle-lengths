module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells41

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage41 (i : Nat) : Nat := (capPage41[i%256]?).getD 0

private theorem subCap41_0 : readsCaps readCapPage41 10496 ((cells41.drop 0).take 16) = some 10512 :=
  by decide +kernel
private theorem subCap41_16 : readsCaps readCapPage41 10512 ((cells41.drop 16).take 16) = some 10528 :=
  by decide +kernel
private theorem subCap41_32 : readsCaps readCapPage41 10528 ((cells41.drop 32).take 16) = some 10544 :=
  by decide +kernel
private theorem subCap41_48 : readsCaps readCapPage41 10544 ((cells41.drop 48).take 16) = some 10560 :=
  by decide +kernel
private theorem subCap41_64 : readsCaps readCapPage41 10560 ((cells41.drop 64).take 16) = some 10576 :=
  by decide +kernel
private theorem subCap41_80 : readsCaps readCapPage41 10576 ((cells41.drop 80).take 16) = some 10592 :=
  by decide +kernel
private theorem subCap41_96 : readsCaps readCapPage41 10592 ((cells41.drop 96).take 16) = some 10608 :=
  by decide +kernel
private theorem subCap41_112 : readsCaps readCapPage41 10608 ((cells41.drop 112).take 16) = some 10624 :=
  by decide +kernel
private theorem subCap41_128 : readsCaps readCapPage41 10624 ((cells41.drop 128).take 16) = some 10640 :=
  by decide +kernel
private theorem subCap41_144 : readsCaps readCapPage41 10640 ((cells41.drop 144).take 16) = some 10656 :=
  by decide +kernel
private theorem subCap41_160 : readsCaps readCapPage41 10656 ((cells41.drop 160).take 16) = some 10672 :=
  by decide +kernel
private theorem subCap41_176 : readsCaps readCapPage41 10672 ((cells41.drop 176).take 16) = some 10688 :=
  by decide +kernel
private theorem subCap41_192 : readsCaps readCapPage41 10688 ((cells41.drop 192).take 16) = some 10704 :=
  by decide +kernel
private theorem subCap41_208 : readsCaps readCapPage41 10704 ((cells41.drop 208).take 16) = some 10720 :=
  by decide +kernel
private theorem subCap41_224 : readsCaps readCapPage41 10720 ((cells41.drop 224).take 16) = some 10736 :=
  by decide +kernel
private theorem subCap41_240 : readsCaps readCapPage41 10736 ((cells41.drop 240).take 16) = some 10752 :=
  by decide +kernel
theorem registeredCap41 : readsCaps capLookup 10496 cells41 = some 10752 := by
  apply reads_congr readCapPage41 capLookup
  · intro i lo hi
    have len : cells41.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=41 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage41 10496 (cells41.drop 0) = some 10752
    apply reads_split _ _ _ _ 0 16 _ subCap41_0
    apply reads_split _ _ _ _ 16 16 _ subCap41_16
    apply reads_split _ _ _ _ 32 16 _ subCap41_32
    apply reads_split _ _ _ _ 48 16 _ subCap41_48
    apply reads_split _ _ _ _ 64 16 _ subCap41_64
    apply reads_split _ _ _ _ 80 16 _ subCap41_80
    apply reads_split _ _ _ _ 96 16 _ subCap41_96
    apply reads_split _ _ _ _ 112 16 _ subCap41_112
    apply reads_split _ _ _ _ 128 16 _ subCap41_128
    apply reads_split _ _ _ _ 144 16 _ subCap41_144
    apply reads_split _ _ _ _ 160 16 _ subCap41_160
    apply reads_split _ _ _ _ 176 16 _ subCap41_176
    apply reads_split _ _ _ _ 192 16 _ subCap41_192
    apply reads_split _ _ _ _ 208 16 _ subCap41_208
    apply reads_split _ _ _ _ 224 16 _ subCap41_224
    apply reads_split _ _ _ _ 240 16 _ subCap41_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
