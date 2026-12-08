module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells57

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage57 (i : Nat) : Nat := (capPage57[i%256]?).getD 0

private theorem subCap57_0 : readsCaps readCapPage57 14592 ((cells57.drop 0).take 16) = some 14608 :=
  by decide +kernel
private theorem subCap57_16 : readsCaps readCapPage57 14608 ((cells57.drop 16).take 16) = some 14624 :=
  by decide +kernel
private theorem subCap57_32 : readsCaps readCapPage57 14624 ((cells57.drop 32).take 16) = some 14640 :=
  by decide +kernel
private theorem subCap57_48 : readsCaps readCapPage57 14640 ((cells57.drop 48).take 16) = some 14656 :=
  by decide +kernel
private theorem subCap57_64 : readsCaps readCapPage57 14656 ((cells57.drop 64).take 16) = some 14672 :=
  by decide +kernel
private theorem subCap57_80 : readsCaps readCapPage57 14672 ((cells57.drop 80).take 16) = some 14688 :=
  by decide +kernel
private theorem subCap57_96 : readsCaps readCapPage57 14688 ((cells57.drop 96).take 16) = some 14704 :=
  by decide +kernel
private theorem subCap57_112 : readsCaps readCapPage57 14704 ((cells57.drop 112).take 16) = some 14720 :=
  by decide +kernel
private theorem subCap57_128 : readsCaps readCapPage57 14720 ((cells57.drop 128).take 16) = some 14736 :=
  by decide +kernel
private theorem subCap57_144 : readsCaps readCapPage57 14736 ((cells57.drop 144).take 16) = some 14752 :=
  by decide +kernel
private theorem subCap57_160 : readsCaps readCapPage57 14752 ((cells57.drop 160).take 16) = some 14768 :=
  by decide +kernel
private theorem subCap57_176 : readsCaps readCapPage57 14768 ((cells57.drop 176).take 16) = some 14784 :=
  by decide +kernel
private theorem subCap57_192 : readsCaps readCapPage57 14784 ((cells57.drop 192).take 16) = some 14800 :=
  by decide +kernel
private theorem subCap57_208 : readsCaps readCapPage57 14800 ((cells57.drop 208).take 16) = some 14816 :=
  by decide +kernel
private theorem subCap57_224 : readsCaps readCapPage57 14816 ((cells57.drop 224).take 16) = some 14832 :=
  by decide +kernel
private theorem subCap57_240 : readsCaps readCapPage57 14832 ((cells57.drop 240).take 16) = some 14848 :=
  by decide +kernel
theorem registeredCap57 : readsCaps capLookup 14592 cells57 = some 14848 := by
  apply reads_congr readCapPage57 capLookup
  · intro i lo hi
    have len : cells57.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=57 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage57 14592 (cells57.drop 0) = some 14848
    apply reads_split _ _ _ _ 0 16 _ subCap57_0
    apply reads_split _ _ _ _ 16 16 _ subCap57_16
    apply reads_split _ _ _ _ 32 16 _ subCap57_32
    apply reads_split _ _ _ _ 48 16 _ subCap57_48
    apply reads_split _ _ _ _ 64 16 _ subCap57_64
    apply reads_split _ _ _ _ 80 16 _ subCap57_80
    apply reads_split _ _ _ _ 96 16 _ subCap57_96
    apply reads_split _ _ _ _ 112 16 _ subCap57_112
    apply reads_split _ _ _ _ 128 16 _ subCap57_128
    apply reads_split _ _ _ _ 144 16 _ subCap57_144
    apply reads_split _ _ _ _ 160 16 _ subCap57_160
    apply reads_split _ _ _ _ 176 16 _ subCap57_176
    apply reads_split _ _ _ _ 192 16 _ subCap57_192
    apply reads_split _ _ _ _ 208 16 _ subCap57_208
    apply reads_split _ _ _ _ 224 16 _ subCap57_224
    apply reads_split _ _ _ _ 240 16 _ subCap57_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
