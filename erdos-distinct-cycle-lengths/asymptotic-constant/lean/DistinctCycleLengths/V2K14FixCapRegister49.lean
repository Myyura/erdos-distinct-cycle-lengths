module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells49

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage49 (i : Nat) : Nat := (capPage49[i%256]?).getD 0

private theorem subCap49_0 : readsCaps readCapPage49 12544 ((cells49.drop 0).take 16) = some 12560 :=
  by decide +kernel
private theorem subCap49_16 : readsCaps readCapPage49 12560 ((cells49.drop 16).take 16) = some 12576 :=
  by decide +kernel
private theorem subCap49_32 : readsCaps readCapPage49 12576 ((cells49.drop 32).take 16) = some 12592 :=
  by decide +kernel
private theorem subCap49_48 : readsCaps readCapPage49 12592 ((cells49.drop 48).take 16) = some 12608 :=
  by decide +kernel
private theorem subCap49_64 : readsCaps readCapPage49 12608 ((cells49.drop 64).take 16) = some 12624 :=
  by decide +kernel
private theorem subCap49_80 : readsCaps readCapPage49 12624 ((cells49.drop 80).take 16) = some 12640 :=
  by decide +kernel
private theorem subCap49_96 : readsCaps readCapPage49 12640 ((cells49.drop 96).take 16) = some 12656 :=
  by decide +kernel
private theorem subCap49_112 : readsCaps readCapPage49 12656 ((cells49.drop 112).take 16) = some 12672 :=
  by decide +kernel
private theorem subCap49_128 : readsCaps readCapPage49 12672 ((cells49.drop 128).take 16) = some 12688 :=
  by decide +kernel
private theorem subCap49_144 : readsCaps readCapPage49 12688 ((cells49.drop 144).take 16) = some 12704 :=
  by decide +kernel
private theorem subCap49_160 : readsCaps readCapPage49 12704 ((cells49.drop 160).take 16) = some 12720 :=
  by decide +kernel
private theorem subCap49_176 : readsCaps readCapPage49 12720 ((cells49.drop 176).take 16) = some 12736 :=
  by decide +kernel
private theorem subCap49_192 : readsCaps readCapPage49 12736 ((cells49.drop 192).take 16) = some 12752 :=
  by decide +kernel
private theorem subCap49_208 : readsCaps readCapPage49 12752 ((cells49.drop 208).take 16) = some 12768 :=
  by decide +kernel
private theorem subCap49_224 : readsCaps readCapPage49 12768 ((cells49.drop 224).take 16) = some 12784 :=
  by decide +kernel
private theorem subCap49_240 : readsCaps readCapPage49 12784 ((cells49.drop 240).take 16) = some 12800 :=
  by decide +kernel
theorem registeredCap49 : readsCaps capLookup 12544 cells49 = some 12800 := by
  apply reads_congr readCapPage49 capLookup
  · intro i lo hi
    have len : cells49.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=49 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage49 12544 (cells49.drop 0) = some 12800
    apply reads_split _ _ _ _ 0 16 _ subCap49_0
    apply reads_split _ _ _ _ 16 16 _ subCap49_16
    apply reads_split _ _ _ _ 32 16 _ subCap49_32
    apply reads_split _ _ _ _ 48 16 _ subCap49_48
    apply reads_split _ _ _ _ 64 16 _ subCap49_64
    apply reads_split _ _ _ _ 80 16 _ subCap49_80
    apply reads_split _ _ _ _ 96 16 _ subCap49_96
    apply reads_split _ _ _ _ 112 16 _ subCap49_112
    apply reads_split _ _ _ _ 128 16 _ subCap49_128
    apply reads_split _ _ _ _ 144 16 _ subCap49_144
    apply reads_split _ _ _ _ 160 16 _ subCap49_160
    apply reads_split _ _ _ _ 176 16 _ subCap49_176
    apply reads_split _ _ _ _ 192 16 _ subCap49_192
    apply reads_split _ _ _ _ 208 16 _ subCap49_208
    apply reads_split _ _ _ _ 224 16 _ subCap49_224
    apply reads_split _ _ _ _ 240 16 _ subCap49_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
