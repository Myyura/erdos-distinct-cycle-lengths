module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells18

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage18 (i : Nat) : Nat := (capPage18[i%256]?).getD 0

private theorem subCap18_0 : readsCaps readCapPage18 4608 ((cells18.drop 0).take 16) = some 4624 :=
  by decide +kernel
private theorem subCap18_16 : readsCaps readCapPage18 4624 ((cells18.drop 16).take 16) = some 4640 :=
  by decide +kernel
private theorem subCap18_32 : readsCaps readCapPage18 4640 ((cells18.drop 32).take 16) = some 4656 :=
  by decide +kernel
private theorem subCap18_48 : readsCaps readCapPage18 4656 ((cells18.drop 48).take 16) = some 4672 :=
  by decide +kernel
private theorem subCap18_64 : readsCaps readCapPage18 4672 ((cells18.drop 64).take 16) = some 4688 :=
  by decide +kernel
private theorem subCap18_80 : readsCaps readCapPage18 4688 ((cells18.drop 80).take 16) = some 4704 :=
  by decide +kernel
private theorem subCap18_96 : readsCaps readCapPage18 4704 ((cells18.drop 96).take 16) = some 4720 :=
  by decide +kernel
private theorem subCap18_112 : readsCaps readCapPage18 4720 ((cells18.drop 112).take 16) = some 4736 :=
  by decide +kernel
private theorem subCap18_128 : readsCaps readCapPage18 4736 ((cells18.drop 128).take 16) = some 4752 :=
  by decide +kernel
private theorem subCap18_144 : readsCaps readCapPage18 4752 ((cells18.drop 144).take 16) = some 4768 :=
  by decide +kernel
private theorem subCap18_160 : readsCaps readCapPage18 4768 ((cells18.drop 160).take 16) = some 4784 :=
  by decide +kernel
private theorem subCap18_176 : readsCaps readCapPage18 4784 ((cells18.drop 176).take 16) = some 4800 :=
  by decide +kernel
private theorem subCap18_192 : readsCaps readCapPage18 4800 ((cells18.drop 192).take 16) = some 4816 :=
  by decide +kernel
private theorem subCap18_208 : readsCaps readCapPage18 4816 ((cells18.drop 208).take 16) = some 4832 :=
  by decide +kernel
private theorem subCap18_224 : readsCaps readCapPage18 4832 ((cells18.drop 224).take 16) = some 4848 :=
  by decide +kernel
private theorem subCap18_240 : readsCaps readCapPage18 4848 ((cells18.drop 240).take 16) = some 4864 :=
  by decide +kernel
theorem registeredCap18 : readsCaps capLookup 4608 cells18 = some 4864 := by
  apply reads_congr readCapPage18 capLookup
  · intro i lo hi
    have len : cells18.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=18 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage18 4608 (cells18.drop 0) = some 4864
    apply reads_split _ _ _ _ 0 16 _ subCap18_0
    apply reads_split _ _ _ _ 16 16 _ subCap18_16
    apply reads_split _ _ _ _ 32 16 _ subCap18_32
    apply reads_split _ _ _ _ 48 16 _ subCap18_48
    apply reads_split _ _ _ _ 64 16 _ subCap18_64
    apply reads_split _ _ _ _ 80 16 _ subCap18_80
    apply reads_split _ _ _ _ 96 16 _ subCap18_96
    apply reads_split _ _ _ _ 112 16 _ subCap18_112
    apply reads_split _ _ _ _ 128 16 _ subCap18_128
    apply reads_split _ _ _ _ 144 16 _ subCap18_144
    apply reads_split _ _ _ _ 160 16 _ subCap18_160
    apply reads_split _ _ _ _ 176 16 _ subCap18_176
    apply reads_split _ _ _ _ 192 16 _ subCap18_192
    apply reads_split _ _ _ _ 208 16 _ subCap18_208
    apply reads_split _ _ _ _ 224 16 _ subCap18_224
    apply reads_split _ _ _ _ 240 16 _ subCap18_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
