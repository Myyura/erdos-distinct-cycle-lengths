module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells22

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage22 (i : Nat) : Nat := (capPage22[i%256]?).getD 0

private theorem subCap22_0 : readsCaps readCapPage22 5632 ((cells22.drop 0).take 16) = some 5648 :=
  by decide +kernel
private theorem subCap22_16 : readsCaps readCapPage22 5648 ((cells22.drop 16).take 16) = some 5664 :=
  by decide +kernel
private theorem subCap22_32 : readsCaps readCapPage22 5664 ((cells22.drop 32).take 16) = some 5680 :=
  by decide +kernel
private theorem subCap22_48 : readsCaps readCapPage22 5680 ((cells22.drop 48).take 16) = some 5696 :=
  by decide +kernel
private theorem subCap22_64 : readsCaps readCapPage22 5696 ((cells22.drop 64).take 16) = some 5712 :=
  by decide +kernel
private theorem subCap22_80 : readsCaps readCapPage22 5712 ((cells22.drop 80).take 16) = some 5728 :=
  by decide +kernel
private theorem subCap22_96 : readsCaps readCapPage22 5728 ((cells22.drop 96).take 16) = some 5744 :=
  by decide +kernel
private theorem subCap22_112 : readsCaps readCapPage22 5744 ((cells22.drop 112).take 16) = some 5760 :=
  by decide +kernel
private theorem subCap22_128 : readsCaps readCapPage22 5760 ((cells22.drop 128).take 16) = some 5776 :=
  by decide +kernel
private theorem subCap22_144 : readsCaps readCapPage22 5776 ((cells22.drop 144).take 16) = some 5792 :=
  by decide +kernel
private theorem subCap22_160 : readsCaps readCapPage22 5792 ((cells22.drop 160).take 16) = some 5808 :=
  by decide +kernel
private theorem subCap22_176 : readsCaps readCapPage22 5808 ((cells22.drop 176).take 16) = some 5824 :=
  by decide +kernel
private theorem subCap22_192 : readsCaps readCapPage22 5824 ((cells22.drop 192).take 16) = some 5840 :=
  by decide +kernel
private theorem subCap22_208 : readsCaps readCapPage22 5840 ((cells22.drop 208).take 16) = some 5856 :=
  by decide +kernel
private theorem subCap22_224 : readsCaps readCapPage22 5856 ((cells22.drop 224).take 16) = some 5872 :=
  by decide +kernel
private theorem subCap22_240 : readsCaps readCapPage22 5872 ((cells22.drop 240).take 16) = some 5888 :=
  by decide +kernel
theorem registeredCap22 : readsCaps capLookup 5632 cells22 = some 5888 := by
  apply reads_congr readCapPage22 capLookup
  · intro i lo hi
    have len : cells22.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=22 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage22 5632 (cells22.drop 0) = some 5888
    apply reads_split _ _ _ _ 0 16 _ subCap22_0
    apply reads_split _ _ _ _ 16 16 _ subCap22_16
    apply reads_split _ _ _ _ 32 16 _ subCap22_32
    apply reads_split _ _ _ _ 48 16 _ subCap22_48
    apply reads_split _ _ _ _ 64 16 _ subCap22_64
    apply reads_split _ _ _ _ 80 16 _ subCap22_80
    apply reads_split _ _ _ _ 96 16 _ subCap22_96
    apply reads_split _ _ _ _ 112 16 _ subCap22_112
    apply reads_split _ _ _ _ 128 16 _ subCap22_128
    apply reads_split _ _ _ _ 144 16 _ subCap22_144
    apply reads_split _ _ _ _ 160 16 _ subCap22_160
    apply reads_split _ _ _ _ 176 16 _ subCap22_176
    apply reads_split _ _ _ _ 192 16 _ subCap22_192
    apply reads_split _ _ _ _ 208 16 _ subCap22_208
    apply reads_split _ _ _ _ 224 16 _ subCap22_224
    apply reads_split _ _ _ _ 240 16 _ subCap22_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
