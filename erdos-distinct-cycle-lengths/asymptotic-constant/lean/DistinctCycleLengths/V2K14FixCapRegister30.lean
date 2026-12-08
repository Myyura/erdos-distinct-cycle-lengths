module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells30

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage30 (i : Nat) : Nat := (capPage30[i%256]?).getD 0

private theorem subCap30_0 : readsCaps readCapPage30 7680 ((cells30.drop 0).take 16) = some 7696 :=
  by decide +kernel
private theorem subCap30_16 : readsCaps readCapPage30 7696 ((cells30.drop 16).take 16) = some 7712 :=
  by decide +kernel
private theorem subCap30_32 : readsCaps readCapPage30 7712 ((cells30.drop 32).take 16) = some 7728 :=
  by decide +kernel
private theorem subCap30_48 : readsCaps readCapPage30 7728 ((cells30.drop 48).take 16) = some 7744 :=
  by decide +kernel
private theorem subCap30_64 : readsCaps readCapPage30 7744 ((cells30.drop 64).take 16) = some 7760 :=
  by decide +kernel
private theorem subCap30_80 : readsCaps readCapPage30 7760 ((cells30.drop 80).take 16) = some 7776 :=
  by decide +kernel
private theorem subCap30_96 : readsCaps readCapPage30 7776 ((cells30.drop 96).take 16) = some 7792 :=
  by decide +kernel
private theorem subCap30_112 : readsCaps readCapPage30 7792 ((cells30.drop 112).take 16) = some 7808 :=
  by decide +kernel
private theorem subCap30_128 : readsCaps readCapPage30 7808 ((cells30.drop 128).take 16) = some 7824 :=
  by decide +kernel
private theorem subCap30_144 : readsCaps readCapPage30 7824 ((cells30.drop 144).take 16) = some 7840 :=
  by decide +kernel
private theorem subCap30_160 : readsCaps readCapPage30 7840 ((cells30.drop 160).take 16) = some 7856 :=
  by decide +kernel
private theorem subCap30_176 : readsCaps readCapPage30 7856 ((cells30.drop 176).take 16) = some 7872 :=
  by decide +kernel
private theorem subCap30_192 : readsCaps readCapPage30 7872 ((cells30.drop 192).take 16) = some 7888 :=
  by decide +kernel
private theorem subCap30_208 : readsCaps readCapPage30 7888 ((cells30.drop 208).take 16) = some 7904 :=
  by decide +kernel
private theorem subCap30_224 : readsCaps readCapPage30 7904 ((cells30.drop 224).take 16) = some 7920 :=
  by decide +kernel
private theorem subCap30_240 : readsCaps readCapPage30 7920 ((cells30.drop 240).take 16) = some 7936 :=
  by decide +kernel
theorem registeredCap30 : readsCaps capLookup 7680 cells30 = some 7936 := by
  apply reads_congr readCapPage30 capLookup
  · intro i lo hi
    have len : cells30.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=30 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage30 7680 (cells30.drop 0) = some 7936
    apply reads_split _ _ _ _ 0 16 _ subCap30_0
    apply reads_split _ _ _ _ 16 16 _ subCap30_16
    apply reads_split _ _ _ _ 32 16 _ subCap30_32
    apply reads_split _ _ _ _ 48 16 _ subCap30_48
    apply reads_split _ _ _ _ 64 16 _ subCap30_64
    apply reads_split _ _ _ _ 80 16 _ subCap30_80
    apply reads_split _ _ _ _ 96 16 _ subCap30_96
    apply reads_split _ _ _ _ 112 16 _ subCap30_112
    apply reads_split _ _ _ _ 128 16 _ subCap30_128
    apply reads_split _ _ _ _ 144 16 _ subCap30_144
    apply reads_split _ _ _ _ 160 16 _ subCap30_160
    apply reads_split _ _ _ _ 176 16 _ subCap30_176
    apply reads_split _ _ _ _ 192 16 _ subCap30_192
    apply reads_split _ _ _ _ 208 16 _ subCap30_208
    apply reads_split _ _ _ _ 224 16 _ subCap30_224
    apply reads_split _ _ _ _ 240 16 _ subCap30_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
