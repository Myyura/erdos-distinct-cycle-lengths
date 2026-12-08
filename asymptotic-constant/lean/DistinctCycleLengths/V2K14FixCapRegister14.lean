module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells14

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage14 (i : Nat) : Nat := (capPage14[i%256]?).getD 0

private theorem subCap14_0 : readsCaps readCapPage14 3584 ((cells14.drop 0).take 16) = some 3600 :=
  by decide +kernel
private theorem subCap14_16 : readsCaps readCapPage14 3600 ((cells14.drop 16).take 16) = some 3616 :=
  by decide +kernel
private theorem subCap14_32 : readsCaps readCapPage14 3616 ((cells14.drop 32).take 16) = some 3632 :=
  by decide +kernel
private theorem subCap14_48 : readsCaps readCapPage14 3632 ((cells14.drop 48).take 16) = some 3648 :=
  by decide +kernel
private theorem subCap14_64 : readsCaps readCapPage14 3648 ((cells14.drop 64).take 16) = some 3664 :=
  by decide +kernel
private theorem subCap14_80 : readsCaps readCapPage14 3664 ((cells14.drop 80).take 16) = some 3680 :=
  by decide +kernel
private theorem subCap14_96 : readsCaps readCapPage14 3680 ((cells14.drop 96).take 16) = some 3696 :=
  by decide +kernel
private theorem subCap14_112 : readsCaps readCapPage14 3696 ((cells14.drop 112).take 16) = some 3712 :=
  by decide +kernel
private theorem subCap14_128 : readsCaps readCapPage14 3712 ((cells14.drop 128).take 16) = some 3728 :=
  by decide +kernel
private theorem subCap14_144 : readsCaps readCapPage14 3728 ((cells14.drop 144).take 16) = some 3744 :=
  by decide +kernel
private theorem subCap14_160 : readsCaps readCapPage14 3744 ((cells14.drop 160).take 16) = some 3760 :=
  by decide +kernel
private theorem subCap14_176 : readsCaps readCapPage14 3760 ((cells14.drop 176).take 16) = some 3776 :=
  by decide +kernel
private theorem subCap14_192 : readsCaps readCapPage14 3776 ((cells14.drop 192).take 16) = some 3792 :=
  by decide +kernel
private theorem subCap14_208 : readsCaps readCapPage14 3792 ((cells14.drop 208).take 16) = some 3808 :=
  by decide +kernel
private theorem subCap14_224 : readsCaps readCapPage14 3808 ((cells14.drop 224).take 16) = some 3824 :=
  by decide +kernel
private theorem subCap14_240 : readsCaps readCapPage14 3824 ((cells14.drop 240).take 16) = some 3840 :=
  by decide +kernel
theorem registeredCap14 : readsCaps capLookup 3584 cells14 = some 3840 := by
  apply reads_congr readCapPage14 capLookup
  · intro i lo hi
    have len : cells14.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=14 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage14 3584 (cells14.drop 0) = some 3840
    apply reads_split _ _ _ _ 0 16 _ subCap14_0
    apply reads_split _ _ _ _ 16 16 _ subCap14_16
    apply reads_split _ _ _ _ 32 16 _ subCap14_32
    apply reads_split _ _ _ _ 48 16 _ subCap14_48
    apply reads_split _ _ _ _ 64 16 _ subCap14_64
    apply reads_split _ _ _ _ 80 16 _ subCap14_80
    apply reads_split _ _ _ _ 96 16 _ subCap14_96
    apply reads_split _ _ _ _ 112 16 _ subCap14_112
    apply reads_split _ _ _ _ 128 16 _ subCap14_128
    apply reads_split _ _ _ _ 144 16 _ subCap14_144
    apply reads_split _ _ _ _ 160 16 _ subCap14_160
    apply reads_split _ _ _ _ 176 16 _ subCap14_176
    apply reads_split _ _ _ _ 192 16 _ subCap14_192
    apply reads_split _ _ _ _ 208 16 _ subCap14_208
    apply reads_split _ _ _ _ 224 16 _ subCap14_224
    apply reads_split _ _ _ _ 240 16 _ subCap14_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
