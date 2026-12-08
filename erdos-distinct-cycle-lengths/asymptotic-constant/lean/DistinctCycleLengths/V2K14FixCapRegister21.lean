module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells21

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage21 (i : Nat) : Nat := (capPage21[i%256]?).getD 0

private theorem subCap21_0 : readsCaps readCapPage21 5376 ((cells21.drop 0).take 16) = some 5392 :=
  by decide +kernel
private theorem subCap21_16 : readsCaps readCapPage21 5392 ((cells21.drop 16).take 16) = some 5408 :=
  by decide +kernel
private theorem subCap21_32 : readsCaps readCapPage21 5408 ((cells21.drop 32).take 16) = some 5424 :=
  by decide +kernel
private theorem subCap21_48 : readsCaps readCapPage21 5424 ((cells21.drop 48).take 16) = some 5440 :=
  by decide +kernel
private theorem subCap21_64 : readsCaps readCapPage21 5440 ((cells21.drop 64).take 16) = some 5456 :=
  by decide +kernel
private theorem subCap21_80 : readsCaps readCapPage21 5456 ((cells21.drop 80).take 16) = some 5472 :=
  by decide +kernel
private theorem subCap21_96 : readsCaps readCapPage21 5472 ((cells21.drop 96).take 16) = some 5488 :=
  by decide +kernel
private theorem subCap21_112 : readsCaps readCapPage21 5488 ((cells21.drop 112).take 16) = some 5504 :=
  by decide +kernel
private theorem subCap21_128 : readsCaps readCapPage21 5504 ((cells21.drop 128).take 16) = some 5520 :=
  by decide +kernel
private theorem subCap21_144 : readsCaps readCapPage21 5520 ((cells21.drop 144).take 16) = some 5536 :=
  by decide +kernel
private theorem subCap21_160 : readsCaps readCapPage21 5536 ((cells21.drop 160).take 16) = some 5552 :=
  by decide +kernel
private theorem subCap21_176 : readsCaps readCapPage21 5552 ((cells21.drop 176).take 16) = some 5568 :=
  by decide +kernel
private theorem subCap21_192 : readsCaps readCapPage21 5568 ((cells21.drop 192).take 16) = some 5584 :=
  by decide +kernel
private theorem subCap21_208 : readsCaps readCapPage21 5584 ((cells21.drop 208).take 16) = some 5600 :=
  by decide +kernel
private theorem subCap21_224 : readsCaps readCapPage21 5600 ((cells21.drop 224).take 16) = some 5616 :=
  by decide +kernel
private theorem subCap21_240 : readsCaps readCapPage21 5616 ((cells21.drop 240).take 16) = some 5632 :=
  by decide +kernel
theorem registeredCap21 : readsCaps capLookup 5376 cells21 = some 5632 := by
  apply reads_congr readCapPage21 capLookup
  · intro i lo hi
    have len : cells21.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=21 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage21 5376 (cells21.drop 0) = some 5632
    apply reads_split _ _ _ _ 0 16 _ subCap21_0
    apply reads_split _ _ _ _ 16 16 _ subCap21_16
    apply reads_split _ _ _ _ 32 16 _ subCap21_32
    apply reads_split _ _ _ _ 48 16 _ subCap21_48
    apply reads_split _ _ _ _ 64 16 _ subCap21_64
    apply reads_split _ _ _ _ 80 16 _ subCap21_80
    apply reads_split _ _ _ _ 96 16 _ subCap21_96
    apply reads_split _ _ _ _ 112 16 _ subCap21_112
    apply reads_split _ _ _ _ 128 16 _ subCap21_128
    apply reads_split _ _ _ _ 144 16 _ subCap21_144
    apply reads_split _ _ _ _ 160 16 _ subCap21_160
    apply reads_split _ _ _ _ 176 16 _ subCap21_176
    apply reads_split _ _ _ _ 192 16 _ subCap21_192
    apply reads_split _ _ _ _ 208 16 _ subCap21_208
    apply reads_split _ _ _ _ 224 16 _ subCap21_224
    apply reads_split _ _ _ _ 240 16 _ subCap21_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
