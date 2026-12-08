module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells29

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage29 (i : Nat) : Nat := (capPage29[i%256]?).getD 0

private theorem subCap29_0 : readsCaps readCapPage29 7424 ((cells29.drop 0).take 16) = some 7440 :=
  by decide +kernel
private theorem subCap29_16 : readsCaps readCapPage29 7440 ((cells29.drop 16).take 16) = some 7456 :=
  by decide +kernel
private theorem subCap29_32 : readsCaps readCapPage29 7456 ((cells29.drop 32).take 16) = some 7472 :=
  by decide +kernel
private theorem subCap29_48 : readsCaps readCapPage29 7472 ((cells29.drop 48).take 16) = some 7488 :=
  by decide +kernel
private theorem subCap29_64 : readsCaps readCapPage29 7488 ((cells29.drop 64).take 16) = some 7504 :=
  by decide +kernel
private theorem subCap29_80 : readsCaps readCapPage29 7504 ((cells29.drop 80).take 16) = some 7520 :=
  by decide +kernel
private theorem subCap29_96 : readsCaps readCapPage29 7520 ((cells29.drop 96).take 16) = some 7536 :=
  by decide +kernel
private theorem subCap29_112 : readsCaps readCapPage29 7536 ((cells29.drop 112).take 16) = some 7552 :=
  by decide +kernel
private theorem subCap29_128 : readsCaps readCapPage29 7552 ((cells29.drop 128).take 16) = some 7568 :=
  by decide +kernel
private theorem subCap29_144 : readsCaps readCapPage29 7568 ((cells29.drop 144).take 16) = some 7584 :=
  by decide +kernel
private theorem subCap29_160 : readsCaps readCapPage29 7584 ((cells29.drop 160).take 16) = some 7600 :=
  by decide +kernel
private theorem subCap29_176 : readsCaps readCapPage29 7600 ((cells29.drop 176).take 16) = some 7616 :=
  by decide +kernel
private theorem subCap29_192 : readsCaps readCapPage29 7616 ((cells29.drop 192).take 16) = some 7632 :=
  by decide +kernel
private theorem subCap29_208 : readsCaps readCapPage29 7632 ((cells29.drop 208).take 16) = some 7648 :=
  by decide +kernel
private theorem subCap29_224 : readsCaps readCapPage29 7648 ((cells29.drop 224).take 16) = some 7664 :=
  by decide +kernel
private theorem subCap29_240 : readsCaps readCapPage29 7664 ((cells29.drop 240).take 16) = some 7680 :=
  by decide +kernel
theorem registeredCap29 : readsCaps capLookup 7424 cells29 = some 7680 := by
  apply reads_congr readCapPage29 capLookup
  · intro i lo hi
    have len : cells29.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=29 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage29 7424 (cells29.drop 0) = some 7680
    apply reads_split _ _ _ _ 0 16 _ subCap29_0
    apply reads_split _ _ _ _ 16 16 _ subCap29_16
    apply reads_split _ _ _ _ 32 16 _ subCap29_32
    apply reads_split _ _ _ _ 48 16 _ subCap29_48
    apply reads_split _ _ _ _ 64 16 _ subCap29_64
    apply reads_split _ _ _ _ 80 16 _ subCap29_80
    apply reads_split _ _ _ _ 96 16 _ subCap29_96
    apply reads_split _ _ _ _ 112 16 _ subCap29_112
    apply reads_split _ _ _ _ 128 16 _ subCap29_128
    apply reads_split _ _ _ _ 144 16 _ subCap29_144
    apply reads_split _ _ _ _ 160 16 _ subCap29_160
    apply reads_split _ _ _ _ 176 16 _ subCap29_176
    apply reads_split _ _ _ _ 192 16 _ subCap29_192
    apply reads_split _ _ _ _ 208 16 _ subCap29_208
    apply reads_split _ _ _ _ 224 16 _ subCap29_224
    apply reads_split _ _ _ _ 240 16 _ subCap29_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
