module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells45

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage45 (i : Nat) : Nat := (capPage45[i%256]?).getD 0

private theorem subCap45_0 : readsCaps readCapPage45 11520 ((cells45.drop 0).take 16) = some 11536 :=
  by decide +kernel
private theorem subCap45_16 : readsCaps readCapPage45 11536 ((cells45.drop 16).take 16) = some 11552 :=
  by decide +kernel
private theorem subCap45_32 : readsCaps readCapPage45 11552 ((cells45.drop 32).take 16) = some 11568 :=
  by decide +kernel
private theorem subCap45_48 : readsCaps readCapPage45 11568 ((cells45.drop 48).take 16) = some 11584 :=
  by decide +kernel
private theorem subCap45_64 : readsCaps readCapPage45 11584 ((cells45.drop 64).take 16) = some 11600 :=
  by decide +kernel
private theorem subCap45_80 : readsCaps readCapPage45 11600 ((cells45.drop 80).take 16) = some 11616 :=
  by decide +kernel
private theorem subCap45_96 : readsCaps readCapPage45 11616 ((cells45.drop 96).take 16) = some 11632 :=
  by decide +kernel
private theorem subCap45_112 : readsCaps readCapPage45 11632 ((cells45.drop 112).take 16) = some 11648 :=
  by decide +kernel
private theorem subCap45_128 : readsCaps readCapPage45 11648 ((cells45.drop 128).take 16) = some 11664 :=
  by decide +kernel
private theorem subCap45_144 : readsCaps readCapPage45 11664 ((cells45.drop 144).take 16) = some 11680 :=
  by decide +kernel
private theorem subCap45_160 : readsCaps readCapPage45 11680 ((cells45.drop 160).take 16) = some 11696 :=
  by decide +kernel
private theorem subCap45_176 : readsCaps readCapPage45 11696 ((cells45.drop 176).take 16) = some 11712 :=
  by decide +kernel
private theorem subCap45_192 : readsCaps readCapPage45 11712 ((cells45.drop 192).take 16) = some 11728 :=
  by decide +kernel
private theorem subCap45_208 : readsCaps readCapPage45 11728 ((cells45.drop 208).take 16) = some 11744 :=
  by decide +kernel
private theorem subCap45_224 : readsCaps readCapPage45 11744 ((cells45.drop 224).take 16) = some 11760 :=
  by decide +kernel
private theorem subCap45_240 : readsCaps readCapPage45 11760 ((cells45.drop 240).take 16) = some 11776 :=
  by decide +kernel
theorem registeredCap45 : readsCaps capLookup 11520 cells45 = some 11776 := by
  apply reads_congr readCapPage45 capLookup
  · intro i lo hi
    have len : cells45.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=45 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage45 11520 (cells45.drop 0) = some 11776
    apply reads_split _ _ _ _ 0 16 _ subCap45_0
    apply reads_split _ _ _ _ 16 16 _ subCap45_16
    apply reads_split _ _ _ _ 32 16 _ subCap45_32
    apply reads_split _ _ _ _ 48 16 _ subCap45_48
    apply reads_split _ _ _ _ 64 16 _ subCap45_64
    apply reads_split _ _ _ _ 80 16 _ subCap45_80
    apply reads_split _ _ _ _ 96 16 _ subCap45_96
    apply reads_split _ _ _ _ 112 16 _ subCap45_112
    apply reads_split _ _ _ _ 128 16 _ subCap45_128
    apply reads_split _ _ _ _ 144 16 _ subCap45_144
    apply reads_split _ _ _ _ 160 16 _ subCap45_160
    apply reads_split _ _ _ _ 176 16 _ subCap45_176
    apply reads_split _ _ _ _ 192 16 _ subCap45_192
    apply reads_split _ _ _ _ 208 16 _ subCap45_208
    apply reads_split _ _ _ _ 224 16 _ subCap45_224
    apply reads_split _ _ _ _ 240 16 _ subCap45_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
