module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells01

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage1 (i : Nat) : Nat := (capPage1[i%256]?).getD 0

private theorem subCap1_0 : readsCaps readCapPage1 256 ((cells1.drop 0).take 16) = some 272 :=
  by decide +kernel
private theorem subCap1_16 : readsCaps readCapPage1 272 ((cells1.drop 16).take 16) = some 288 :=
  by decide +kernel
private theorem subCap1_32 : readsCaps readCapPage1 288 ((cells1.drop 32).take 16) = some 304 :=
  by decide +kernel
private theorem subCap1_48 : readsCaps readCapPage1 304 ((cells1.drop 48).take 16) = some 320 :=
  by decide +kernel
private theorem subCap1_64 : readsCaps readCapPage1 320 ((cells1.drop 64).take 16) = some 336 :=
  by decide +kernel
private theorem subCap1_80 : readsCaps readCapPage1 336 ((cells1.drop 80).take 16) = some 352 :=
  by decide +kernel
private theorem subCap1_96 : readsCaps readCapPage1 352 ((cells1.drop 96).take 16) = some 368 :=
  by decide +kernel
private theorem subCap1_112 : readsCaps readCapPage1 368 ((cells1.drop 112).take 16) = some 384 :=
  by decide +kernel
private theorem subCap1_128 : readsCaps readCapPage1 384 ((cells1.drop 128).take 16) = some 400 :=
  by decide +kernel
private theorem subCap1_144 : readsCaps readCapPage1 400 ((cells1.drop 144).take 16) = some 416 :=
  by decide +kernel
private theorem subCap1_160 : readsCaps readCapPage1 416 ((cells1.drop 160).take 16) = some 432 :=
  by decide +kernel
private theorem subCap1_176 : readsCaps readCapPage1 432 ((cells1.drop 176).take 16) = some 448 :=
  by decide +kernel
private theorem subCap1_192 : readsCaps readCapPage1 448 ((cells1.drop 192).take 16) = some 464 :=
  by decide +kernel
private theorem subCap1_208 : readsCaps readCapPage1 464 ((cells1.drop 208).take 16) = some 480 :=
  by decide +kernel
private theorem subCap1_224 : readsCaps readCapPage1 480 ((cells1.drop 224).take 16) = some 496 :=
  by decide +kernel
private theorem subCap1_240 : readsCaps readCapPage1 496 ((cells1.drop 240).take 16) = some 512 :=
  by decide +kernel
theorem registeredCap1 : readsCaps capLookup 256 cells1 = some 512 := by
  apply reads_congr readCapPage1 capLookup
  · intro i lo hi
    have len : cells1.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=1 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage1 256 (cells1.drop 0) = some 512
    apply reads_split _ _ _ _ 0 16 _ subCap1_0
    apply reads_split _ _ _ _ 16 16 _ subCap1_16
    apply reads_split _ _ _ _ 32 16 _ subCap1_32
    apply reads_split _ _ _ _ 48 16 _ subCap1_48
    apply reads_split _ _ _ _ 64 16 _ subCap1_64
    apply reads_split _ _ _ _ 80 16 _ subCap1_80
    apply reads_split _ _ _ _ 96 16 _ subCap1_96
    apply reads_split _ _ _ _ 112 16 _ subCap1_112
    apply reads_split _ _ _ _ 128 16 _ subCap1_128
    apply reads_split _ _ _ _ 144 16 _ subCap1_144
    apply reads_split _ _ _ _ 160 16 _ subCap1_160
    apply reads_split _ _ _ _ 176 16 _ subCap1_176
    apply reads_split _ _ _ _ 192 16 _ subCap1_192
    apply reads_split _ _ _ _ 208 16 _ subCap1_208
    apply reads_split _ _ _ _ 224 16 _ subCap1_224
    apply reads_split _ _ _ _ 240 16 _ subCap1_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
