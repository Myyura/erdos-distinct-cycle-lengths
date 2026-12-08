module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells25

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage25 (i : Nat) : Nat := (capPage25[i%256]?).getD 0

private theorem subCap25_0 : readsCaps readCapPage25 6400 ((cells25.drop 0).take 16) = some 6416 :=
  by decide +kernel
private theorem subCap25_16 : readsCaps readCapPage25 6416 ((cells25.drop 16).take 16) = some 6432 :=
  by decide +kernel
private theorem subCap25_32 : readsCaps readCapPage25 6432 ((cells25.drop 32).take 16) = some 6448 :=
  by decide +kernel
private theorem subCap25_48 : readsCaps readCapPage25 6448 ((cells25.drop 48).take 16) = some 6464 :=
  by decide +kernel
private theorem subCap25_64 : readsCaps readCapPage25 6464 ((cells25.drop 64).take 16) = some 6480 :=
  by decide +kernel
private theorem subCap25_80 : readsCaps readCapPage25 6480 ((cells25.drop 80).take 16) = some 6496 :=
  by decide +kernel
private theorem subCap25_96 : readsCaps readCapPage25 6496 ((cells25.drop 96).take 16) = some 6512 :=
  by decide +kernel
private theorem subCap25_112 : readsCaps readCapPage25 6512 ((cells25.drop 112).take 16) = some 6528 :=
  by decide +kernel
private theorem subCap25_128 : readsCaps readCapPage25 6528 ((cells25.drop 128).take 16) = some 6544 :=
  by decide +kernel
private theorem subCap25_144 : readsCaps readCapPage25 6544 ((cells25.drop 144).take 16) = some 6560 :=
  by decide +kernel
private theorem subCap25_160 : readsCaps readCapPage25 6560 ((cells25.drop 160).take 16) = some 6576 :=
  by decide +kernel
private theorem subCap25_176 : readsCaps readCapPage25 6576 ((cells25.drop 176).take 16) = some 6592 :=
  by decide +kernel
private theorem subCap25_192 : readsCaps readCapPage25 6592 ((cells25.drop 192).take 16) = some 6608 :=
  by decide +kernel
private theorem subCap25_208 : readsCaps readCapPage25 6608 ((cells25.drop 208).take 16) = some 6624 :=
  by decide +kernel
private theorem subCap25_224 : readsCaps readCapPage25 6624 ((cells25.drop 224).take 16) = some 6640 :=
  by decide +kernel
private theorem subCap25_240 : readsCaps readCapPage25 6640 ((cells25.drop 240).take 16) = some 6656 :=
  by decide +kernel
theorem registeredCap25 : readsCaps capLookup 6400 cells25 = some 6656 := by
  apply reads_congr readCapPage25 capLookup
  · intro i lo hi
    have len : cells25.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=25 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage25 6400 (cells25.drop 0) = some 6656
    apply reads_split _ _ _ _ 0 16 _ subCap25_0
    apply reads_split _ _ _ _ 16 16 _ subCap25_16
    apply reads_split _ _ _ _ 32 16 _ subCap25_32
    apply reads_split _ _ _ _ 48 16 _ subCap25_48
    apply reads_split _ _ _ _ 64 16 _ subCap25_64
    apply reads_split _ _ _ _ 80 16 _ subCap25_80
    apply reads_split _ _ _ _ 96 16 _ subCap25_96
    apply reads_split _ _ _ _ 112 16 _ subCap25_112
    apply reads_split _ _ _ _ 128 16 _ subCap25_128
    apply reads_split _ _ _ _ 144 16 _ subCap25_144
    apply reads_split _ _ _ _ 160 16 _ subCap25_160
    apply reads_split _ _ _ _ 176 16 _ subCap25_176
    apply reads_split _ _ _ _ 192 16 _ subCap25_192
    apply reads_split _ _ _ _ 208 16 _ subCap25_208
    apply reads_split _ _ _ _ 224 16 _ subCap25_224
    apply reads_split _ _ _ _ 240 16 _ subCap25_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
