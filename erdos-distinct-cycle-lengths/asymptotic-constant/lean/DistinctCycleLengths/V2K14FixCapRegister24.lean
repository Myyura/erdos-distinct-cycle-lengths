module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells24

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage24 (i : Nat) : Nat := (capPage24[i%256]?).getD 0

private theorem subCap24_0 : readsCaps readCapPage24 6144 ((cells24.drop 0).take 16) = some 6160 :=
  by decide +kernel
private theorem subCap24_16 : readsCaps readCapPage24 6160 ((cells24.drop 16).take 16) = some 6176 :=
  by decide +kernel
private theorem subCap24_32 : readsCaps readCapPage24 6176 ((cells24.drop 32).take 16) = some 6192 :=
  by decide +kernel
private theorem subCap24_48 : readsCaps readCapPage24 6192 ((cells24.drop 48).take 16) = some 6208 :=
  by decide +kernel
private theorem subCap24_64 : readsCaps readCapPage24 6208 ((cells24.drop 64).take 16) = some 6224 :=
  by decide +kernel
private theorem subCap24_80 : readsCaps readCapPage24 6224 ((cells24.drop 80).take 16) = some 6240 :=
  by decide +kernel
private theorem subCap24_96 : readsCaps readCapPage24 6240 ((cells24.drop 96).take 16) = some 6256 :=
  by decide +kernel
private theorem subCap24_112 : readsCaps readCapPage24 6256 ((cells24.drop 112).take 16) = some 6272 :=
  by decide +kernel
private theorem subCap24_128 : readsCaps readCapPage24 6272 ((cells24.drop 128).take 16) = some 6288 :=
  by decide +kernel
private theorem subCap24_144 : readsCaps readCapPage24 6288 ((cells24.drop 144).take 16) = some 6304 :=
  by decide +kernel
private theorem subCap24_160 : readsCaps readCapPage24 6304 ((cells24.drop 160).take 16) = some 6320 :=
  by decide +kernel
private theorem subCap24_176 : readsCaps readCapPage24 6320 ((cells24.drop 176).take 16) = some 6336 :=
  by decide +kernel
private theorem subCap24_192 : readsCaps readCapPage24 6336 ((cells24.drop 192).take 16) = some 6352 :=
  by decide +kernel
private theorem subCap24_208 : readsCaps readCapPage24 6352 ((cells24.drop 208).take 16) = some 6368 :=
  by decide +kernel
private theorem subCap24_224 : readsCaps readCapPage24 6368 ((cells24.drop 224).take 16) = some 6384 :=
  by decide +kernel
private theorem subCap24_240 : readsCaps readCapPage24 6384 ((cells24.drop 240).take 16) = some 6400 :=
  by decide +kernel
theorem registeredCap24 : readsCaps capLookup 6144 cells24 = some 6400 := by
  apply reads_congr readCapPage24 capLookup
  · intro i lo hi
    have len : cells24.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=24 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage24 6144 (cells24.drop 0) = some 6400
    apply reads_split _ _ _ _ 0 16 _ subCap24_0
    apply reads_split _ _ _ _ 16 16 _ subCap24_16
    apply reads_split _ _ _ _ 32 16 _ subCap24_32
    apply reads_split _ _ _ _ 48 16 _ subCap24_48
    apply reads_split _ _ _ _ 64 16 _ subCap24_64
    apply reads_split _ _ _ _ 80 16 _ subCap24_80
    apply reads_split _ _ _ _ 96 16 _ subCap24_96
    apply reads_split _ _ _ _ 112 16 _ subCap24_112
    apply reads_split _ _ _ _ 128 16 _ subCap24_128
    apply reads_split _ _ _ _ 144 16 _ subCap24_144
    apply reads_split _ _ _ _ 160 16 _ subCap24_160
    apply reads_split _ _ _ _ 176 16 _ subCap24_176
    apply reads_split _ _ _ _ 192 16 _ subCap24_192
    apply reads_split _ _ _ _ 208 16 _ subCap24_208
    apply reads_split _ _ _ _ 224 16 _ subCap24_224
    apply reads_split _ _ _ _ 240 16 _ subCap24_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
