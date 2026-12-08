module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells48

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage48 (i : Nat) : Nat := (capPage48[i%256]?).getD 0

private theorem subCap48_0 : readsCaps readCapPage48 12288 ((cells48.drop 0).take 16) = some 12304 :=
  by decide +kernel
private theorem subCap48_16 : readsCaps readCapPage48 12304 ((cells48.drop 16).take 16) = some 12320 :=
  by decide +kernel
private theorem subCap48_32 : readsCaps readCapPage48 12320 ((cells48.drop 32).take 16) = some 12336 :=
  by decide +kernel
private theorem subCap48_48 : readsCaps readCapPage48 12336 ((cells48.drop 48).take 16) = some 12352 :=
  by decide +kernel
private theorem subCap48_64 : readsCaps readCapPage48 12352 ((cells48.drop 64).take 16) = some 12368 :=
  by decide +kernel
private theorem subCap48_80 : readsCaps readCapPage48 12368 ((cells48.drop 80).take 16) = some 12384 :=
  by decide +kernel
private theorem subCap48_96 : readsCaps readCapPage48 12384 ((cells48.drop 96).take 16) = some 12400 :=
  by decide +kernel
private theorem subCap48_112 : readsCaps readCapPage48 12400 ((cells48.drop 112).take 16) = some 12416 :=
  by decide +kernel
private theorem subCap48_128 : readsCaps readCapPage48 12416 ((cells48.drop 128).take 16) = some 12432 :=
  by decide +kernel
private theorem subCap48_144 : readsCaps readCapPage48 12432 ((cells48.drop 144).take 16) = some 12448 :=
  by decide +kernel
private theorem subCap48_160 : readsCaps readCapPage48 12448 ((cells48.drop 160).take 16) = some 12464 :=
  by decide +kernel
private theorem subCap48_176 : readsCaps readCapPage48 12464 ((cells48.drop 176).take 16) = some 12480 :=
  by decide +kernel
private theorem subCap48_192 : readsCaps readCapPage48 12480 ((cells48.drop 192).take 16) = some 12496 :=
  by decide +kernel
private theorem subCap48_208 : readsCaps readCapPage48 12496 ((cells48.drop 208).take 16) = some 12512 :=
  by decide +kernel
private theorem subCap48_224 : readsCaps readCapPage48 12512 ((cells48.drop 224).take 16) = some 12528 :=
  by decide +kernel
private theorem subCap48_240 : readsCaps readCapPage48 12528 ((cells48.drop 240).take 16) = some 12544 :=
  by decide +kernel
theorem registeredCap48 : readsCaps capLookup 12288 cells48 = some 12544 := by
  apply reads_congr readCapPage48 capLookup
  · intro i lo hi
    have len : cells48.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=48 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage48 12288 (cells48.drop 0) = some 12544
    apply reads_split _ _ _ _ 0 16 _ subCap48_0
    apply reads_split _ _ _ _ 16 16 _ subCap48_16
    apply reads_split _ _ _ _ 32 16 _ subCap48_32
    apply reads_split _ _ _ _ 48 16 _ subCap48_48
    apply reads_split _ _ _ _ 64 16 _ subCap48_64
    apply reads_split _ _ _ _ 80 16 _ subCap48_80
    apply reads_split _ _ _ _ 96 16 _ subCap48_96
    apply reads_split _ _ _ _ 112 16 _ subCap48_112
    apply reads_split _ _ _ _ 128 16 _ subCap48_128
    apply reads_split _ _ _ _ 144 16 _ subCap48_144
    apply reads_split _ _ _ _ 160 16 _ subCap48_160
    apply reads_split _ _ _ _ 176 16 _ subCap48_176
    apply reads_split _ _ _ _ 192 16 _ subCap48_192
    apply reads_split _ _ _ _ 208 16 _ subCap48_208
    apply reads_split _ _ _ _ 224 16 _ subCap48_224
    apply reads_split _ _ _ _ 240 16 _ subCap48_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
