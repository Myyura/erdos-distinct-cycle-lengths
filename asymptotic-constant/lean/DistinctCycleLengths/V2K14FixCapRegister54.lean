module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells54

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage54 (i : Nat) : Nat := (capPage54[i%256]?).getD 0

private theorem subCap54_0 : readsCaps readCapPage54 13824 ((cells54.drop 0).take 16) = some 13840 :=
  by decide +kernel
private theorem subCap54_16 : readsCaps readCapPage54 13840 ((cells54.drop 16).take 16) = some 13856 :=
  by decide +kernel
private theorem subCap54_32 : readsCaps readCapPage54 13856 ((cells54.drop 32).take 16) = some 13872 :=
  by decide +kernel
private theorem subCap54_48 : readsCaps readCapPage54 13872 ((cells54.drop 48).take 16) = some 13888 :=
  by decide +kernel
private theorem subCap54_64 : readsCaps readCapPage54 13888 ((cells54.drop 64).take 16) = some 13904 :=
  by decide +kernel
private theorem subCap54_80 : readsCaps readCapPage54 13904 ((cells54.drop 80).take 16) = some 13920 :=
  by decide +kernel
private theorem subCap54_96 : readsCaps readCapPage54 13920 ((cells54.drop 96).take 16) = some 13936 :=
  by decide +kernel
private theorem subCap54_112 : readsCaps readCapPage54 13936 ((cells54.drop 112).take 16) = some 13952 :=
  by decide +kernel
private theorem subCap54_128 : readsCaps readCapPage54 13952 ((cells54.drop 128).take 16) = some 13968 :=
  by decide +kernel
private theorem subCap54_144 : readsCaps readCapPage54 13968 ((cells54.drop 144).take 16) = some 13984 :=
  by decide +kernel
private theorem subCap54_160 : readsCaps readCapPage54 13984 ((cells54.drop 160).take 16) = some 14000 :=
  by decide +kernel
private theorem subCap54_176 : readsCaps readCapPage54 14000 ((cells54.drop 176).take 16) = some 14016 :=
  by decide +kernel
private theorem subCap54_192 : readsCaps readCapPage54 14016 ((cells54.drop 192).take 16) = some 14032 :=
  by decide +kernel
private theorem subCap54_208 : readsCaps readCapPage54 14032 ((cells54.drop 208).take 16) = some 14048 :=
  by decide +kernel
private theorem subCap54_224 : readsCaps readCapPage54 14048 ((cells54.drop 224).take 16) = some 14064 :=
  by decide +kernel
private theorem subCap54_240 : readsCaps readCapPage54 14064 ((cells54.drop 240).take 16) = some 14080 :=
  by decide +kernel
theorem registeredCap54 : readsCaps capLookup 13824 cells54 = some 14080 := by
  apply reads_congr readCapPage54 capLookup
  · intro i lo hi
    have len : cells54.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=54 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage54 13824 (cells54.drop 0) = some 14080
    apply reads_split _ _ _ _ 0 16 _ subCap54_0
    apply reads_split _ _ _ _ 16 16 _ subCap54_16
    apply reads_split _ _ _ _ 32 16 _ subCap54_32
    apply reads_split _ _ _ _ 48 16 _ subCap54_48
    apply reads_split _ _ _ _ 64 16 _ subCap54_64
    apply reads_split _ _ _ _ 80 16 _ subCap54_80
    apply reads_split _ _ _ _ 96 16 _ subCap54_96
    apply reads_split _ _ _ _ 112 16 _ subCap54_112
    apply reads_split _ _ _ _ 128 16 _ subCap54_128
    apply reads_split _ _ _ _ 144 16 _ subCap54_144
    apply reads_split _ _ _ _ 160 16 _ subCap54_160
    apply reads_split _ _ _ _ 176 16 _ subCap54_176
    apply reads_split _ _ _ _ 192 16 _ subCap54_192
    apply reads_split _ _ _ _ 208 16 _ subCap54_208
    apply reads_split _ _ _ _ 224 16 _ subCap54_224
    apply reads_split _ _ _ _ 240 16 _ subCap54_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
