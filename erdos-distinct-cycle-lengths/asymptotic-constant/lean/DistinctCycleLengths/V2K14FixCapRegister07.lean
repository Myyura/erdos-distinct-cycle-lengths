module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells07

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage7 (i : Nat) : Nat := (capPage7[i%256]?).getD 0

private theorem subCap7_0 : readsCaps readCapPage7 1792 ((cells7.drop 0).take 16) = some 1808 :=
  by decide +kernel
private theorem subCap7_16 : readsCaps readCapPage7 1808 ((cells7.drop 16).take 16) = some 1824 :=
  by decide +kernel
private theorem subCap7_32 : readsCaps readCapPage7 1824 ((cells7.drop 32).take 16) = some 1840 :=
  by decide +kernel
private theorem subCap7_48 : readsCaps readCapPage7 1840 ((cells7.drop 48).take 16) = some 1856 :=
  by decide +kernel
private theorem subCap7_64 : readsCaps readCapPage7 1856 ((cells7.drop 64).take 16) = some 1872 :=
  by decide +kernel
private theorem subCap7_80 : readsCaps readCapPage7 1872 ((cells7.drop 80).take 16) = some 1888 :=
  by decide +kernel
private theorem subCap7_96 : readsCaps readCapPage7 1888 ((cells7.drop 96).take 16) = some 1904 :=
  by decide +kernel
private theorem subCap7_112 : readsCaps readCapPage7 1904 ((cells7.drop 112).take 16) = some 1920 :=
  by decide +kernel
private theorem subCap7_128 : readsCaps readCapPage7 1920 ((cells7.drop 128).take 16) = some 1936 :=
  by decide +kernel
private theorem subCap7_144 : readsCaps readCapPage7 1936 ((cells7.drop 144).take 16) = some 1952 :=
  by decide +kernel
private theorem subCap7_160 : readsCaps readCapPage7 1952 ((cells7.drop 160).take 16) = some 1968 :=
  by decide +kernel
private theorem subCap7_176 : readsCaps readCapPage7 1968 ((cells7.drop 176).take 16) = some 1984 :=
  by decide +kernel
private theorem subCap7_192 : readsCaps readCapPage7 1984 ((cells7.drop 192).take 16) = some 2000 :=
  by decide +kernel
private theorem subCap7_208 : readsCaps readCapPage7 2000 ((cells7.drop 208).take 16) = some 2016 :=
  by decide +kernel
private theorem subCap7_224 : readsCaps readCapPage7 2016 ((cells7.drop 224).take 16) = some 2032 :=
  by decide +kernel
private theorem subCap7_240 : readsCaps readCapPage7 2032 ((cells7.drop 240).take 16) = some 2048 :=
  by decide +kernel
theorem registeredCap7 : readsCaps capLookup 1792 cells7 = some 2048 := by
  apply reads_congr readCapPage7 capLookup
  · intro i lo hi
    have len : cells7.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=7 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage7 1792 (cells7.drop 0) = some 2048
    apply reads_split _ _ _ _ 0 16 _ subCap7_0
    apply reads_split _ _ _ _ 16 16 _ subCap7_16
    apply reads_split _ _ _ _ 32 16 _ subCap7_32
    apply reads_split _ _ _ _ 48 16 _ subCap7_48
    apply reads_split _ _ _ _ 64 16 _ subCap7_64
    apply reads_split _ _ _ _ 80 16 _ subCap7_80
    apply reads_split _ _ _ _ 96 16 _ subCap7_96
    apply reads_split _ _ _ _ 112 16 _ subCap7_112
    apply reads_split _ _ _ _ 128 16 _ subCap7_128
    apply reads_split _ _ _ _ 144 16 _ subCap7_144
    apply reads_split _ _ _ _ 160 16 _ subCap7_160
    apply reads_split _ _ _ _ 176 16 _ subCap7_176
    apply reads_split _ _ _ _ 192 16 _ subCap7_192
    apply reads_split _ _ _ _ 208 16 _ subCap7_208
    apply reads_split _ _ _ _ 224 16 _ subCap7_224
    apply reads_split _ _ _ _ 240 16 _ subCap7_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
