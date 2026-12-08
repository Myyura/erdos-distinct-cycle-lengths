module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells47

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage47 (i : Nat) : Nat := (capPage47[i%256]?).getD 0

private theorem subCap47_0 : readsCaps readCapPage47 12032 ((cells47.drop 0).take 16) = some 12048 :=
  by decide +kernel
private theorem subCap47_16 : readsCaps readCapPage47 12048 ((cells47.drop 16).take 16) = some 12064 :=
  by decide +kernel
private theorem subCap47_32 : readsCaps readCapPage47 12064 ((cells47.drop 32).take 16) = some 12080 :=
  by decide +kernel
private theorem subCap47_48 : readsCaps readCapPage47 12080 ((cells47.drop 48).take 16) = some 12096 :=
  by decide +kernel
private theorem subCap47_64 : readsCaps readCapPage47 12096 ((cells47.drop 64).take 16) = some 12112 :=
  by decide +kernel
private theorem subCap47_80 : readsCaps readCapPage47 12112 ((cells47.drop 80).take 16) = some 12128 :=
  by decide +kernel
private theorem subCap47_96 : readsCaps readCapPage47 12128 ((cells47.drop 96).take 16) = some 12144 :=
  by decide +kernel
private theorem subCap47_112 : readsCaps readCapPage47 12144 ((cells47.drop 112).take 16) = some 12160 :=
  by decide +kernel
private theorem subCap47_128 : readsCaps readCapPage47 12160 ((cells47.drop 128).take 16) = some 12176 :=
  by decide +kernel
private theorem subCap47_144 : readsCaps readCapPage47 12176 ((cells47.drop 144).take 16) = some 12192 :=
  by decide +kernel
private theorem subCap47_160 : readsCaps readCapPage47 12192 ((cells47.drop 160).take 16) = some 12208 :=
  by decide +kernel
private theorem subCap47_176 : readsCaps readCapPage47 12208 ((cells47.drop 176).take 16) = some 12224 :=
  by decide +kernel
private theorem subCap47_192 : readsCaps readCapPage47 12224 ((cells47.drop 192).take 16) = some 12240 :=
  by decide +kernel
private theorem subCap47_208 : readsCaps readCapPage47 12240 ((cells47.drop 208).take 16) = some 12256 :=
  by decide +kernel
private theorem subCap47_224 : readsCaps readCapPage47 12256 ((cells47.drop 224).take 16) = some 12272 :=
  by decide +kernel
private theorem subCap47_240 : readsCaps readCapPage47 12272 ((cells47.drop 240).take 16) = some 12288 :=
  by decide +kernel
theorem registeredCap47 : readsCaps capLookup 12032 cells47 = some 12288 := by
  apply reads_congr readCapPage47 capLookup
  · intro i lo hi
    have len : cells47.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=47 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage47 12032 (cells47.drop 0) = some 12288
    apply reads_split _ _ _ _ 0 16 _ subCap47_0
    apply reads_split _ _ _ _ 16 16 _ subCap47_16
    apply reads_split _ _ _ _ 32 16 _ subCap47_32
    apply reads_split _ _ _ _ 48 16 _ subCap47_48
    apply reads_split _ _ _ _ 64 16 _ subCap47_64
    apply reads_split _ _ _ _ 80 16 _ subCap47_80
    apply reads_split _ _ _ _ 96 16 _ subCap47_96
    apply reads_split _ _ _ _ 112 16 _ subCap47_112
    apply reads_split _ _ _ _ 128 16 _ subCap47_128
    apply reads_split _ _ _ _ 144 16 _ subCap47_144
    apply reads_split _ _ _ _ 160 16 _ subCap47_160
    apply reads_split _ _ _ _ 176 16 _ subCap47_176
    apply reads_split _ _ _ _ 192 16 _ subCap47_192
    apply reads_split _ _ _ _ 208 16 _ subCap47_208
    apply reads_split _ _ _ _ 224 16 _ subCap47_224
    apply reads_split _ _ _ _ 240 16 _ subCap47_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
