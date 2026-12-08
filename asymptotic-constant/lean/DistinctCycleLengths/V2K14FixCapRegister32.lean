module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells32

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage32 (i : Nat) : Nat := (capPage32[i%256]?).getD 0

private theorem subCap32_0 : readsCaps readCapPage32 8192 ((cells32.drop 0).take 16) = some 8208 :=
  by decide +kernel
private theorem subCap32_16 : readsCaps readCapPage32 8208 ((cells32.drop 16).take 16) = some 8224 :=
  by decide +kernel
private theorem subCap32_32 : readsCaps readCapPage32 8224 ((cells32.drop 32).take 16) = some 8240 :=
  by decide +kernel
private theorem subCap32_48 : readsCaps readCapPage32 8240 ((cells32.drop 48).take 16) = some 8256 :=
  by decide +kernel
private theorem subCap32_64 : readsCaps readCapPage32 8256 ((cells32.drop 64).take 16) = some 8272 :=
  by decide +kernel
private theorem subCap32_80 : readsCaps readCapPage32 8272 ((cells32.drop 80).take 16) = some 8288 :=
  by decide +kernel
private theorem subCap32_96 : readsCaps readCapPage32 8288 ((cells32.drop 96).take 16) = some 8304 :=
  by decide +kernel
private theorem subCap32_112 : readsCaps readCapPage32 8304 ((cells32.drop 112).take 16) = some 8320 :=
  by decide +kernel
private theorem subCap32_128 : readsCaps readCapPage32 8320 ((cells32.drop 128).take 16) = some 8336 :=
  by decide +kernel
private theorem subCap32_144 : readsCaps readCapPage32 8336 ((cells32.drop 144).take 16) = some 8352 :=
  by decide +kernel
private theorem subCap32_160 : readsCaps readCapPage32 8352 ((cells32.drop 160).take 16) = some 8368 :=
  by decide +kernel
private theorem subCap32_176 : readsCaps readCapPage32 8368 ((cells32.drop 176).take 16) = some 8384 :=
  by decide +kernel
private theorem subCap32_192 : readsCaps readCapPage32 8384 ((cells32.drop 192).take 16) = some 8400 :=
  by decide +kernel
private theorem subCap32_208 : readsCaps readCapPage32 8400 ((cells32.drop 208).take 16) = some 8416 :=
  by decide +kernel
private theorem subCap32_224 : readsCaps readCapPage32 8416 ((cells32.drop 224).take 16) = some 8432 :=
  by decide +kernel
private theorem subCap32_240 : readsCaps readCapPage32 8432 ((cells32.drop 240).take 16) = some 8448 :=
  by decide +kernel
theorem registeredCap32 : readsCaps capLookup 8192 cells32 = some 8448 := by
  apply reads_congr readCapPage32 capLookup
  · intro i lo hi
    have len : cells32.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=32 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage32 8192 (cells32.drop 0) = some 8448
    apply reads_split _ _ _ _ 0 16 _ subCap32_0
    apply reads_split _ _ _ _ 16 16 _ subCap32_16
    apply reads_split _ _ _ _ 32 16 _ subCap32_32
    apply reads_split _ _ _ _ 48 16 _ subCap32_48
    apply reads_split _ _ _ _ 64 16 _ subCap32_64
    apply reads_split _ _ _ _ 80 16 _ subCap32_80
    apply reads_split _ _ _ _ 96 16 _ subCap32_96
    apply reads_split _ _ _ _ 112 16 _ subCap32_112
    apply reads_split _ _ _ _ 128 16 _ subCap32_128
    apply reads_split _ _ _ _ 144 16 _ subCap32_144
    apply reads_split _ _ _ _ 160 16 _ subCap32_160
    apply reads_split _ _ _ _ 176 16 _ subCap32_176
    apply reads_split _ _ _ _ 192 16 _ subCap32_192
    apply reads_split _ _ _ _ 208 16 _ subCap32_208
    apply reads_split _ _ _ _ 224 16 _ subCap32_224
    apply reads_split _ _ _ _ 240 16 _ subCap32_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
