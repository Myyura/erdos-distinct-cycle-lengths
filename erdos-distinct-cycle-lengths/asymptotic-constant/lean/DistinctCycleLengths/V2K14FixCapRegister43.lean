module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells43

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage43 (i : Nat) : Nat := (capPage43[i%256]?).getD 0

private theorem subCap43_0 : readsCaps readCapPage43 11008 ((cells43.drop 0).take 16) = some 11024 :=
  by decide +kernel
private theorem subCap43_16 : readsCaps readCapPage43 11024 ((cells43.drop 16).take 16) = some 11040 :=
  by decide +kernel
private theorem subCap43_32 : readsCaps readCapPage43 11040 ((cells43.drop 32).take 16) = some 11056 :=
  by decide +kernel
private theorem subCap43_48 : readsCaps readCapPage43 11056 ((cells43.drop 48).take 16) = some 11072 :=
  by decide +kernel
private theorem subCap43_64 : readsCaps readCapPage43 11072 ((cells43.drop 64).take 16) = some 11088 :=
  by decide +kernel
private theorem subCap43_80 : readsCaps readCapPage43 11088 ((cells43.drop 80).take 16) = some 11104 :=
  by decide +kernel
private theorem subCap43_96 : readsCaps readCapPage43 11104 ((cells43.drop 96).take 16) = some 11120 :=
  by decide +kernel
private theorem subCap43_112 : readsCaps readCapPage43 11120 ((cells43.drop 112).take 16) = some 11136 :=
  by decide +kernel
private theorem subCap43_128 : readsCaps readCapPage43 11136 ((cells43.drop 128).take 16) = some 11152 :=
  by decide +kernel
private theorem subCap43_144 : readsCaps readCapPage43 11152 ((cells43.drop 144).take 16) = some 11168 :=
  by decide +kernel
private theorem subCap43_160 : readsCaps readCapPage43 11168 ((cells43.drop 160).take 16) = some 11184 :=
  by decide +kernel
private theorem subCap43_176 : readsCaps readCapPage43 11184 ((cells43.drop 176).take 16) = some 11200 :=
  by decide +kernel
private theorem subCap43_192 : readsCaps readCapPage43 11200 ((cells43.drop 192).take 16) = some 11216 :=
  by decide +kernel
private theorem subCap43_208 : readsCaps readCapPage43 11216 ((cells43.drop 208).take 16) = some 11232 :=
  by decide +kernel
private theorem subCap43_224 : readsCaps readCapPage43 11232 ((cells43.drop 224).take 16) = some 11248 :=
  by decide +kernel
private theorem subCap43_240 : readsCaps readCapPage43 11248 ((cells43.drop 240).take 16) = some 11264 :=
  by decide +kernel
theorem registeredCap43 : readsCaps capLookup 11008 cells43 = some 11264 := by
  apply reads_congr readCapPage43 capLookup
  · intro i lo hi
    have len : cells43.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=43 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage43 11008 (cells43.drop 0) = some 11264
    apply reads_split _ _ _ _ 0 16 _ subCap43_0
    apply reads_split _ _ _ _ 16 16 _ subCap43_16
    apply reads_split _ _ _ _ 32 16 _ subCap43_32
    apply reads_split _ _ _ _ 48 16 _ subCap43_48
    apply reads_split _ _ _ _ 64 16 _ subCap43_64
    apply reads_split _ _ _ _ 80 16 _ subCap43_80
    apply reads_split _ _ _ _ 96 16 _ subCap43_96
    apply reads_split _ _ _ _ 112 16 _ subCap43_112
    apply reads_split _ _ _ _ 128 16 _ subCap43_128
    apply reads_split _ _ _ _ 144 16 _ subCap43_144
    apply reads_split _ _ _ _ 160 16 _ subCap43_160
    apply reads_split _ _ _ _ 176 16 _ subCap43_176
    apply reads_split _ _ _ _ 192 16 _ subCap43_192
    apply reads_split _ _ _ _ 208 16 _ subCap43_208
    apply reads_split _ _ _ _ 224 16 _ subCap43_224
    apply reads_split _ _ _ _ 240 16 _ subCap43_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
