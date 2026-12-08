module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells00

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage0 (i : Nat) : Nat := (capPage0[i%256]?).getD 0

private theorem subCap0_0 : readsCaps readCapPage0 0 ((cells0.drop 0).take 16) = some 16 :=
  by decide +kernel
private theorem subCap0_16 : readsCaps readCapPage0 16 ((cells0.drop 16).take 16) = some 32 :=
  by decide +kernel
private theorem subCap0_32 : readsCaps readCapPage0 32 ((cells0.drop 32).take 16) = some 48 :=
  by decide +kernel
private theorem subCap0_48 : readsCaps readCapPage0 48 ((cells0.drop 48).take 16) = some 64 :=
  by decide +kernel
private theorem subCap0_64 : readsCaps readCapPage0 64 ((cells0.drop 64).take 16) = some 80 :=
  by decide +kernel
private theorem subCap0_80 : readsCaps readCapPage0 80 ((cells0.drop 80).take 16) = some 96 :=
  by decide +kernel
private theorem subCap0_96 : readsCaps readCapPage0 96 ((cells0.drop 96).take 16) = some 112 :=
  by decide +kernel
private theorem subCap0_112 : readsCaps readCapPage0 112 ((cells0.drop 112).take 16) = some 128 :=
  by decide +kernel
private theorem subCap0_128 : readsCaps readCapPage0 128 ((cells0.drop 128).take 16) = some 144 :=
  by decide +kernel
private theorem subCap0_144 : readsCaps readCapPage0 144 ((cells0.drop 144).take 16) = some 160 :=
  by decide +kernel
private theorem subCap0_160 : readsCaps readCapPage0 160 ((cells0.drop 160).take 16) = some 176 :=
  by decide +kernel
private theorem subCap0_176 : readsCaps readCapPage0 176 ((cells0.drop 176).take 16) = some 192 :=
  by decide +kernel
private theorem subCap0_192 : readsCaps readCapPage0 192 ((cells0.drop 192).take 16) = some 208 :=
  by decide +kernel
private theorem subCap0_208 : readsCaps readCapPage0 208 ((cells0.drop 208).take 16) = some 224 :=
  by decide +kernel
private theorem subCap0_224 : readsCaps readCapPage0 224 ((cells0.drop 224).take 16) = some 240 :=
  by decide +kernel
private theorem subCap0_240 : readsCaps readCapPage0 240 ((cells0.drop 240).take 16) = some 256 :=
  by decide +kernel
theorem registeredCap0 : readsCaps capLookup 0 cells0 = some 256 := by
  apply reads_congr readCapPage0 capLookup
  · intro i lo hi
    have len : cells0.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=0 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage0 0 (cells0.drop 0) = some 256
    apply reads_split _ _ _ _ 0 16 _ subCap0_0
    apply reads_split _ _ _ _ 16 16 _ subCap0_16
    apply reads_split _ _ _ _ 32 16 _ subCap0_32
    apply reads_split _ _ _ _ 48 16 _ subCap0_48
    apply reads_split _ _ _ _ 64 16 _ subCap0_64
    apply reads_split _ _ _ _ 80 16 _ subCap0_80
    apply reads_split _ _ _ _ 96 16 _ subCap0_96
    apply reads_split _ _ _ _ 112 16 _ subCap0_112
    apply reads_split _ _ _ _ 128 16 _ subCap0_128
    apply reads_split _ _ _ _ 144 16 _ subCap0_144
    apply reads_split _ _ _ _ 160 16 _ subCap0_160
    apply reads_split _ _ _ _ 176 16 _ subCap0_176
    apply reads_split _ _ _ _ 192 16 _ subCap0_192
    apply reads_split _ _ _ _ 208 16 _ subCap0_208
    apply reads_split _ _ _ _ 224 16 _ subCap0_224
    apply reads_split _ _ _ _ 240 16 _ subCap0_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
