module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells33

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage33 (i : Nat) : Nat := (capPage33[i%256]?).getD 0

private theorem subCap33_0 : readsCaps readCapPage33 8448 ((cells33.drop 0).take 16) = some 8464 :=
  by decide +kernel
private theorem subCap33_16 : readsCaps readCapPage33 8464 ((cells33.drop 16).take 16) = some 8480 :=
  by decide +kernel
private theorem subCap33_32 : readsCaps readCapPage33 8480 ((cells33.drop 32).take 16) = some 8496 :=
  by decide +kernel
private theorem subCap33_48 : readsCaps readCapPage33 8496 ((cells33.drop 48).take 16) = some 8512 :=
  by decide +kernel
private theorem subCap33_64 : readsCaps readCapPage33 8512 ((cells33.drop 64).take 16) = some 8528 :=
  by decide +kernel
private theorem subCap33_80 : readsCaps readCapPage33 8528 ((cells33.drop 80).take 16) = some 8544 :=
  by decide +kernel
private theorem subCap33_96 : readsCaps readCapPage33 8544 ((cells33.drop 96).take 16) = some 8560 :=
  by decide +kernel
private theorem subCap33_112 : readsCaps readCapPage33 8560 ((cells33.drop 112).take 16) = some 8576 :=
  by decide +kernel
private theorem subCap33_128 : readsCaps readCapPage33 8576 ((cells33.drop 128).take 16) = some 8592 :=
  by decide +kernel
private theorem subCap33_144 : readsCaps readCapPage33 8592 ((cells33.drop 144).take 16) = some 8608 :=
  by decide +kernel
private theorem subCap33_160 : readsCaps readCapPage33 8608 ((cells33.drop 160).take 16) = some 8624 :=
  by decide +kernel
private theorem subCap33_176 : readsCaps readCapPage33 8624 ((cells33.drop 176).take 16) = some 8640 :=
  by decide +kernel
private theorem subCap33_192 : readsCaps readCapPage33 8640 ((cells33.drop 192).take 16) = some 8656 :=
  by decide +kernel
private theorem subCap33_208 : readsCaps readCapPage33 8656 ((cells33.drop 208).take 16) = some 8672 :=
  by decide +kernel
private theorem subCap33_224 : readsCaps readCapPage33 8672 ((cells33.drop 224).take 16) = some 8688 :=
  by decide +kernel
private theorem subCap33_240 : readsCaps readCapPage33 8688 ((cells33.drop 240).take 16) = some 8704 :=
  by decide +kernel
theorem registeredCap33 : readsCaps capLookup 8448 cells33 = some 8704 := by
  apply reads_congr readCapPage33 capLookup
  · intro i lo hi
    have len : cells33.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=33 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage33 8448 (cells33.drop 0) = some 8704
    apply reads_split _ _ _ _ 0 16 _ subCap33_0
    apply reads_split _ _ _ _ 16 16 _ subCap33_16
    apply reads_split _ _ _ _ 32 16 _ subCap33_32
    apply reads_split _ _ _ _ 48 16 _ subCap33_48
    apply reads_split _ _ _ _ 64 16 _ subCap33_64
    apply reads_split _ _ _ _ 80 16 _ subCap33_80
    apply reads_split _ _ _ _ 96 16 _ subCap33_96
    apply reads_split _ _ _ _ 112 16 _ subCap33_112
    apply reads_split _ _ _ _ 128 16 _ subCap33_128
    apply reads_split _ _ _ _ 144 16 _ subCap33_144
    apply reads_split _ _ _ _ 160 16 _ subCap33_160
    apply reads_split _ _ _ _ 176 16 _ subCap33_176
    apply reads_split _ _ _ _ 192 16 _ subCap33_192
    apply reads_split _ _ _ _ 208 16 _ subCap33_208
    apply reads_split _ _ _ _ 224 16 _ subCap33_224
    apply reads_split _ _ _ _ 240 16 _ subCap33_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
