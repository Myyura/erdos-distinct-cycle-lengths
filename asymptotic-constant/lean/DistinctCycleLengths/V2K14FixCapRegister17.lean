module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells17

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage17 (i : Nat) : Nat := (capPage17[i%256]?).getD 0

private theorem subCap17_0 : readsCaps readCapPage17 4352 ((cells17.drop 0).take 16) = some 4368 :=
  by decide +kernel
private theorem subCap17_16 : readsCaps readCapPage17 4368 ((cells17.drop 16).take 16) = some 4384 :=
  by decide +kernel
private theorem subCap17_32 : readsCaps readCapPage17 4384 ((cells17.drop 32).take 16) = some 4400 :=
  by decide +kernel
private theorem subCap17_48 : readsCaps readCapPage17 4400 ((cells17.drop 48).take 16) = some 4416 :=
  by decide +kernel
private theorem subCap17_64 : readsCaps readCapPage17 4416 ((cells17.drop 64).take 16) = some 4432 :=
  by decide +kernel
private theorem subCap17_80 : readsCaps readCapPage17 4432 ((cells17.drop 80).take 16) = some 4448 :=
  by decide +kernel
private theorem subCap17_96 : readsCaps readCapPage17 4448 ((cells17.drop 96).take 16) = some 4464 :=
  by decide +kernel
private theorem subCap17_112 : readsCaps readCapPage17 4464 ((cells17.drop 112).take 16) = some 4480 :=
  by decide +kernel
private theorem subCap17_128 : readsCaps readCapPage17 4480 ((cells17.drop 128).take 16) = some 4496 :=
  by decide +kernel
private theorem subCap17_144 : readsCaps readCapPage17 4496 ((cells17.drop 144).take 16) = some 4512 :=
  by decide +kernel
private theorem subCap17_160 : readsCaps readCapPage17 4512 ((cells17.drop 160).take 16) = some 4528 :=
  by decide +kernel
private theorem subCap17_176 : readsCaps readCapPage17 4528 ((cells17.drop 176).take 16) = some 4544 :=
  by decide +kernel
private theorem subCap17_192 : readsCaps readCapPage17 4544 ((cells17.drop 192).take 16) = some 4560 :=
  by decide +kernel
private theorem subCap17_208 : readsCaps readCapPage17 4560 ((cells17.drop 208).take 16) = some 4576 :=
  by decide +kernel
private theorem subCap17_224 : readsCaps readCapPage17 4576 ((cells17.drop 224).take 16) = some 4592 :=
  by decide +kernel
private theorem subCap17_240 : readsCaps readCapPage17 4592 ((cells17.drop 240).take 16) = some 4608 :=
  by decide +kernel
theorem registeredCap17 : readsCaps capLookup 4352 cells17 = some 4608 := by
  apply reads_congr readCapPage17 capLookup
  · intro i lo hi
    have len : cells17.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=17 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage17 4352 (cells17.drop 0) = some 4608
    apply reads_split _ _ _ _ 0 16 _ subCap17_0
    apply reads_split _ _ _ _ 16 16 _ subCap17_16
    apply reads_split _ _ _ _ 32 16 _ subCap17_32
    apply reads_split _ _ _ _ 48 16 _ subCap17_48
    apply reads_split _ _ _ _ 64 16 _ subCap17_64
    apply reads_split _ _ _ _ 80 16 _ subCap17_80
    apply reads_split _ _ _ _ 96 16 _ subCap17_96
    apply reads_split _ _ _ _ 112 16 _ subCap17_112
    apply reads_split _ _ _ _ 128 16 _ subCap17_128
    apply reads_split _ _ _ _ 144 16 _ subCap17_144
    apply reads_split _ _ _ _ 160 16 _ subCap17_160
    apply reads_split _ _ _ _ 176 16 _ subCap17_176
    apply reads_split _ _ _ _ 192 16 _ subCap17_192
    apply reads_split _ _ _ _ 208 16 _ subCap17_208
    apply reads_split _ _ _ _ 224 16 _ subCap17_224
    apply reads_split _ _ _ _ 240 16 _ subCap17_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
