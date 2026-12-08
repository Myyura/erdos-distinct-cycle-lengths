module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells09

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage9 (i : Nat) : Nat := (capPage9[i%256]?).getD 0

private theorem subCap9_0 : readsCaps readCapPage9 2304 ((cells9.drop 0).take 16) = some 2320 :=
  by decide +kernel
private theorem subCap9_16 : readsCaps readCapPage9 2320 ((cells9.drop 16).take 16) = some 2336 :=
  by decide +kernel
private theorem subCap9_32 : readsCaps readCapPage9 2336 ((cells9.drop 32).take 16) = some 2352 :=
  by decide +kernel
private theorem subCap9_48 : readsCaps readCapPage9 2352 ((cells9.drop 48).take 16) = some 2368 :=
  by decide +kernel
private theorem subCap9_64 : readsCaps readCapPage9 2368 ((cells9.drop 64).take 16) = some 2384 :=
  by decide +kernel
private theorem subCap9_80 : readsCaps readCapPage9 2384 ((cells9.drop 80).take 16) = some 2400 :=
  by decide +kernel
private theorem subCap9_96 : readsCaps readCapPage9 2400 ((cells9.drop 96).take 16) = some 2416 :=
  by decide +kernel
private theorem subCap9_112 : readsCaps readCapPage9 2416 ((cells9.drop 112).take 16) = some 2432 :=
  by decide +kernel
private theorem subCap9_128 : readsCaps readCapPage9 2432 ((cells9.drop 128).take 16) = some 2448 :=
  by decide +kernel
private theorem subCap9_144 : readsCaps readCapPage9 2448 ((cells9.drop 144).take 16) = some 2464 :=
  by decide +kernel
private theorem subCap9_160 : readsCaps readCapPage9 2464 ((cells9.drop 160).take 16) = some 2480 :=
  by decide +kernel
private theorem subCap9_176 : readsCaps readCapPage9 2480 ((cells9.drop 176).take 16) = some 2496 :=
  by decide +kernel
private theorem subCap9_192 : readsCaps readCapPage9 2496 ((cells9.drop 192).take 16) = some 2512 :=
  by decide +kernel
private theorem subCap9_208 : readsCaps readCapPage9 2512 ((cells9.drop 208).take 16) = some 2528 :=
  by decide +kernel
private theorem subCap9_224 : readsCaps readCapPage9 2528 ((cells9.drop 224).take 16) = some 2544 :=
  by decide +kernel
private theorem subCap9_240 : readsCaps readCapPage9 2544 ((cells9.drop 240).take 16) = some 2560 :=
  by decide +kernel
theorem registeredCap9 : readsCaps capLookup 2304 cells9 = some 2560 := by
  apply reads_congr readCapPage9 capLookup
  · intro i lo hi
    have len : cells9.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=9 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage9 2304 (cells9.drop 0) = some 2560
    apply reads_split _ _ _ _ 0 16 _ subCap9_0
    apply reads_split _ _ _ _ 16 16 _ subCap9_16
    apply reads_split _ _ _ _ 32 16 _ subCap9_32
    apply reads_split _ _ _ _ 48 16 _ subCap9_48
    apply reads_split _ _ _ _ 64 16 _ subCap9_64
    apply reads_split _ _ _ _ 80 16 _ subCap9_80
    apply reads_split _ _ _ _ 96 16 _ subCap9_96
    apply reads_split _ _ _ _ 112 16 _ subCap9_112
    apply reads_split _ _ _ _ 128 16 _ subCap9_128
    apply reads_split _ _ _ _ 144 16 _ subCap9_144
    apply reads_split _ _ _ _ 160 16 _ subCap9_160
    apply reads_split _ _ _ _ 176 16 _ subCap9_176
    apply reads_split _ _ _ _ 192 16 _ subCap9_192
    apply reads_split _ _ _ _ 208 16 _ subCap9_208
    apply reads_split _ _ _ _ 224 16 _ subCap9_224
    apply reads_split _ _ _ _ 240 16 _ subCap9_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
