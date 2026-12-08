module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells42

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage42 (i : Nat) : Nat := (capPage42[i%256]?).getD 0

private theorem subCap42_0 : readsCaps readCapPage42 10752 ((cells42.drop 0).take 16) = some 10768 :=
  by decide +kernel
private theorem subCap42_16 : readsCaps readCapPage42 10768 ((cells42.drop 16).take 16) = some 10784 :=
  by decide +kernel
private theorem subCap42_32 : readsCaps readCapPage42 10784 ((cells42.drop 32).take 16) = some 10800 :=
  by decide +kernel
private theorem subCap42_48 : readsCaps readCapPage42 10800 ((cells42.drop 48).take 16) = some 10816 :=
  by decide +kernel
private theorem subCap42_64 : readsCaps readCapPage42 10816 ((cells42.drop 64).take 16) = some 10832 :=
  by decide +kernel
private theorem subCap42_80 : readsCaps readCapPage42 10832 ((cells42.drop 80).take 16) = some 10848 :=
  by decide +kernel
private theorem subCap42_96 : readsCaps readCapPage42 10848 ((cells42.drop 96).take 16) = some 10864 :=
  by decide +kernel
private theorem subCap42_112 : readsCaps readCapPage42 10864 ((cells42.drop 112).take 16) = some 10880 :=
  by decide +kernel
private theorem subCap42_128 : readsCaps readCapPage42 10880 ((cells42.drop 128).take 16) = some 10896 :=
  by decide +kernel
private theorem subCap42_144 : readsCaps readCapPage42 10896 ((cells42.drop 144).take 16) = some 10912 :=
  by decide +kernel
private theorem subCap42_160 : readsCaps readCapPage42 10912 ((cells42.drop 160).take 16) = some 10928 :=
  by decide +kernel
private theorem subCap42_176 : readsCaps readCapPage42 10928 ((cells42.drop 176).take 16) = some 10944 :=
  by decide +kernel
private theorem subCap42_192 : readsCaps readCapPage42 10944 ((cells42.drop 192).take 16) = some 10960 :=
  by decide +kernel
private theorem subCap42_208 : readsCaps readCapPage42 10960 ((cells42.drop 208).take 16) = some 10976 :=
  by decide +kernel
private theorem subCap42_224 : readsCaps readCapPage42 10976 ((cells42.drop 224).take 16) = some 10992 :=
  by decide +kernel
private theorem subCap42_240 : readsCaps readCapPage42 10992 ((cells42.drop 240).take 16) = some 11008 :=
  by decide +kernel
theorem registeredCap42 : readsCaps capLookup 10752 cells42 = some 11008 := by
  apply reads_congr readCapPage42 capLookup
  · intro i lo hi
    have len : cells42.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=42 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage42 10752 (cells42.drop 0) = some 11008
    apply reads_split _ _ _ _ 0 16 _ subCap42_0
    apply reads_split _ _ _ _ 16 16 _ subCap42_16
    apply reads_split _ _ _ _ 32 16 _ subCap42_32
    apply reads_split _ _ _ _ 48 16 _ subCap42_48
    apply reads_split _ _ _ _ 64 16 _ subCap42_64
    apply reads_split _ _ _ _ 80 16 _ subCap42_80
    apply reads_split _ _ _ _ 96 16 _ subCap42_96
    apply reads_split _ _ _ _ 112 16 _ subCap42_112
    apply reads_split _ _ _ _ 128 16 _ subCap42_128
    apply reads_split _ _ _ _ 144 16 _ subCap42_144
    apply reads_split _ _ _ _ 160 16 _ subCap42_160
    apply reads_split _ _ _ _ 176 16 _ subCap42_176
    apply reads_split _ _ _ _ 192 16 _ subCap42_192
    apply reads_split _ _ _ _ 208 16 _ subCap42_208
    apply reads_split _ _ _ _ 224 16 _ subCap42_224
    apply reads_split _ _ _ _ 240 16 _ subCap42_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
