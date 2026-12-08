module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells39

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage39 (i : Nat) : Nat := (capPage39[i%256]?).getD 0

private theorem subCap39_0 : readsCaps readCapPage39 9984 ((cells39.drop 0).take 16) = some 10000 :=
  by decide +kernel
private theorem subCap39_16 : readsCaps readCapPage39 10000 ((cells39.drop 16).take 16) = some 10016 :=
  by decide +kernel
private theorem subCap39_32 : readsCaps readCapPage39 10016 ((cells39.drop 32).take 16) = some 10032 :=
  by decide +kernel
private theorem subCap39_48 : readsCaps readCapPage39 10032 ((cells39.drop 48).take 16) = some 10048 :=
  by decide +kernel
private theorem subCap39_64 : readsCaps readCapPage39 10048 ((cells39.drop 64).take 16) = some 10064 :=
  by decide +kernel
private theorem subCap39_80 : readsCaps readCapPage39 10064 ((cells39.drop 80).take 16) = some 10080 :=
  by decide +kernel
private theorem subCap39_96 : readsCaps readCapPage39 10080 ((cells39.drop 96).take 16) = some 10096 :=
  by decide +kernel
private theorem subCap39_112 : readsCaps readCapPage39 10096 ((cells39.drop 112).take 16) = some 10112 :=
  by decide +kernel
private theorem subCap39_128 : readsCaps readCapPage39 10112 ((cells39.drop 128).take 16) = some 10128 :=
  by decide +kernel
private theorem subCap39_144 : readsCaps readCapPage39 10128 ((cells39.drop 144).take 16) = some 10144 :=
  by decide +kernel
private theorem subCap39_160 : readsCaps readCapPage39 10144 ((cells39.drop 160).take 16) = some 10160 :=
  by decide +kernel
private theorem subCap39_176 : readsCaps readCapPage39 10160 ((cells39.drop 176).take 16) = some 10176 :=
  by decide +kernel
private theorem subCap39_192 : readsCaps readCapPage39 10176 ((cells39.drop 192).take 16) = some 10192 :=
  by decide +kernel
private theorem subCap39_208 : readsCaps readCapPage39 10192 ((cells39.drop 208).take 16) = some 10208 :=
  by decide +kernel
private theorem subCap39_224 : readsCaps readCapPage39 10208 ((cells39.drop 224).take 16) = some 10224 :=
  by decide +kernel
private theorem subCap39_240 : readsCaps readCapPage39 10224 ((cells39.drop 240).take 16) = some 10240 :=
  by decide +kernel
theorem registeredCap39 : readsCaps capLookup 9984 cells39 = some 10240 := by
  apply reads_congr readCapPage39 capLookup
  · intro i lo hi
    have len : cells39.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=39 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage39 9984 (cells39.drop 0) = some 10240
    apply reads_split _ _ _ _ 0 16 _ subCap39_0
    apply reads_split _ _ _ _ 16 16 _ subCap39_16
    apply reads_split _ _ _ _ 32 16 _ subCap39_32
    apply reads_split _ _ _ _ 48 16 _ subCap39_48
    apply reads_split _ _ _ _ 64 16 _ subCap39_64
    apply reads_split _ _ _ _ 80 16 _ subCap39_80
    apply reads_split _ _ _ _ 96 16 _ subCap39_96
    apply reads_split _ _ _ _ 112 16 _ subCap39_112
    apply reads_split _ _ _ _ 128 16 _ subCap39_128
    apply reads_split _ _ _ _ 144 16 _ subCap39_144
    apply reads_split _ _ _ _ 160 16 _ subCap39_160
    apply reads_split _ _ _ _ 176 16 _ subCap39_176
    apply reads_split _ _ _ _ 192 16 _ subCap39_192
    apply reads_split _ _ _ _ 208 16 _ subCap39_208
    apply reads_split _ _ _ _ 224 16 _ subCap39_224
    apply reads_split _ _ _ _ 240 16 _ subCap39_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
