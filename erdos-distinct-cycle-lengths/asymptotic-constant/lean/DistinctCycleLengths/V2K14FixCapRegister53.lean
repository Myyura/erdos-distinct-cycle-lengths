module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells53

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage53 (i : Nat) : Nat := (capPage53[i%256]?).getD 0

private theorem subCap53_0 : readsCaps readCapPage53 13568 ((cells53.drop 0).take 16) = some 13584 :=
  by decide +kernel
private theorem subCap53_16 : readsCaps readCapPage53 13584 ((cells53.drop 16).take 16) = some 13600 :=
  by decide +kernel
private theorem subCap53_32 : readsCaps readCapPage53 13600 ((cells53.drop 32).take 16) = some 13616 :=
  by decide +kernel
private theorem subCap53_48 : readsCaps readCapPage53 13616 ((cells53.drop 48).take 16) = some 13632 :=
  by decide +kernel
private theorem subCap53_64 : readsCaps readCapPage53 13632 ((cells53.drop 64).take 16) = some 13648 :=
  by decide +kernel
private theorem subCap53_80 : readsCaps readCapPage53 13648 ((cells53.drop 80).take 16) = some 13664 :=
  by decide +kernel
private theorem subCap53_96 : readsCaps readCapPage53 13664 ((cells53.drop 96).take 16) = some 13680 :=
  by decide +kernel
private theorem subCap53_112 : readsCaps readCapPage53 13680 ((cells53.drop 112).take 16) = some 13696 :=
  by decide +kernel
private theorem subCap53_128 : readsCaps readCapPage53 13696 ((cells53.drop 128).take 16) = some 13712 :=
  by decide +kernel
private theorem subCap53_144 : readsCaps readCapPage53 13712 ((cells53.drop 144).take 16) = some 13728 :=
  by decide +kernel
private theorem subCap53_160 : readsCaps readCapPage53 13728 ((cells53.drop 160).take 16) = some 13744 :=
  by decide +kernel
private theorem subCap53_176 : readsCaps readCapPage53 13744 ((cells53.drop 176).take 16) = some 13760 :=
  by decide +kernel
private theorem subCap53_192 : readsCaps readCapPage53 13760 ((cells53.drop 192).take 16) = some 13776 :=
  by decide +kernel
private theorem subCap53_208 : readsCaps readCapPage53 13776 ((cells53.drop 208).take 16) = some 13792 :=
  by decide +kernel
private theorem subCap53_224 : readsCaps readCapPage53 13792 ((cells53.drop 224).take 16) = some 13808 :=
  by decide +kernel
private theorem subCap53_240 : readsCaps readCapPage53 13808 ((cells53.drop 240).take 16) = some 13824 :=
  by decide +kernel
theorem registeredCap53 : readsCaps capLookup 13568 cells53 = some 13824 := by
  apply reads_congr readCapPage53 capLookup
  · intro i lo hi
    have len : cells53.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=53 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage53 13568 (cells53.drop 0) = some 13824
    apply reads_split _ _ _ _ 0 16 _ subCap53_0
    apply reads_split _ _ _ _ 16 16 _ subCap53_16
    apply reads_split _ _ _ _ 32 16 _ subCap53_32
    apply reads_split _ _ _ _ 48 16 _ subCap53_48
    apply reads_split _ _ _ _ 64 16 _ subCap53_64
    apply reads_split _ _ _ _ 80 16 _ subCap53_80
    apply reads_split _ _ _ _ 96 16 _ subCap53_96
    apply reads_split _ _ _ _ 112 16 _ subCap53_112
    apply reads_split _ _ _ _ 128 16 _ subCap53_128
    apply reads_split _ _ _ _ 144 16 _ subCap53_144
    apply reads_split _ _ _ _ 160 16 _ subCap53_160
    apply reads_split _ _ _ _ 176 16 _ subCap53_176
    apply reads_split _ _ _ _ 192 16 _ subCap53_192
    apply reads_split _ _ _ _ 208 16 _ subCap53_208
    apply reads_split _ _ _ _ 224 16 _ subCap53_224
    apply reads_split _ _ _ _ 240 16 _ subCap53_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
