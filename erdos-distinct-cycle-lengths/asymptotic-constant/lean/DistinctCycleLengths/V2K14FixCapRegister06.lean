module
public import DistinctCycleLengths.V2K14FixCaps
public import DistinctCycleLengths.V2K14FixedRegisterScan
public import DistinctCycleLengths.V2K14LedgerCells06

@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
open Sweep

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def readCapPage6 (i : Nat) : Nat := (capPage6[i%256]?).getD 0

private theorem subCap6_0 : readsCaps readCapPage6 1536 ((cells6.drop 0).take 16) = some 1552 :=
  by decide +kernel
private theorem subCap6_16 : readsCaps readCapPage6 1552 ((cells6.drop 16).take 16) = some 1568 :=
  by decide +kernel
private theorem subCap6_32 : readsCaps readCapPage6 1568 ((cells6.drop 32).take 16) = some 1584 :=
  by decide +kernel
private theorem subCap6_48 : readsCaps readCapPage6 1584 ((cells6.drop 48).take 16) = some 1600 :=
  by decide +kernel
private theorem subCap6_64 : readsCaps readCapPage6 1600 ((cells6.drop 64).take 16) = some 1616 :=
  by decide +kernel
private theorem subCap6_80 : readsCaps readCapPage6 1616 ((cells6.drop 80).take 16) = some 1632 :=
  by decide +kernel
private theorem subCap6_96 : readsCaps readCapPage6 1632 ((cells6.drop 96).take 16) = some 1648 :=
  by decide +kernel
private theorem subCap6_112 : readsCaps readCapPage6 1648 ((cells6.drop 112).take 16) = some 1664 :=
  by decide +kernel
private theorem subCap6_128 : readsCaps readCapPage6 1664 ((cells6.drop 128).take 16) = some 1680 :=
  by decide +kernel
private theorem subCap6_144 : readsCaps readCapPage6 1680 ((cells6.drop 144).take 16) = some 1696 :=
  by decide +kernel
private theorem subCap6_160 : readsCaps readCapPage6 1696 ((cells6.drop 160).take 16) = some 1712 :=
  by decide +kernel
private theorem subCap6_176 : readsCaps readCapPage6 1712 ((cells6.drop 176).take 16) = some 1728 :=
  by decide +kernel
private theorem subCap6_192 : readsCaps readCapPage6 1728 ((cells6.drop 192).take 16) = some 1744 :=
  by decide +kernel
private theorem subCap6_208 : readsCaps readCapPage6 1744 ((cells6.drop 208).take 16) = some 1760 :=
  by decide +kernel
private theorem subCap6_224 : readsCaps readCapPage6 1760 ((cells6.drop 224).take 16) = some 1776 :=
  by decide +kernel
private theorem subCap6_240 : readsCaps readCapPage6 1776 ((cells6.drop 240).take 16) = some 1792 :=
  by decide +kernel
theorem registeredCap6 : readsCaps capLookup 1536 cells6 = some 1792 := by
  apply reads_congr readCapPage6 capLookup
  · intro i lo hi
    have len : cells6.length=256 := by decide +kernel
    rw [len] at hi
    have page : i/256=6 := by omega
    unfold capLookup
    rw [page]
    rfl
  · change readsCaps readCapPage6 1536 (cells6.drop 0) = some 1792
    apply reads_split _ _ _ _ 0 16 _ subCap6_0
    apply reads_split _ _ _ _ 16 16 _ subCap6_16
    apply reads_split _ _ _ _ 32 16 _ subCap6_32
    apply reads_split _ _ _ _ 48 16 _ subCap6_48
    apply reads_split _ _ _ _ 64 16 _ subCap6_64
    apply reads_split _ _ _ _ 80 16 _ subCap6_80
    apply reads_split _ _ _ _ 96 16 _ subCap6_96
    apply reads_split _ _ _ _ 112 16 _ subCap6_112
    apply reads_split _ _ _ _ 128 16 _ subCap6_128
    apply reads_split _ _ _ _ 144 16 _ subCap6_144
    apply reads_split _ _ _ _ 160 16 _ subCap6_160
    apply reads_split _ _ _ _ 176 16 _ subCap6_176
    apply reads_split _ _ _ _ 192 16 _ subCap6_192
    apply reads_split _ _ _ _ 208 16 _ subCap6_208
    apply reads_split _ _ _ _ 224 16 _ subCap6_224
    apply reads_split _ _ _ _ 240 16 _ subCap6_240
    decide +kernel

end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Native
