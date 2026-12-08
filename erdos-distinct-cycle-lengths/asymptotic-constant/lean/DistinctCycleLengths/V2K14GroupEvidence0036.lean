module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R36
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(271, 278), (268, 272), (292, 296), (268, 272), (292, 296), (339, 330), (292, 296), (292, 296), (296, 296), (268, 272), (304, 296), (268, 272), (268, 272), (300, 304), (268, 272)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1120,1136),[3, 6]⟩,
  ⟨(1156,1168),[28]⟩,
  ⟨(1159,1166),[12]⟩,
  ⟨(1194,1195),[0]⟩,
  ⟨(1408,1416),[25]⟩,
  ⟨(1414,1424),[26]⟩,
  ⟨(1692,1712),[32]⟩,
  ⟨(1695,1710),[15, 18]⟩,
  ⟨(1731,1738),[7]⟩,
  ⟨(1759,1770),[29]⟩,
  ⟨(1931,1958),[27, 35]⟩,
  ⟨(1959,1990),[2, 5, 9, 11]⟩,
  ⟨(1964,1976),[47, 50]⟩,
  ⟨(1992,2008),[17, 21]⟩,
  ⟨(1998,2016),[30, 34]⟩,
  ⟨(2031,2034),[40, 42, 46, 49]⟩,
  ⟨(2034,2048),[1, 4]⟩,
  ⟨(2066,2067),[16, 24]⟩,
  ⟨(2231,2254),[22]⟩,
  ⟨(2267,2286),[44]⟩,
  ⟨(2295,2314),[33, 36]⟩,
  ⟨(2306,2312),[19]⟩,
  ⟨(2515,2550),[31, 38]⟩,
  ⟨(2548,2568),[41, 43]⟩,
  ⟨(2576,2600),[14]⟩,
  ⟨(2582,2608),[37]⟩,
  ⟨(2618,2640),[8, 10]⟩,
  ⟨(2651,2658),[13, 20]⟩,
  ⟨(2803,2830),[51]⟩,
  ⟨(2831,2858),[39]⟩,
  ⟨(2842,2856),[23]⟩,
  ⟨(2870,2888),[45, 48]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 52 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 52 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R36
