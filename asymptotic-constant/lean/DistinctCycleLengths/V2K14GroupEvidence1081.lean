module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1081
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(252, 253), (285, 310), (285, 286), (285, 262), (309, 305), (309, 318), (285, 262), (285, 281), (283, 308), (285, 286), (297, 298), (261, 262), (285, 310), (285, 262), (290, 281)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1116,1120),[6]⟩,
  ⟨(1137,1138),[28]⟩,
  ⟨(1142,1143),[12]⟩,
  ⟨(1158,1164),[3]⟩,
  ⟨(1167,1169),[0]⟩,
  ⟨(1413,1418),[25]⟩,
  ⟨(1416,1429),[26]⟩,
  ⟨(1689,1690),[15, 18]⟩,
  ⟨(1690,1739),[29]⟩,
  ⟨(1713,1765),[7]⟩,
  ⟨(1732,1733),[32]⟩,
  ⟨(1887,1943),[9]⟩,
  ⟨(1911,1967),[2]⟩,
  ⟨(1929,1962),[34]⟩,
  ⟨(1938,1941),[35]⟩,
  ⟨(1951,2012),[21]⟩,
  ⟨(1959,1967),[11]⟩,
  ⟨(1962,1965),[27]⟩,
  ⟨(1983,1991),[5]⟩,
  ⟨(1984,1994),[1]⟩,
  ⟨(1986,2026),[50]⟩,
  ⟨(1993,2031),[46]⟩,
  ⟨(2002,2010),[47]⟩,
  ⟨(2005,2020),[24]⟩,
  ⟨(2007,2017),[49]⟩,
  ⟨(2008,2066),[4]⟩,
  ⟨(2009,2012),[17]⟩,
  ⟨(2010,2063),[30]⟩,
  ⟨(2029,2092),[16]⟩,
  ⟨(2031,2089),[42]⟩,
  ⟨(2055,2065),[40]⟩,
  ⟨(2235,2238),[22]⟩,
  ⟨(2257,2265),[44]⟩,
  ⟨(2285,2286),[36]⟩,
  ⟨(2286,2333),[33]⟩,
  ⟨(2286,2335),[19]⟩,
  ⟨(2494,2530),[8]⟩,
  ⟨(2535,2572),[38]⟩,
  ⟨(2547,2606),[14]⟩,
  ⟨(2554,2566),[10]⟩,
  ⟨(2556,2563),[37]⟩,
  ⟨(2558,2599),[20]⟩,
  ⟨(2559,2596),[31]⟩,
  ⟨(2580,2622),[43]⟩,
  ⟨(2598,2604),[41]⟩,
  ⟨(2623,2630),[13]⟩,
  ⟨(2803,2813),[51]⟩,
  ⟨(2818,2858),[45]⟩,
  ⟨(2832,2883),[23]⟩,
  ⟨(2856,2858),[48]⟩,
  ⟨(2879,2882),[39]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1081
