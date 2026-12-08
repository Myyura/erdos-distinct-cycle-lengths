module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1080
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(252, 253), (285, 310), (285, 286), (285, 262), (309, 305), (311, 318), (285, 262), (285, 281), (283, 312), (285, 286), (297, 298), (261, 262), (285, 310), (285, 262), (290, 281)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1116,1120),[6]⟩,
  ⟨(1138,1141),[28]⟩,
  ⟨(1142,1143),[12]⟩,
  ⟨(1158,1164),[3]⟩,
  ⟨(1169,1173),[0]⟩,
  ⟨(1413,1418),[25]⟩,
  ⟨(1418,1429),[26]⟩,
  ⟨(1689,1690),[15, 18]⟩,
  ⟨(1690,1741),[29]⟩,
  ⟨(1715,1769),[7]⟩,
  ⟨(1732,1737),[32]⟩,
  ⟨(1887,1943),[9]⟩,
  ⟨(1911,1967),[2]⟩,
  ⟨(1929,1964),[34]⟩,
  ⟨(1941,1942),[35]⟩,
  ⟨(1951,2012),[21]⟩,
  ⟨(1959,1967),[11]⟩,
  ⟨(1965,1966),[27]⟩,
  ⟨(1983,1991),[5]⟩,
  ⟨(1986,1998),[1]⟩,
  ⟨(1986,2030),[50]⟩,
  ⟨(1993,2033),[46]⟩,
  ⟨(2006,2010),[47]⟩,
  ⟨(2007,2024),[24]⟩,
  ⟨(2009,2012),[17]⟩,
  ⟨(2009,2017),[49]⟩,
  ⟨(2010,2070),[4]⟩,
  ⟨(2012,2063),[30]⟩,
  ⟨(2031,2096),[16]⟩,
  ⟨(2033,2089),[42]⟩,
  ⟨(2057,2065),[40]⟩,
  ⟨(2235,2238),[22]⟩,
  ⟨(2257,2269),[44]⟩,
  ⟨(2286,2287),[36]⟩,
  ⟨(2286,2335),[33]⟩,
  ⟨(2288,2339),[19]⟩,
  ⟨(2498,2532),[8]⟩,
  ⟨(2535,2576),[38]⟩,
  ⟨(2547,2606),[14]⟩,
  ⟨(2556,2570),[10]⟩,
  ⟨(2558,2563),[37]⟩,
  ⟨(2559,2600),[31]⟩,
  ⟨(2562,2601),[20]⟩,
  ⟨(2580,2626),[43]⟩,
  ⟨(2602,2604),[41]⟩,
  ⟨(2625,2634),[13]⟩,
  ⟨(2803,2817),[51]⟩,
  ⟨(2818,2860),[45]⟩,
  ⟨(2834,2887),[23]⟩,
  ⟨(2856,2860),[48]⟩,
  ⟨(2881,2882),[39]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1080
