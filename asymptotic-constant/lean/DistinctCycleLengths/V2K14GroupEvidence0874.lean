module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R874
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(267, 271), (265, 269), (290, 294), (265, 269), (290, 294), (342, 347), (290, 294), (290, 294), (295, 300), (265, 269), (306, 311), (265, 269), (265, 269), (297, 302), (265, 269)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1110,1126),[3, 6]⟩,
  ⟨(1147,1165),[28]⟩,
  ⟨(1153,1170),[12]⟩,
  ⟨(1192,1210),[0]⟩,
  ⟨(1398,1420),[25]⟩,
  ⟨(1404,1425),[26]⟩,
  ⟨(1677,1703),[32]⟩,
  ⟨(1683,1708),[15, 18]⟩,
  ⟨(1722,1748),[7]⟩,
  ⟨(1749,1775),[29]⟩,
  ⟨(1912,1941),[27, 35]⟩,
  ⟨(1939,1968),[2, 5, 9, 11]⟩,
  ⟨(1951,1981),[47, 50]⟩,
  ⟨(1978,2008),[17, 21]⟩,
  ⟨(1984,2013),[30, 34]⟩,
  ⟨(2021,2052),[1, 4]⟩,
  ⟨(2023,2053),[40, 42, 46, 49]⟩,
  ⟨(2060,2092),[16, 24]⟩,
  ⟨(2213,2246),[22]⟩,
  ⟨(2250,2285),[44]⟩,
  ⟨(2279,2313),[33, 36]⟩,
  ⟨(2295,2330),[19]⟩,
  ⟨(2492,2529),[31, 38]⟩,
  ⟨(2531,2569),[41, 43]⟩,
  ⟨(2558,2596),[14]⟩,
  ⟨(2564,2601),[37]⟩,
  ⟨(2601,2640),[8, 10]⟩,
  ⟨(2640,2680),[13, 20]⟩,
  ⟨(2780,2823),[51]⟩,
  ⟨(2809,2851),[39]⟩,
  ⟨(2825,2868),[23]⟩,
  ⟨(2852,2895),[45, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R874
