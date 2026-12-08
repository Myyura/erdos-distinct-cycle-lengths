module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1083
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(274, 275), (269, 263), (318, 317), (297, 289), (276, 265), (305, 312), (317, 306), (321, 320), (244, 252), (269, 270), (298, 299), (269, 270), (269, 282), (301, 302), (259, 275)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1125,1145),[0]⟩,
  ⟨(1135,1144),[28]⟩,
  ⟨(1156,1163),[3]⟩,
  ⟨(1156,1166),[12]⟩,
  ⟨(1156,1173),[6]⟩,
  ⟨(1396,1428),[25]⟩,
  ⟨(1409,1414),[26]⟩,
  ⟨(1656,1660),[32]⟩,
  ⟨(1664,1689),[7]⟩,
  ⟨(1678,1703),[18]⟩,
  ⟨(1772,1785),[29]⟩,
  ⟨(1777,1782),[15]⟩,
  ⟨(1912,1920),[47]⟩,
  ⟨(1929,1930),[27]⟩,
  ⟨(1929,1968),[50]⟩,
  ⟨(1930,1948),[35]⟩,
  ⟨(1938,1951),[4]⟩,
  ⟨(1965,1968),[5]⟩,
  ⟨(1966,1986),[11]⟩,
  ⟨(1983,1987),[30]⟩,
  ⟨(2003,2023),[24]⟩,
  ⟨(2004,2027),[16]⟩,
  ⟨(2011,2013),[1]⟩,
  ⟨(2011,2031),[46]⟩,
  ⟨(2015,2032),[40]⟩,
  ⟨(2020,2021),[21]⟩,
  ⟨(2030,2038),[2]⟩,
  ⟨(2031,2044),[17]⟩,
  ⟨(2039,2048),[9]⟩,
  ⟨(2039,2049),[34]⟩,
  ⟨(2048,2059),[49]⟩,
  ⟨(2049,2063),[42]⟩,
  ⟨(2194,2211),[19]⟩,
  ⟨(2270,2286),[44]⟩,
  ⟨(2293,2301),[33]⟩,
  ⟨(2304,2314),[22]⟩,
  ⟨(2311,2329),[36]⟩,
  ⟨(2498,2508),[31]⟩,
  ⟨(2499,2526),[38]⟩,
  ⟨(2536,2547),[41]⟩,
  ⟨(2564,2584),[43]⟩,
  ⟨(2573,2581),[10]⟩,
  ⟨(2615,2628),[20]⟩,
  ⟨(2617,2618),[37]⟩,
  ⟨(2619,2629),[13]⟩,
  ⟨(2636,2656),[14]⟩,
  ⟨(2643,2646),[8]⟩,
  ⟨(2805,2837),[23]⟩,
  ⟨(2807,2808),[51]⟩,
  ⟨(2832,2845),[39]⟩,
  ⟨(2841,2851),[48]⟩,
  ⟨(2907,2927),[45]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1083
