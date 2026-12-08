module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1612
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(289, 289), (286, 284), (319, 321), (286, 286), (262, 281), (261, 269), (277, 274), (282, 286), (301, 310), (274, 289), (275, 270), (296, 304), (259, 262), (287, 288), (276, 275)]
def word : Nat → Nat := fun i => (masks0_143[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1114,1126),[11]⟩,
  ⟨(1121,1138),[48]⟩,
  ⟨(1124,1137),[16]⟩,
  ⟨(1124,1142),[1]⟩,
  ⟨(1153,1158),[3]⟩,
  ⟨(1405,1452),[26]⟩,
  ⟨(1419,1423),[0]⟩,
  ⟨(1643,1656),[45]⟩,
  ⟨(1674,1703),[14]⟩,
  ⟨(1695,1735),[36]⟩,
  ⟨(1699,1722),[5]⟩,
  ⟨(1749,1760),[7]⟩,
  ⟨(1908,1935),[6]⟩,
  ⟨(1927,1969),[42]⟩,
  ⟨(1934,1939),[4]⟩,
  ⟨(1936,1958),[19]⟩,
  ⟨(1950,1989),[10]⟩,
  ⟨(1953,1973),[40]⟩,
  ⟨(1955,2006),[37]⟩,
  ⟨(1956,1981),[44]⟩,
  ⟨(1971,1997),[2]⟩,
  ⟨(1976,1993),[8]⟩,
  ⟨(1978,2012),[22]⟩,
  ⟨(1979,2001),[12]⟩,
  ⟨(1986,2038),[29]⟩,
  ⟨(1988,2011),[47]⟩,
  ⟨(1999,2020),[15]⟩,
  ⟨(2005,2032),[27]⟩,
  ⟨(2008,2040),[31]⟩,
  ⟨(2018,2068),[33]⟩,
  ⟨(2021,2022),[17]⟩,
  ⟨(2040,2070),[35]⟩,
  ⟨(2217,2253),[32]⟩,
  ⟨(2245,2301),[34]⟩,
  ⟨(2249,2283),[18]⟩,
  ⟨(2278,2290),[41]⟩,
  ⟨(2295,2324),[9]⟩,
  ⟨(2477,2523),[51]⟩,
  ⟨(2503,2527),[50]⟩,
  ⟨(2508,2555),[46]⟩,
  ⟨(2531,2575),[13]⟩,
  ⟨(2536,2538),[20]⟩,
  ⟨(2540,2585),[49]⟩,
  ⟨(2555,2586),[39]⟩,
  ⟨(2559,2598),[24]⟩,
  ⟨(2578,2592),[23]⟩,
  ⟨(2581,2600),[25]⟩,
  ⟨(2767,2819),[30]⟩,
  ⟨(2820,2881),[38]⟩,
  ⟨(2824,2854),[43]⟩,
  ⟨(2845,2885),[21]⟩,
  ⟨(2852,2887),[28]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1612
