module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R983
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(270, 269), (269, 266), (294, 298), (269, 266), (282, 279), (325, 352), (267, 308), (294, 291), (300, 295), (281, 254), (312, 304), (269, 266), (269, 314), (278, 275), (269, 266)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1099,1138),[6]⟩,
  ⟨(1114,1150),[3]⟩,
  ⟨(1115,1153),[28]⟩,
  ⟨(1150,1158),[12]⟩,
  ⟨(1161,1221),[0]⟩,
  ⟨(1397,1425),[25]⟩,
  ⟨(1407,1414),[26]⟩,
  ⟨(1669,1692),[18]⟩,
  ⟨(1679,1683),[32]⟩,
  ⟨(1708,1742),[15]⟩,
  ⟨(1714,1746),[29]⟩,
  ⟨(1726,1743),[7]⟩,
  ⟨(1904,1977),[5]⟩,
  ⟨(1914,1952),[35]⟩,
  ⟨(1916,1941),[2]⟩,
  ⟨(1924,1925),[27]⟩,
  ⟨(1930,1982),[47]⟩,
  ⟨(1931,1943),[9]⟩,
  ⟨(1931,1967),[11]⟩,
  ⟨(1947,1973),[21]⟩,
  ⟨(1958,2031),[17]⟩,
  ⟨(1975,2013),[34]⟩,
  ⟨(1990,1994),[50]⟩,
  ⟨(1990,2025),[30]⟩,
  ⟨(1993,2050),[4]⟩,
  ⟨(2005,2014),[1]⟩,
  ⟨(2005,2029),[46]⟩,
  ⟨(2017,2089),[49]⟩,
  ⟨(2019,2032),[40]⟩,
  ⟨(2020,2114),[24]⟩,
  ⟨(2044,2079),[42]⟩,
  ⟨(2047,2104),[16]⟩,
  ⟨(2219,2284),[22]⟩,
  ⟨(2240,2314),[33]⟩,
  ⟨(2268,2279),[36]⟩,
  ⟨(2273,2275),[44]⟩,
  ⟨(2296,2297),[19]⟩,
  ⟨(2501,2542),[31]⟩,
  ⟨(2528,2532),[38]⟩,
  ⟨(2534,2553),[14]⟩,
  ⟨(2536,2543),[41]⟩,
  ⟨(2551,2631),[37]⟩,
  ⟨(2554,2656),[10]⟩,
  ⟨(2555,2596),[43]⟩,
  ⟨(2566,2620),[8]⟩,
  ⟨(2596,2636),[20]⟩,
  ⟨(2623,2626),[13]⟩,
  ⟨(2784,2817),[51]⟩,
  ⟨(2805,2836),[39]⟩,
  ⟨(2822,2849),[48]⟩,
  ⟨(2834,2906),[45]⟩,
  ⟨(2846,2889),[23]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R983
