module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1549
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(310, 311), (304, 304), (270, 268), (281, 278), (273, 273), (266, 263), (282, 281), (278, 277), (305, 305), (275, 275), (283, 282), (258, 255), (305, 303), (306, 305), (279, 277)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1108,1114),[6]⟩,
  ⟨(1126,1132),[0]⟩,
  ⟨(1131,1137),[3]⟩,
  ⟨(1134,1136),[12]⟩,
  ⟨(1162,1164),[28]⟩,
  ⟨(1422,1431),[25]⟩,
  ⟨(1431,1436),[26]⟩,
  ⟨(1672,1682),[7]⟩,
  ⟨(1678,1686),[29]⟩,
  ⟨(1706,1710),[18]⟩,
  ⟨(1719,1727),[15]⟩,
  ⟨(1739,1745),[32]⟩,
  ⟨(1907,1918),[46]⟩,
  ⟨(1931,1942),[34]⟩,
  ⟨(1936,1947),[49]⟩,
  ⟨(1943,1952),[40]⟩,
  ⟨(1945,1954),[47]⟩,
  ⟨(1947,1958),[21]⟩,
  ⟨(1969,1978),[35]⟩,
  ⟨(1971,1982),[9]⟩,
  ⟨(1972,1981),[42]⟩,
  ⟨(1974,1983),[50]⟩,
  ⟨(1992,2001),[11]⟩,
  ⟨(1994,2005),[24]⟩,
  ⟨(2006,2011),[30]⟩,
  ⟨(2020,2029),[17]⟩,
  ⟨(2030,2039),[16]⟩,
  ⟨(2031,2036),[27]⟩,
  ⟨(2033,2040),[2]⟩,
  ⟨(2043,2050),[1]⟩,
  ⟨(2054,2059),[5]⟩,
  ⟨(2064,2069),[4]⟩,
  ⟨(2224,2236),[36]⟩,
  ⟨(2255,2267),[33]⟩,
  ⟨(2270,2278),[19]⟩,
  ⟨(2291,2301),[22]⟩,
  ⟨(2327,2335),[44]⟩,
  ⟨(2506,2517),[37]⟩,
  ⟨(2519,2532),[20]⟩,
  ⟨(2543,2552),[41]⟩,
  ⟨(2543,2556),[8]⟩,
  ⟨(2544,2553),[38]⟩,
  ⟨(2545,2556),[14]⟩,
  ⟨(2555,2566),[13]⟩,
  ⟨(2564,2575),[10]⟩,
  ⟨(2572,2581),[43]⟩,
  ⟨(2606,2611),[31]⟩,
  ⟨(2801,2817),[39]⟩,
  ⟨(2822,2832),[48]⟩,
  ⟨(2843,2857),[45]⟩,
  ⟨(2855,2869),[23]⟩,
  ⟨(2899,2909),[51]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1549
