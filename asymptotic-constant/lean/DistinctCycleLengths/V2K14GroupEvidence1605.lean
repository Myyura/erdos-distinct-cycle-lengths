module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1605
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(270, 271), (316, 316), (289, 293), (265, 268), (296, 288), (274, 270), (290, 293), (293, 295), (288, 294), (266, 271), (269, 268), (265, 264), (264, 265), (267, 276), (344, 333)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1114,1136),[28]⟩,
  ⟨(1116,1118),[3]⟩,
  ⟨(1120,1124),[12]⟩,
  ⟨(1160,1166),[6]⟩,
  ⟨(1190,1196),[0]⟩,
  ⟨(1391,1396),[26]⟩,
  ⟨(1406,1409),[25]⟩,
  ⟨(1646,1662),[32]⟩,
  ⟨(1650,1660),[15]⟩,
  ⟨(1700,1706),[18]⟩,
  ⟨(1734,1738),[29]⟩,
  ⟨(1770,1776),[7]⟩,
  ⟨(1917,1930),[24]⟩,
  ⟨(1919,1930),[34]⟩,
  ⟨(1921,1926),[49]⟩,
  ⟨(1922,1925),[46]⟩,
  ⟨(1967,1982),[16]⟩,
  ⟨(1971,1978),[42]⟩,
  ⟨(1973,1990),[1]⟩,
  ⟨(1974,1975),[40]⟩,
  ⟨(1975,1980),[4]⟩,
  ⟨(1976,1979),[30]⟩,
  ⟨(1986,1993),[47]⟩,
  ⟨(1987,1994),[35]⟩,
  ⟨(1989,1990),[50]⟩,
  ⟨(1990,1995),[11]⟩,
  ⟨(1992,1999),[21]⟩,
  ⟨(1993,2000),[9]⟩,
  ⟨(2039,2044),[17]⟩,
  ⟨(2039,2046),[27]⟩,
  ⟨(2042,2047),[5]⟩,
  ⟨(2045,2052),[2]⟩,
  ⟨(2178,2206),[44]⟩,
  ⟨(2232,2240),[22]⟩,
  ⟨(2264,2266),[33]⟩,
  ⟨(2304,2322),[19]⟩,
  ⟨(2314,2318),[36]⟩,
  ⟨(2501,2524),[8]⟩,
  ⟨(2503,2514),[10]⟩,
  ⟨(2507,2510),[37]⟩,
  ⟨(2507,2516),[20]⟩,
  ⟨(2557,2568),[13]⟩,
  ⟨(2574,2575),[38]⟩,
  ⟨(2619,2628),[43]⟩,
  ⟨(2623,2624),[41]⟩,
  ⟨(2626,2627),[31]⟩,
  ⟨(2629,2630),[14]⟩,
  ⟨(2760,2786),[51]⟩,
  ⟨(2798,2808),[45]⟩,
  ⟨(2844,2846),[39]⟩,
  ⟨(2844,2848),[23]⟩,
  ⟨(2852,2860),[48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1605
